module univTypes.Metatheory.Levels.NormalForm where

open import Data.Bool using (if_then_else_)
open import Data.List using (List; []; _∷_; [_]; _++_; map)
open import Data.Nat using (ℕ; zero; suc; _⊔_; _≤ᵇ_)
open import Data.Product using (_×_; _,_; proj₁; proj₂; map₂)

open import Data.Fin using (Fin; zero; suc)
open import univTypes.Specification hiding (_,_)

-- A normal form for level equality _~_: `nf` normalises every level
-- expression inside a term to a canonical representative, so that
-- u ~ u' iff nf u ≡ nf u' (proven in LevelNormalForm/Soundness and
-- LevelNormalForm/Completeness).
--
-- A level expression is a tree of `lzero, `lsuc and `⊔ over *atoms*
-- `latom a, where a is any term of type `Level (a variable, a neutral
-- term, ...). It denotes
--   max(c, a₁ + k₁, …, aₘ + kₘ)
-- and is normalised to that form with
--   * atoms normalised first (so ~-equal atoms become identical),
--   * one entry per atom, carrying its largest offset,
--   * atoms sorted by a fixed total order on terms,
--   * the constant c dropped if some offset kᵢ ≥ c (as aᵢ + kᵢ ≥ kᵢ).

-- Total order on terms --------------------------------------------------------

-- Terms are compared through an encoding as trees: a variable is a leaf with
-- its index, any other term is a node whose children are the position of its
-- head constructor (as a leaf) followed by its arguments. Trees are ordered
-- lexicographically, leaves before nodes. On terms this compares variables by
-- index, then head constructors, then arguments from left to right. The order
-- laws are proven once for trees (LevelNormalForm/Order), instead of for
-- every pair of term constructors.

data Ordering : Set where
  less equal greater : Ordering

_then_ : Ordering → Ordering → Ordering
less    then _ = less
equal   then o = o
greater then _ = greater

-- Case distinction on an ordering (a function, not `with`, so that `merge`
-- passes the termination checker).
infix 0 case_less↦_equal↦_greater↦_
case_less↦_equal↦_greater↦_ : {A : Set} → Ordering → A → A → A → A
case less    less↦ a equal↦ _ greater↦ _ = a
case equal   less↦ _ equal↦ b greater↦ _ = b
case greater less↦ _ equal↦ _ greater↦ c = c

compareℕ : ℕ → ℕ → Ordering
compareℕ zero    zero    = equal
compareℕ zero    (suc _) = less
compareℕ (suc _) zero    = greater
compareℕ (suc m) (suc n) = compareℕ m n

data Tree : Set where
  leaf : ℕ → Tree
  node : List Tree → Tree

mutual
  compareT : Tree → Tree → Ordering
  compareT (leaf i)  (leaf j)  = compareℕ i j
  compareT (leaf _)  (node _)  = less
  compareT (node _)  (leaf _)  = greater
  compareT (node ts) (node us) = compareTs ts us

  compareTs : List Tree → List Tree → Ordering
  compareTs []       []       = equal
  compareTs []       (_ ∷ _)  = less
  compareTs (_ ∷ _)  []       = greater
  compareTs (t ∷ ts) (u ∷ us) = compareT t u then compareTs ts us

toℕ : ∀ {n} → Fin n → ℕ
toℕ zero    = zero
toℕ (suc x) = suc (toℕ x)

encode : ∀ {s n} → Tm s n → Tree
encode (` x)            = leaf (toℕ x)
encode (`λ[x⦂ A ] e)    = node (leaf 1 ∷ encode A ∷ encode e ∷ [])
encode (e₁ · e₂)        = node (leaf 2 ∷ encode e₁ ∷ encode e₂ ∷ [])
encode (∀[x⦂ t₁ ] t₂)   = node (leaf 3 ∷ encode t₁ ∷ encode t₂ ∷ [])
encode (`Setω l)        = node (leaf 4 ∷ leaf l ∷ [])
encode (`Setn l)        = node (leaf 5 ∷ encode l ∷ [])
encode `Level           = node (leaf 6 ∷ [])
encode `lzero           = node (leaf 7 ∷ [])
encode (`lsuc l)        = node (leaf 8 ∷ encode l ∷ [])
encode (l₁ `⊔ l₂)       = node (leaf 9 ∷ encode l₁ ∷ encode l₂ ∷ [])
encode (∃[x⦂ t₁ ] t₂)   = node (leaf 10 ∷ encode t₁ ∷ encode t₂ ∷ [])
encode (e₁ `, e₂)       = node (leaf 11 ∷ encode e₁ ∷ encode e₂ ∷ [])
encode (`proj₁ e)       = node (leaf 12 ∷ encode e ∷ [])
encode (`proj₂ e)       = node (leaf 13 ∷ encode e ∷ [])
encode (e₁ `≡ e₂)       = node (leaf 14 ∷ encode e₁ ∷ encode e₂ ∷ [])
encode `refl            = node (leaf 15 ∷ [])
encode (`subst t e₁ e₂) = node (leaf 16 ∷ encode t ∷ encode e₁ ∷ encode e₂ ∷ [])
encode (`lvl l)         = node (leaf 17 ∷ encode l ∷ [])
encode (`latom e)       = node (leaf 18 ∷ encode e ∷ [])
encode `Unit            = node (leaf 19 ∷ [])
encode `tt              = node (leaf 20 ∷ [])
encode `False           = node (leaf 0 ∷ leaf 4 ∷ [])
encode (`absurd P e)    = node (leaf 0 ∷ leaf 5 ∷ encode P ∷ encode e ∷ [])
encode `ℕ               = node (leaf 0 ∷ leaf 0 ∷ [])
encode `zero            = node (leaf 0 ∷ leaf 1 ∷ [])
encode (`suc k)         = node (leaf 0 ∷ leaf 2 ∷ encode k ∷ [])
encode (`natrec P z s t) = node (leaf 0 ∷ leaf 3 ∷ encode P ∷ encode z ∷ encode s ∷ encode t ∷ [])

compare : ∀ {s n} → Tm s n → Tm s n → Ordering
compare e e' = compareT (encode e) (encode e')

-- Level normal forms ----------------------------------------------------------

-- max(c, a₁ + k₁, …, aₘ + kₘ): the constant c and the atoms (as terms) with
-- their offsets, sorted by `compare` without duplicates.
LNF : ℕ → Set
LNF n = ℕ × List (Term n × ℕ)

-- Merge two sorted atom lists, keeping the larger offset for shared atoms.
merge : ∀ {n} → List (Term n × ℕ) → List (Term n × ℕ) → List (Term n × ℕ)
merge []            ys            = ys
merge xxs@(_ ∷ _)   []            = xxs
merge xxs@(x ∷ xs) yys@(y ∷ ys) =
  case compare (proj₁ x) (proj₁ y)
    less↦    x ∷ merge xs yys
    equal↦   (proj₁ x , proj₂ x ⊔ proj₂ y) ∷ merge xs ys
    greater↦ y ∷ merge xxs ys

-- l₁ ⊔ l₂
join : ∀ {n} → LNF n → LNF n → LNF n
join (c , as) (d , bs) = (c ⊔ d , merge as bs)

-- lsuc l
shift : ∀ {n} → LNF n → LNF n
shift (c , as) = (suc c , map (map₂ suc) as)

-- Read back --------------------------------------------------------------------

lsucⁿ : ∀ {n} → ℕ → Lvl n → Lvl n
lsucⁿ zero    t = t
lsucⁿ (suc k) t = `lsuc (lsucⁿ k t)

maxOffset : ∀ {n} → List (Term n × ℕ) → ℕ
maxOffset []       = 0
maxOffset (x ∷ as) = proj₂ x ⊔ maxOffset as

-- a + k
atomTerm : ∀ {n} → Term n × ℕ → Lvl n
atomTerm (a , k) = lsucⁿ k (`latom a)

-- t₁ ⊔ (t₂ ⊔ (… ⊔ tₘ)), right-nested.
⨆ : ∀ {n} → Lvl n → List (Lvl n) → Lvl n
⨆ t []       = t
⨆ t (u ∷ us) = t `⊔ ⨆ u us

readback : ∀ {n} → LNF n → Lvl n
readback (c , [])           = lsucⁿ c `lzero
readback (c , x ∷ as) =
  if c ≤ᵇ maxOffset (x ∷ as)
  then ⨆ (atomTerm x) (map atomTerm as)
  else ⨆ (atomTerm x) (map atomTerm as ++ [ lsucⁿ c `lzero ])

-- Normalisation ---------------------------------------------------------------

mutual
  -- Normalise every level expression in a term.
  nf : ∀ {s n} → Tm s n → Tm s n
  nf (` x)            = ` x
  nf (`λ[x⦂ A ] e)    = `λ[x⦂ nf A ] nf e
  nf (e₁ · e₂)        = nf e₁ · nf e₂
  nf (∀[x⦂ t₁ ] t₂)   = ∀[x⦂ nf t₁ ] nf t₂
  nf (`Setω l)        = `Setω l
  nf (`Setn l)        = `Setn (nf l)
  nf `Level           = `Level
  nf (`lvl l)         = `lvl (nf l)
  nf (`latom e)       = `latom (nf e)
  nf `lzero           = `lzero
  nf (`lsuc l)        = readback (shift (flatten l))
  nf (l₁ `⊔ l₂)       = readback (join (flatten l₁) (flatten l₂))
  nf (∃[x⦂ t₁ ] t₂)   = ∃[x⦂ nf t₁ ] nf t₂
  nf (e₁ `, e₂)       = nf e₁ `, nf e₂
  nf (`proj₁ e)       = `proj₁ (nf e)
  nf (`proj₂ e)       = `proj₂ (nf e)
  nf (e₁ `≡ e₂)       = nf e₁ `≡ nf e₂
  nf `refl            = `refl
  nf `Unit            = `Unit
  nf `tt              = `tt
  nf `False           = `False
  nf (`absurd P e)    = `absurd (nf P) (nf e)
  nf `ℕ               = `ℕ
  nf `zero            = `zero
  nf (`suc k)         = `suc (nf k)
  nf (`natrec P z s t) = `natrec (nf P) (nf z) (nf s) (nf t)
  nf (`subst t e₁ e₂) = `subst (nf t) (nf e₁) (nf e₂)

  -- The level normal form of a level expression; atoms are normalised
  -- themselves.
  flatten : ∀ {n} → Lvl n → LNF n
  flatten `lzero      = (0 , [])
  flatten (`lsuc l)   = shift (flatten l)
  flatten (l₁ `⊔ l₂)  = join (flatten l₁) (flatten l₂)
  flatten (`latom e)  = (0 , [ (nf e , 0) ])
