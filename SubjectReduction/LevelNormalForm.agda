module univTypes.SubjectReduction.LevelNormalForm where

open import Data.Bool using (if_then_else_)
open import Data.List using (List; []; _∷_; [_]; _++_; map)
open import Data.Nat using (ℕ; zero; suc; _⊔_; _≤ᵇ_)
open import Data.Product using (_×_; _,_; proj₁)

open import univTypes.Util.Fin using (Fin; zero; suc)
open import univTypes.SubjectReduction.Specification hiding (_,_)

-- A normal form for level equality _~_: `nf` normalises every level
-- expression inside a term to a canonical representative, so that
-- (to be proven) u ~ u' iff nf u ≡ nf u'.
--
-- A level expression is a tree of `lzero, `lsuc and `⊔ over *atoms*: all
-- other terms (variables, neutral terms, ...). It denotes
--   max(c, a₁ + k₁, …, aₘ + kₘ)
-- and is normalised to that form with
--   * atoms normalised first (so ~-equal atoms become identical),
--   * one entry per atom, carrying its largest offset,
--   * atoms sorted by a fixed total order on terms,
--   * the constant c dropped if some offset kᵢ ≥ c (as aᵢ + kᵢ ≥ kᵢ).

-- Total order on terms --------------------------------------------------------

data Ordering : Set where
  less equal greater : Ordering

_then_ : Ordering → Ordering → Ordering
less    then _ = less
equal   then o = o
greater then _ = greater

compareℕ : ℕ → ℕ → Ordering
compareℕ zero    zero    = equal
compareℕ zero    (suc _) = less
compareℕ (suc _) zero    = greater
compareℕ (suc m) (suc n) = compareℕ m n

compareFin : ∀ {n} → Fin n → Fin n → Ordering
compareFin zero    zero    = equal
compareFin zero    (suc _) = less
compareFin (suc _) zero    = greater
compareFin (suc x) (suc y) = compareFin x y

-- Position of the head constructor, used to order terms with different heads.
tag : ∀ {n} → Term n → ℕ
tag (` _)            = 0
tag (`λ _)           = 1
tag (_ · _)          = 2
tag (∀[x⦂ _ ] _)     = 3
tag (`Setω _)        = 4
tag (`Setn _)        = 5
tag `Level           = 6
tag `lzero           = 7
tag (`lsuc _)        = 8
tag (_ `⊔ _)         = 9
tag (∃[x⦂ _ ] _)     = 10
tag (_ `, _)         = 11
tag (`proj₁ _)       = 12
tag (`proj₂ _)       = 13
tag (_ `≡ _)         = 14
tag `refl            = 15
tag (`subst _ _ _)   = 16

-- Lexicographic: head constructor first, then the arguments from left to right.
compare : ∀ {n} → Term n → Term n → Ordering
compare (` x)              (` y)                 = compareFin x y
compare (`λ e)             (`λ e')               = compare e e'
compare (e₁ · e₂)          (e₁' · e₂')           = compare e₁ e₁' then compare e₂ e₂'
compare (∀[x⦂ t₁ ] t₂)     (∀[x⦂ t₁' ] t₂')      = compare t₁ t₁' then compare t₂ t₂'
compare (`Setω l)          (`Setω l')            = compare l l'
compare (`Setn l)          (`Setn l')            = compare l l'
compare `Level             `Level                = equal
compare `lzero             `lzero                = equal
compare (`lsuc l)          (`lsuc l')            = compare l l'
compare (l₁ `⊔ l₂)         (l₁' `⊔ l₂')          = compare l₁ l₁' then compare l₂ l₂'
compare (∃[x⦂ t₁ ] t₂)     (∃[x⦂ t₁' ] t₂')      = compare t₁ t₁' then compare t₂ t₂'
compare (e₁ `, e₂)         (e₁' `, e₂')          = compare e₁ e₁' then compare e₂ e₂'
compare (`proj₁ e)         (`proj₁ e')           = compare e e'
compare (`proj₂ e)         (`proj₂ e')           = compare e e'
compare (e₁ `≡ e₂)         (e₁' `≡ e₂')          = compare e₁ e₁' then compare e₂ e₂'
compare `refl              `refl                 = equal
compare (`subst t e₁ e₂)   (`subst t' e₁' e₂')   =
  compare t t' then (compare e₁ e₁' then compare e₂ e₂')
compare e                  e'                    = compareℕ (tag e) (tag e')

-- Level normal forms ----------------------------------------------------------

-- max(c, a₁ + k₁, …, aₘ + kₘ): the constant c and the atoms with their
-- offsets, sorted by `compare` without duplicates.
LNF : ℕ → Set
LNF n = ℕ × List (Term n × ℕ)

-- Merge two sorted atom lists, keeping the larger offset for shared atoms.
merge : ∀ {n} → List (Term n × ℕ) → List (Term n × ℕ) → List (Term n × ℕ)
merge []             ys = ys
merge ((a , k) ∷ xs) ys = go ys
  where
  go : List _ → List _
  go []             = (a , k) ∷ xs
  go ((b , j) ∷ ys) with compare a b
  ... | less    = (a , k) ∷ merge xs ((b , j) ∷ ys)
  ... | equal   = (a , k ⊔ j) ∷ merge xs ys
  ... | greater = (b , j) ∷ go ys

-- l₁ ⊔ l₂
join : ∀ {n} → LNF n → LNF n → LNF n
join (c , as) (d , bs) = (c ⊔ d , merge as bs)

-- lsuc l
shift : ∀ {n} → LNF n → LNF n
shift (c , as) = (suc c , map (λ { (a , k) → (a , suc k) }) as)

-- Read back --------------------------------------------------------------------

lsucⁿ : ∀ {n} → ℕ → Term n → Term n
lsucⁿ zero    t = t
lsucⁿ (suc k) t = `lsuc (lsucⁿ k t)

maxOffset : ∀ {n} → List (Term n × ℕ) → ℕ
maxOffset []             = 0
maxOffset ((_ , k) ∷ as) = k ⊔ maxOffset as

-- t₁ ⊔ (t₂ ⊔ (… ⊔ tₘ)), right-nested.
⨆ : ∀ {n} → Term n → List (Term n) → Term n
⨆ t []       = t
⨆ t (u ∷ us) = t `⊔ ⨆ u us

readback : ∀ {n} → LNF n → Term n
readback (c , [])           = lsucⁿ c `lzero
readback (c , (a , k) ∷ as) =
  if c ≤ᵇ maxOffset ((a , k) ∷ as)
  then ⨆ (lsucⁿ k a) atoms
  else ⨆ (lsucⁿ k a) (atoms ++ [ lsucⁿ c `lzero ])
  where
  atoms = map (λ { (b , j) → lsucⁿ j b }) as

-- Normalisation ---------------------------------------------------------------

mutual
  -- Normalise every level expression in a term.
  nf : ∀ {n} → Term n → Term n
  nf (` x)            = ` x
  nf (`λ e)           = `λ (nf e)
  nf (e₁ · e₂)        = nf e₁ · nf e₂
  nf (∀[x⦂ t₁ ] t₂)   = ∀[x⦂ nf t₁ ] nf t₂
  nf (`Setω l)        = `Setω (nf l)
  nf (`Setn l)        = `Setn (nf l)
  nf `Level           = `Level
  nf `lzero           = `lzero
  nf (`lsuc l)        = readback (shift (flatten l))
  nf (l₁ `⊔ l₂)       = readback (join (flatten l₁) (flatten l₂))
  nf (∃[x⦂ t₁ ] t₂)   = ∃[x⦂ nf t₁ ] nf t₂
  nf (e₁ `, e₂)       = nf e₁ `, nf e₂
  nf (`proj₁ e)       = `proj₁ (nf e)
  nf (`proj₂ e)       = `proj₂ (nf e)
  nf (e₁ `≡ e₂)       = nf e₁ `≡ nf e₂
  nf `refl            = `refl
  nf (`subst t e₁ e₂) = `subst (nf t) (nf e₁) (nf e₂)

  -- The level normal form of a level expression; anything that is not
  -- `lzero, `lsuc or `⊔ is an atom (normalised itself).
  flatten : ∀ {n} → Term n → LNF n
  flatten `lzero      = (0 , [])
  flatten (`lsuc l)   = shift (flatten l)
  flatten (l₁ `⊔ l₂)  = join (flatten l₁) (flatten l₂)
  flatten e           = (0 , [ (nf e , 0) ])
