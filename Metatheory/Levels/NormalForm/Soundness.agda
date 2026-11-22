module univTypes.Metatheory.Levels.NormalForm.Soundness where

open import Data.Bool using (true; false; T)
open import Data.List using (List; []; _∷_; [_]; _++_; map)
open import Data.Nat using (ℕ; zero; suc; _⊔_; _≤_; _≤ᵇ_; z≤n; s≤s)
open import Data.Nat.Properties using (⊔-identityʳ; ≤ᵇ⇒≤; ⊔-sel)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst; cong)

open import univTypes.Specification hiding (_,_)
open import univTypes.Metatheory.Levels.NormalForm
open import univTypes.Metatheory.Levels.NormalForm.Order
open import univTypes.Metatheory.Levels.NormalForm.Merge using (Entries; shiftₑ)

-- Soundness of the normaliser: e ~ nf e.
--
-- A level normal form (c , [(a₁ , k₁), …, (aₘ , kₘ)]) denotes the level
--   ⟦ (c , as) ⟧ = a₁+k₁ ⊔ (… ⊔ (aₘ+kₘ ⊔ c)).
-- `flatten l` denotes a term ~-equal to l, `shift` and `join` denote `lsuc
-- and `⊔, and `readback` builds a term ~-equal to the denotation.

infixr 5 _⨾_
_⨾_ : ∀ {s n} {e₁ e₂ e₃ : Tm s n} → e₁ ~ e₂ → e₂ ~ e₃ → e₁ ~ e₃
_⨾_ = ~-trans

≡→~ : ∀ {s n} {e e' : Tm s n} → e ≡ e' → e ~ e'
≡→~ refl = ~-refl

-- Derived level equations -----------------------------------------------------------

⊔-swap : ∀ {n} {a b c : Lvl n} → a `⊔ (b `⊔ c) ~ b `⊔ (a `⊔ c)
⊔-swap = ~-sym ⊔-assoc ⨾ ~-⊔ ⊔-comm ~-refl ⨾ ⊔-assoc

⊔-inter : ∀ {n} {a b c d : Lvl n} → (a `⊔ b) `⊔ (c `⊔ d) ~ (a `⊔ c) `⊔ (b `⊔ d)
⊔-inter = ⊔-assoc ⨾ ~-⊔ ~-refl ⊔-swap ⨾ ~-sym ⊔-assoc

lzero-⊔ : ∀ {n} {a : Lvl n} → `lzero `⊔ a ~ a
lzero-⊔ = ⊔-comm ⨾ ⊔-lzero

-- a ≤ a + k
≤-lsucⁿ : ∀ {n} k (a : Lvl n) → a `⊔ lsucⁿ k a ~ lsucⁿ k a
≤-lsucⁿ zero    a = ⊔-idem
≤-lsucⁿ (suc k) a =
  ~-⊔ ~-refl (~-sym ⊔-lsuc) ⨾ ~-sym ⊔-assoc ⨾ ~-⊔ (≤-lsucⁿ k a) ~-refl ⨾ ⊔-lsuc

-- a + max(k, j) = (a + k) ⊔ (a + j)
lsucⁿ-⊔ : ∀ {n} k j (a : Lvl n) → lsucⁿ (k ⊔ j) a ~ lsucⁿ k a `⊔ lsucⁿ j a
lsucⁿ-⊔ zero    zero    a = ~-sym ⊔-idem
lsucⁿ-⊔ zero    (suc j) a = ~-sym (≤-lsucⁿ (suc j) a)
lsucⁿ-⊔ (suc k) zero    a = ~-sym (≤-lsucⁿ (suc k) a) ⨾ ⊔-comm
lsucⁿ-⊔ (suc k) (suc j) a = ~-lsuc (lsucⁿ-⊔ k j a) ⨾ lsuc-⊔

-- c ≤ k → c ≤ a + k
absorb : ∀ {n} {c k} {a : Lvl n} → c ≤ k → lsucⁿ c `lzero `⊔ lsucⁿ k a ~ lsucⁿ k a
absorb z≤n     = lzero-⊔
absorb (s≤s p) = ~-sym lsuc-⊔ ⨾ ~-lsuc (absorb p)

-- Denotation ------------------------------------------------------------------------

⟦_⟧ₗ : ∀ {n} → Entries n → Lvl n → Lvl n
⟦ []     ⟧ₗ t = t
⟦ x ∷ xs ⟧ₗ t = atomTerm x `⊔ ⟦ xs ⟧ₗ t

⟦_⟧ : ∀ {n} → LNF n → Lvl n
⟦ c , as ⟧ = ⟦ as ⟧ₗ (lsucⁿ c `lzero)

⟦⟧ₗ-cong : ∀ {n} (xs : Entries n) {t t'} → t ~ t' → ⟦ xs ⟧ₗ t ~ ⟦ xs ⟧ₗ t'
⟦⟧ₗ-cong []       p = p
⟦⟧ₗ-cong (x ∷ xs) p = ~-⊔ ~-refl (⟦⟧ₗ-cong xs p)

pull-left : ∀ {n} (ys : Entries n) {t u} → ⟦ ys ⟧ₗ (t `⊔ u) ~ t `⊔ ⟦ ys ⟧ₗ u
pull-left []       = ~-refl
pull-left (y ∷ ys) = ~-⊔ ~-refl (pull-left ys) ⨾ ⊔-swap

pull-right : ∀ {n} (xs : Entries n) {t u} → ⟦ xs ⟧ₗ (t `⊔ u) ~ ⟦ xs ⟧ₗ t `⊔ u
pull-right []       = ~-refl
pull-right (x ∷ xs) = ~-⊔ ~-refl (pull-right xs) ⨾ ~-sym ⊔-assoc

sem-shiftₗ : ∀ {n} (xs : Entries n) {t} → ⟦ shiftₑ xs ⟧ₗ (`lsuc t) ~ `lsuc (⟦ xs ⟧ₗ t)
sem-shiftₗ []            = ~-refl
sem-shiftₗ ((a , k) ∷ xs) = ~-⊔ ~-refl (sem-shiftₗ xs) ⨾ ~-sym lsuc-⊔

sem-shift : ∀ {n} (L : LNF n) → ⟦ shift L ⟧ ~ `lsuc ⟦ L ⟧
sem-shift (c , as) = sem-shiftₗ as

mutual
  sem-merge : ∀ {n} (xs ys : Entries n) {t u v} → v ~ t `⊔ u
    → ⟦ merge xs ys ⟧ₗ v ~ ⟦ xs ⟧ₗ t `⊔ ⟦ ys ⟧ₗ u
  sem-merge []            ys p = ⟦⟧ₗ-cong ys p ⨾ pull-left ys
  sem-merge ((a , k) ∷ xs) ys p = sem-merge-∷ a k xs ys p

  sem-merge-∷ : ∀ {n} (a : Term n) k xs ys {t u v} → v ~ t `⊔ u
    → ⟦ merge ((a , k) ∷ xs) ys ⟧ₗ v ~ ⟦ (a , k) ∷ xs ⟧ₗ t `⊔ ⟦ ys ⟧ₗ u
  sem-merge-∷ a k xs []            p = ⟦⟧ₗ-cong ((a , k) ∷ xs) p ⨾ pull-right ((a , k) ∷ xs)
  sem-merge-∷ a k xs ((b , j) ∷ ys) p with compare a b in ab
  ... | less    = ~-⊔ ~-refl (sem-merge xs ((b , j) ∷ ys) p) ⨾ ~-sym ⊔-assoc
  ... | equal   with refl ← compare-equal a b ab = ~-⊔ (lsucⁿ-⊔ k j (`latom a)) (sem-merge xs ys p) ⨾ ⊔-inter
  ... | greater = ~-⊔ ~-refl (sem-merge-∷ a k xs ys p) ⨾ ⊔-swap

sem-join : ∀ {n} (L M : LNF n) → ⟦ join L M ⟧ ~ ⟦ L ⟧ `⊔ ⟦ M ⟧
sem-join (c , as) (d , bs) = sem-merge as bs (lsucⁿ-⊔ c d `lzero)

-- Readback ------------------------------------------------------------------------

⨆-++ : ∀ {n} (x : Term n × ℕ) xs t → ⨆ (atomTerm x) (map atomTerm xs ++ [ t ]) ≡ ⟦ x ∷ xs ⟧ₗ t
⨆-++ x []       t = refl
⨆-++ x (y ∷ ys) t = cong (atomTerm x `⊔_) (⨆-++ y ys t)

⨆-split : ∀ {n} (x : Term n × ℕ) xs t → ⟦ x ∷ xs ⟧ₗ t ~ ⨆ (atomTerm x) (map atomTerm xs) `⊔ t
⨆-split x []       t = ~-refl
⨆-split x (y ∷ ys) t = ~-⊔ ~-refl (⨆-split y ys t) ⨾ ~-sym ⊔-assoc

-- The constant c is absorbed if it is at most some offset.
below : ∀ {n} c (x : Term n × ℕ) xs → c ≤ maxOffset (x ∷ xs)
  → lsucⁿ c `lzero `⊔ ⨆ (atomTerm x) (map atomTerm xs) ~ ⨆ (atomTerm x) (map atomTerm xs)
below c (a , k) []       p = absorb (subst (c ≤_) (⊔-identityʳ k) p)
below c (a , k) (y ∷ ys) p with ⊔-sel k (maxOffset (y ∷ ys))
... | inj₁ e = ~-sym ⊔-assoc ⨾ ~-⊔ (absorb (subst (c ≤_) e p)) ~-refl
... | inj₂ e = ⊔-swap ⨾ ~-⊔ ~-refl (below c y ys (subst (c ≤_) e p))

readback-sem : ∀ {n} (L : LNF n) → readback L ~ ⟦ L ⟧
readback-sem (c , [])     = ~-refl
readback-sem (c , x ∷ xs) with c ≤ᵇ maxOffset (x ∷ xs) in eq
... | true  = ~-sym (⨆-split x xs _ ⨾ ⊔-comm ⨾ below c x xs (≤ᵇ⇒≤ c _ (subst T (sym eq) tt)))
... | false = ≡→~ (⨆-++ x xs _)

-- Soundness -----------------------------------------------------------------------

mutual
  sound : ∀ {s n} (e : Tm s n) → e ~ nf e
  sound (` x)            = ~-refl
  sound (`λ[x⦂ A ] e)    = ~-λ (sound A) (sound e)
  sound (e₁ · e₂)        = ~-· (sound e₁) (sound e₂)
  sound (∀[x⦂ t₁ ] t₂)   = ~-∀ (sound t₁) (sound t₂)
  sound (`Setω l)        = ~-refl
  sound (`Setn l)        = ~-Setn (sound l)
  sound `Level           = ~-refl
  sound (`lvl l)         = ~-lvl (sound l)
  sound (`latom e)       = ~-latom (sound e)
  sound `lzero           = ~-refl
  sound (`lsuc l)        =
    ~-lsuc (sem-flatten l) ⨾ ~-sym (sem-shift (flatten l)) ⨾ ~-sym (readback-sem (shift (flatten l)))
  sound (l₁ `⊔ l₂)       =
    ~-⊔ (sem-flatten l₁) (sem-flatten l₂) ⨾ ~-sym (sem-join (flatten l₁) (flatten l₂))
      ⨾ ~-sym (readback-sem (join (flatten l₁) (flatten l₂)))
  sound (∃[x⦂ t₁ ] t₂)   = ~-∃ (sound t₁) (sound t₂)
  sound (e₁ `, e₂)       = ~-, (sound e₁) (sound e₂)
  sound (`proj₁ e)       = ~-proj₁ (sound e)
  sound (`proj₂ e)       = ~-proj₂ (sound e)
  sound (e₁ `≡ e₂)       = ~-≡ (sound e₁) (sound e₂)
  sound `refl            = ~-refl
  sound `Unit            = ~-refl
  sound `tt              = ~-refl
  sound `False           = ~-refl
  sound (`absurd P e)    = ~-absurd (sound P) (sound e)
  sound `ℕ               = ~-refl
  sound `zero            = ~-refl
  sound (`suc k)         = ~-suc (sound k)
  sound (`natrec P z s t) = ~-natrec (sound P) (sound z) (sound s) (sound t)
  sound (`subst t e₁ e₂) = ~-subst (sound t) (sound e₁) (sound e₂)

  sem-flatten : ∀ {n} (l : Lvl n) → l ~ ⟦ flatten l ⟧
  sem-flatten `lzero     = ~-refl
  sem-flatten (`lsuc l)  = ~-lsuc (sem-flatten l) ⨾ ~-sym (sem-shift (flatten l))
  sem-flatten (l₁ `⊔ l₂) =
    ~-⊔ (sem-flatten l₁) (sem-flatten l₂) ⨾ ~-sym (sem-join (flatten l₁) (flatten l₂))
  sem-flatten (`latom e) = ~-latom (sound e) ⨾ ~-sym ⊔-lzero
