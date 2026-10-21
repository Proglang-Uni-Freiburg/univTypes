module univTypes.SubjectReduction.Specification.Syntax where

open import Data.Nat using (ℕ; suc)

open import univTypes.Util.Fin using (Fin)

infix  5 `λ_
infixl 7 _·_
infix  9 `_

data Term : ℕ → Set where
  `_      : ∀ {n} → Fin n → Term n
  `λ_     : ∀ {n} → Term (suc n) → Term n
  _·_     : ∀ {n} → Term n → Term n → Term n
  ∀[x⦂_]_ : ∀ {n} → Term n → Term (suc n) → Term n

    -- My Extension
  `Setω_  : ∀ {n} (l : Term n) → Term n
  `Setn_  : ∀ {n} (l : Term n) → Term n
  `Level  : ∀ {n} → Term n
  `lzero  : ∀ {n} → Term n
  `lsuc   : ∀ {n} → Term n → Term n
  _`⊔_    : ∀ {n} → Term n → Term n → Term n

  -- Extension
  ∃[x⦂_]_ : ∀ {n} → Term n → Term (suc n) → Term n
  _`,_    : ∀ {n} → Term n → Term n → Term n
  `proj₁  : ∀ {n} → Term n → Term n
  `proj₂  : ∀ {n} → Term n → Term n
  _`≡_    : ∀ {n} → Term n → Term n → Term n
  `refl   : ∀ {n} → Term n
  `subst  : ∀ {n} → Term (suc n) → Term n → Term n → Term n

`Set : ∀ {n} → Term n
`Set = `Setn (`lzero)
