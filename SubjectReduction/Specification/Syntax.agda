module univTypes.SubjectReduction.Specification.Syntax where

open import Data.Nat using (ℕ; suc)

open import univTypes.Util.Fin using (Fin)

-- Term operators, loosest to tightest. All bind tighter than the judgements
-- (_↪_, _≈_, _~_, _⊢_⦂_ at 4) and the context extension _,_ (at 5);
-- constructors used as functions (`lsuc, `proj₁, `proj₂, `subst) bind like
-- application, i.e. tightest. _[_] (Substitution) is at 12.
infixr 6 `λ_ ∀[x⦂_]_ ∃[x⦂_]_   -- binders: the body extends to the right
infixr 7 _`,_
infix  8 _`≡_
infix  9 `Setn_ `Setω_          -- `Setn l₁ `⊔ l₂ = `Setn (l₁ `⊔ l₂)
infixl 10 _`⊔_
infixl 11 _·_
infix  13 `_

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
