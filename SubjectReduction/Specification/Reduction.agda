module univTypes.SubjectReduction.Specification.Reduction where

open import Data.Nat using (suc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import univTypes.SubjectReduction.Specification.Syntax
open import univTypes.SubjectReduction.Specification.Substitution

infix  4 _↪_ _↪*_

data _↪_ : ∀ {n} → Term n → Term n → Set where
  β-λ : ∀ {n} {e₁ : Term (suc n)} {e₂ : Term n}
    → (`λ e₁) · e₂ ↪ e₁ [ e₂ ]

  ξ-λ : ∀ {n} {e e' : Term (suc n)}
    → e ↪ e'
    ---------------
    → `λ e ↪ `λ e'

  ξ-·₁ : ∀ {n} {e₁ e₂ e₁' : Term n}
    → e₁ ↪ e₁'
    ---------------------
    → e₁ · e₂ ↪ e₁' · e₂ 

  ξ-·₂ : ∀ {n} {e₁ e₂ e₂' : Term n}
    → e₂ ↪ e₂'
    ---------------------
    → e₁ · e₂ ↪ e₁ · e₂'

  ξ-∀₁ : ∀ {n} {t₁ t₁' : Term n} {t₂ : Term (suc n)}
    → t₁ ↪ t₁'
    -------------------------------
    → ∀[x⦂ t₁ ] t₂ ↪ ∀[x⦂ t₁' ] t₂

  ξ-∀₂ : ∀ {n} {t₁ : Term n} {t₂ t₂' : Term (suc n)}
    → t₂ ↪ t₂'
    -------------------------------
    → ∀[x⦂ t₁ ] t₂ ↪ ∀[x⦂ t₁ ] t₂'

  β-proj₁ : ∀ {n} {e₁ e₂ : Term n}
    → `proj₁ (e₁ `, e₂) ↪ e₁

  β-proj₂ : ∀ {n} {e₁ e₂ : Term n}
    → `proj₂ (e₁ `, e₂) ↪ e₂

  β-subst : ∀ {n} {t : Term (suc n)} {e : Term n}
    → `subst t `refl e ↪ e

  ξ-∃₁ : ∀ {n} {t₁ t₁' : Term n} {t₂ : Term (suc n)}
    → t₁ ↪ t₁'
    -------------------------------
    → ∃[x⦂ t₁ ] t₂ ↪ ∃[x⦂ t₁' ] t₂

  ξ-∃₂ : ∀ {n} {t₁ : Term n} {t₂ t₂' : Term (suc n)}
    → t₂ ↪ t₂'
    -------------------------------
    → ∃[x⦂ t₁ ] t₂ ↪ ∃[x⦂ t₁ ] t₂'

  ξ-proj₁ : ∀ {n} {e e' : Term n}
    → e ↪ e'
    → `proj₁ e ↪ `proj₁ e'

  ξ-proj₂ : ∀ {n} {e e' : Term n}
    → e ↪ e'
    → `proj₂ e ↪ `proj₂ e'

  ξ-,₁ : ∀ {n} {e₁ e₁' e₂ : Term n}
    → e₁ ↪ e₁'
    → (e₁ `, e₂) ↪ (e₁' `, e₂)

  ξ-,₂ : ∀ {n} {e₁ e₂ e₂' : Term n}
    → e₂ ↪ e₂'
    → (e₁ `, e₂) ↪ (e₁ `, e₂')

  ξ-≡₁ : ∀ {n} {t₁ t₁' : Term n} {t₂ : Term n}
    → t₁ ↪ t₁'
    -------------------------------
    → (t₁ `≡ t₂) ↪ (t₁' `≡ t₂)

  ξ-≡₂ : ∀ {n} {t₁ : Term n} {t₂ t₂' : Term n}
    → t₂ ↪ t₂'
    -------------------------------
    → (t₁ `≡ t₂) ↪ (t₁ `≡ t₂')

  ξ-subst₁ : ∀ {n} {t t' : Term (suc n)} {e₁ e₂ : Term n}
    → t ↪ t'
    → `subst t e₁ e₂ ↪ `subst t' e₁ e₂

  ξ-subst₂ : ∀ {n} {t : Term (suc n)} {e₁ e₁' e₂ : Term n}
    → e₁ ↪ e₁'
    → `subst t e₁ e₂ ↪ `subst t e₁' e₂

  ξ-subst₃ : ∀ {n} {t : Term (suc n)} {e₁ e₂ e₂' : Term n}
    → e₂ ↪ e₂'
    → `subst t e₁ e₂ ↪ `subst t e₁ e₂'

-- New
  ξ-⊔₁ : ∀ {n} {t₁ t₁' : Term n} {t₂ : Term n}
    → t₁ ↪ t₁'
    -------------------------------
    → (t₁ `⊔ t₂) ↪ (t₁' `⊔ t₂)

  ξ-⊔₂ : ∀ {n} {t₁ : Term n} {t₂ t₂' : Term n}
    → t₂ ↪ t₂'
    -------------------------------
    → (t₁ `⊔ t₂) ↪ (t₁ `⊔ t₂')

  ξ-lsuc : ∀ {n} {l l' : Term n}
    → l ↪ l'
    → `lsuc l ↪ `lsuc l'

  ξ-Setn : ∀ {n} {l l' : Term n}
    → l ↪ l'
    → `Setn l ↪ `Setn l'

  ξ-Setω : ∀ {n} {l l' : Term n}
    → l ↪ l'
    → `Setω l ↪ `Setω l'

-- Reflexive, Transitive Closure of Reduction

data _↪*_ : ∀ {n} → Term n → Term n → Set where
  ↪*-refl : ∀ {n} {e : Term n}
    → e ↪* e
  ↪*-step : ∀ {n} {e₁ e₂ e₃ : Term n}
    → e₁ ↪  e₂
    → e₂ ↪* e₃
    → e₁ ↪* e₃

↪*-trans : ∀ {n} {e₁ e₂ e₃ : Term n}
  → e₁ ↪* e₂
  → e₂ ↪* e₃
  → e₁ ↪* e₃
↪*-trans ↪*-refl q = q
↪*-trans (↪*-step x p) q = ↪*-step x (↪*-trans p q)

module ↪*-Reasoning where
  infix 1 begin_
  infixr 2 _↪⟨_⟩_ _↪*⟨_⟩_ _≡⟨_⟩_ _≡⟨⟩_
  infix 3 _∎

  begin_ : ∀ {n} {e₁ e₂ : Term n} → e₁ ↪* e₂ → e₁ ↪* e₂
  begin p = p

  _↪⟨_⟩_ : ∀ {n} (e₁ {e₂} {e₃} : Term n) → e₁ ↪ e₂ → e₂ ↪* e₃ → e₁ ↪* e₃
  _ ↪⟨ p ⟩ q = ↪*-step p q

  _↪*⟨_⟩_ : ∀ {n} (e₁ {e₂} {e₃} : Term n) → e₁ ↪* e₂ → e₂ ↪* e₃ → e₁ ↪* e₃
  _ ↪*⟨ p ⟩ q = ↪*-trans p q

  _≡⟨_⟩_ : ∀ {n} (e₁ {e₂} {e₃} : Term n) → e₁ ≡ e₂ → e₂ ↪* e₃ → e₁ ↪* e₃
  _ ≡⟨ refl ⟩ q = q

  _≡⟨⟩_ : ∀ {n} (e₁ {e₂} {e₃} : Term n) → e₁ ↪* e₂ → e₁ ↪* e₂
  _ ≡⟨⟩ q = q

  _∎ : ∀ {n} (e : Term n) → e ↪* e
  _ ∎ = ↪*-refl
