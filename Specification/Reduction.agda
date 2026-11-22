module univTypes.Specification.Reduction where

open import Data.Nat using (suc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import univTypes.Specification.Syntax
open import univTypes.Specification.Substitution

infix  4 _↪_ _↪*_

data _↪_ : ∀ {s n} → Tm s n → Tm s n → Set where
  β-λ : ∀ {n} {A : Term n} {e₁ : Term (suc n)} {e₂ : Term n}
    → (`λ[x⦂ A ] e₁) · e₂ ↪ e₁ [ e₂ ]

  ξ-λ : ∀ {n} {A : Term n} {e e' : Term (suc n)}
    → e ↪ e'
    ---------------
    → `λ[x⦂ A ] e ↪ `λ[x⦂ A ] e'

  ξ-λ₁ : ∀ {n} {A A' : Term n} {e : Term (suc n)}
    → A ↪ A'
    → `λ[x⦂ A ] e ↪ `λ[x⦂ A' ] e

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
  β-latom : ∀ {n} {l : Lvl n}
    → `latom (`lvl l) ↪ l

  ξ-lvl : ∀ {n} {l l' : Lvl n}
    → l ↪ l'
    → `lvl l ↪ `lvl l'

  ξ-latom : ∀ {n} {e e' : Term n}
    → e ↪ e'
    → `latom e ↪ `latom e'

  ξ-⊔₁ : ∀ {n} {t₁ t₁' : Lvl n} {t₂ : Lvl n}
    → t₁ ↪ t₁'
    -------------------------------
    → (t₁ `⊔ t₂) ↪ (t₁' `⊔ t₂)

  ξ-⊔₂ : ∀ {n} {t₁ : Lvl n} {t₂ t₂' : Lvl n}
    → t₂ ↪ t₂'
    -------------------------------
    → (t₁ `⊔ t₂) ↪ (t₁ `⊔ t₂')

  ξ-lsuc : ∀ {n} {l l' : Lvl n}
    → l ↪ l'
    → `lsuc l ↪ `lsuc l'

  ξ-Setn : ∀ {n} {l l' : Lvl n}
    → l ↪ l'
    → `Setn l ↪ `Setn l'

  ξ-suc :  ∀ {n} {k k' : Term n}
    → k ↪  k'
    → `suc k ↪  `suc k'

  β-natrec-zero : ∀ {n} {P z s : Term n}
    → `natrec P z s `zero ↪ z

  β-natrec-suc : ∀ {n} {P z s k : Term n}
    → `natrec P z s (`suc k) ↪ s · k · `natrec P z s k

  ξ-natrec₁ : ∀ {n} {P P' z s t : Term n} → P ↪ P' → `natrec P z s t ↪ `natrec P' z s t
  ξ-natrec₂ : ∀ {n} {P z z' s t : Term n} → z ↪ z' → `natrec P z s t ↪ `natrec P z' s t
  ξ-natrec₃ : ∀ {n} {P z s s' t : Term n} → s ↪ s' → `natrec P z s t ↪ `natrec P z s' t
  ξ-natrec₄ : ∀ {n} {P z s t t' : Term n} → t ↪ t' → `natrec P z s t ↪ `natrec P z s t'

  -- absurd never reduces at the root: False has no members.
  ξ-absurd₁ : ∀ {n} {P P' e : Term n} → P ↪ P' → `absurd P e ↪ `absurd P' e
  ξ-absurd₂ : ∀ {n} {P e e' : Term n} → e ↪ e' → `absurd P e ↪ `absurd P e'

-- Reflexive, Transitive Closure of Reduction

data _↪*_ : ∀ {s n} → Tm s n → Tm s n → Set where
  ↪*-refl : ∀ {s n} {e : Tm s n}
    → e ↪* e
  ↪*-step : ∀ {s n} {e₁ e₂ e₃ : Tm s n}
    → e₁ ↪  e₂
    → e₂ ↪* e₃
    → e₁ ↪* e₃

↪*-trans : ∀ {s n} {e₁ e₂ e₃ : Tm s n}
  → e₁ ↪* e₂
  → e₂ ↪* e₃
  → e₁ ↪* e₃
↪*-trans ↪*-refl q = q
↪*-trans (↪*-step x p) q = ↪*-step x (↪*-trans p q)

module ↪*-Reasoning where
  infix 1 begin_
  infixr 2 _↪⟨_⟩_ _↪*⟨_⟩_ _≡⟨_⟩_ _≡⟨⟩_
  infix 3 _∎

  begin_ : ∀ {s n} {e₁ e₂ : Tm s n} → e₁ ↪* e₂ → e₁ ↪* e₂
  begin p = p

  _↪⟨_⟩_ : ∀ {s n} (e₁ {e₂} {e₃} : Tm s n) → e₁ ↪ e₂ → e₂ ↪* e₃ → e₁ ↪* e₃
  _ ↪⟨ p ⟩ q = ↪*-step p q

  _↪*⟨_⟩_ : ∀ {s n} (e₁ {e₂} {e₃} : Tm s n) → e₁ ↪* e₂ → e₂ ↪* e₃ → e₁ ↪* e₃
  _ ↪*⟨ p ⟩ q = ↪*-trans p q

  _≡⟨_⟩_ : ∀ {s n} (e₁ {e₂} {e₃} : Tm s n) → e₁ ≡ e₂ → e₂ ↪* e₃ → e₁ ↪* e₃
  _ ≡⟨ refl ⟩ q = q

  _≡⟨⟩_ : ∀ {s n} (e₁ {e₂} {e₃} : Tm s n) → e₁ ↪* e₂ → e₁ ↪* e₂
  _ ≡⟨⟩ q = q

  _∎ : ∀ {s n} (e : Tm s n) → e ↪* e
  _ ∎ = ↪*-refl
