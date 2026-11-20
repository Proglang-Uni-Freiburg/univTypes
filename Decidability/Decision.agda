module univTypes.Decidability.Decision where

open import Data.Product using (∃-syntax; _×_) renaming (_,_ to ⟨_,_⟩)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Nullary using (Dec; yes; no)

open import univTypes.SubjectReduction.Specification
open import univTypes.SubjectReduction.ConversionProperties using (≈-sym; ≈-trans; ↪*→≈; ~→≈)
open import univTypes.SubjectReduction.Progress using (progress; progressₗ)
open import univTypes.SubjectReduction.SubjectReduction using (subject-reduction; subject-reductionₗ)
open import univTypes.SubjectReduction.LevelEqualityDecision using (_~?_)
open import univTypes.Decidability.Statement
open import univTypes.Decidability.NormalForms using (≈-Value)

-- The two reductions of the proof, independent of how strong normalisation
-- is proven:
--   strong normalisation → normalisation → decidability of conversion.

-- A normaliser from strong normalisation ------------------------------------------

-- Take the step that progress finds, keep the typing by subject reduction,
-- and recurse on the SN proof.

normalise : ∀ {n} {Γ : Context n} {e t : Term n}
  → Γ ⊢ e ⦂ t → SN e → ∃[ v ] e ↪* v × Value v
normalise ⊢e (sn h) with progress ⊢e
... | inj₁ V             = ⟨ _ , ⟨ ↪*-refl , V ⟩ ⟩
... | inj₂ ⟨ _ , r ⟩ with normalise (subject-reduction ⊢e r) (h r)
...   | ⟨ v , ⟨ rs , V ⟩ ⟩ = ⟨ v , ⟨ ↪*-step r rs , V ⟩ ⟩

normaliseₗ : ∀ {n} {Γ : Context n} {l : Lvl n}
  → Γ ⊢ₗ l → SN l → ∃[ v ] l ↪* v × Value v
normaliseₗ ⊢l (sn h) with progressₗ ⊢l
... | inj₁ V             = ⟨ _ , ⟨ ↪*-refl , V ⟩ ⟩
... | inj₂ ⟨ _ , r ⟩ with normaliseₗ (subject-reductionₗ ⊢l r) (h r)
...   | ⟨ v , ⟨ rs , V ⟩ ⟩ = ⟨ v , ⟨ ↪*-step r rs , V ⟩ ⟩

SN→Normalisation : StrongNormalisation → Normalisation
SN→Normalisation S ⊢Γ ⊢e = normalise ⊢e (S ⊢Γ ⊢e)

SN→Normalisationₗ : StrongNormalisationₗ → Normalisationₗ
SN→Normalisationₗ S ⊢Γ ⊢l = normaliseₗ ⊢l (S ⊢Γ ⊢l)

-- Decidability from normalisation ---------------------------------------------------

-- e₁ ≈ e₂ iff their normal forms are convertible iff they are ~-equal
-- (≈-Value), which the level normaliser decides.

private
  decide : ∀ {s n} {e₁ e₂ v₁ v₂ : Tm s n}
    → e₁ ↪* v₁ → Value v₁ → e₂ ↪* v₂ → Value v₂ → Dec (e₁ ≈ e₂)
  decide {v₁ = v₁} {v₂} r₁ V₁ r₂ V₂ with v₁ ~? v₂
  ... | yes p = yes (≈-trans (↪*→≈ r₁) (≈-trans (~→≈ p) (≈-sym (↪*→≈ r₂))))
  ... | no ¬p = no λ q → ¬p (≈-Value V₁ V₂ (≈-trans (≈-sym (↪*→≈ r₁)) (≈-trans q (↪*→≈ r₂))))

Normalisation→Decidable-≈ : Normalisation → Decidable-≈
Normalisation→Decidable-≈ N ⊢Γ ⊢e₁ ⊢e₂
  with N ⊢Γ ⊢e₁ | N ⊢Γ ⊢e₂
... | ⟨ _ , ⟨ r₁ , V₁ ⟩ ⟩ | ⟨ _ , ⟨ r₂ , V₂ ⟩ ⟩ = decide r₁ V₁ r₂ V₂

Normalisationₗ→Decidable-≈ₗ : Normalisationₗ → Decidable-≈ₗ
Normalisationₗ→Decidable-≈ₗ N ⊢Γ ⊢l₁ ⊢l₂
  with N ⊢Γ ⊢l₁ | N ⊢Γ ⊢l₂
... | ⟨ _ , ⟨ r₁ , V₁ ⟩ ⟩ | ⟨ _ , ⟨ r₂ , V₂ ⟩ ⟩ = decide r₁ V₁ r₂ V₂
