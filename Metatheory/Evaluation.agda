module univTypes.Metatheory.Evaluation where

-- An evaluator for closed well-typed terms, with fuel: take the step that
-- progress finds, keep the typing by subject reduction, and stop at a value.
-- It computes inside Agda, so `car n ⊢e ≡ just v` can be shown by refl
-- (see Examples/Issue).

open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Product using () renaming (_,_ to ⟨_,_⟩)
open import Data.Sum using (inj₁; inj₂)

open import univTypes.Specification
open import univTypes.Metatheory.Typing.Progress using (progress)
open import univTypes.Metatheory.Typing.SubjectReduction using (subject-reduction)

-- The term a value is about.
devalue : {e : Term 0} → Value e → Term 0
devalue {e} _ = e

car : {e T : Term 0} (gas : ℕ) → ∅ ⊢ e ⦂ T → Maybe (Term 0)
car zero    _  = nothing
car (suc g) te with progress te
... | inj₁ v              = just (devalue v)
... | inj₂ ⟨ e' , red ⟩   = car g (subject-reduction te red)
