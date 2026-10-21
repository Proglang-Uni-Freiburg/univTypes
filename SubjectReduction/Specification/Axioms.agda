module univTypes.SubjectReduction.Specification.Axioms where

open import Relation.Binary.PropositionalEquality using (_≡_)

-- Functional Extensionality
postulate
  fun-ext : ∀ {ℓ₁ ℓ₂} {A : Set ℓ₁} {B : A → Set ℓ₂} {f g : (x : A) → B x}
    → (∀ x → f x ≡ g x)
    → f ≡ g

-- No other postulates are allowed!
