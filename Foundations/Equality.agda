module univTypes.Foundations.Equality where

open import Relation.Binary.PropositionalEquality using (_≡_; refl)

cong₃ : ∀ {A B C D : Set} (f : A → B → C → D) {x y u v a b} → x ≡ y → u ≡ v → a ≡ b → f x u a ≡ f y v b
cong₃ f refl refl refl = refl
