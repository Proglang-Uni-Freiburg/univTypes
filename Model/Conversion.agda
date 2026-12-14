open import univTypes.Model.SetTheory.Interface using (SetTheory)

module univTypes.Model.Conversion (S : SetTheory) where

open import Data.Nat using (ℕ; zero; suc; _⊔_)
open import Data.Nat.Properties using (m≤n⇒m⊔n≡n; n≤1+n)
  renaming (⊔-assoc to ⊔ℕ-assoc; ⊔-comm to ⊔ℕ-comm; ⊔-idem to ⊔ℕ-idem; ⊔-identityʳ to ⊔ℕ-identityʳ)
open import Data.Fin using (Fin; zero; suc)
open import Data.Product using (Σ; _×_; ∃-syntax; proj₁; proj₂) renaming (_,_ to ⟨_,_⟩)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)

open import univTypes.Specification
open import univTypes.Foundations.Postulates using (fun-ext)
open import Agda.Builtin.Equality.Erase using (primEraseEquality)
open import univTypes.Metatheory.Levels.Equality using (~→≋; _≋_)
open _≋_
open import univTypes.Model.SetTheory.Interface using (Stratum; fin; ω+)
open SetTheory S
open import univTypes.Model.Interpretation S

-- Reduction preserves the meaning of well-denoted terms, and level
-- equality preserves meanings outright. So two well-denoted convertible
-- terms (with a common reduct) have the same meaning.

-- Reduction ---------------------------------------------------------------------------

↪-sem : ∀ {s n} {e e' : Tm s n} → e ↪ e' → ∀ {ρ : Env n} → WD e ρ → WD e' ρ × ⟦ e ⟧ ρ ≡ ⟦ e' ⟧ ρ
↪-sem (β-λ {A = A} {e₁ = b} {e₂ = a}) {ρ} ⟨ ⟨ wA , wb ⟩ , ⟨ wa , d ⟩ ⟩ =
  ⟨ WD-[] b wa (wb a∈) , trans (app-lam a∈) (sym ([]-⟦⟧ b a ρ)) ⟩
  where a∈ = subst (⟦ a ⟧ ρ ∈_) dom-lam d
↪-sem (ξ-λ r) ⟨ wA , wb ⟩ =
  ⟨ ⟨ wA , (λ x∈ → proj₁ (↪-sem r (wb x∈))) ⟩ , lam-ext (λ x∈ → proj₂ (↪-sem r (wb x∈))) ⟩
↪-sem (ξ-λ₁ {e = b} r) {ρ} ⟨ wA , wb ⟩ with ↪-sem r wA
... | ⟨ wA' , eq ⟩ =
  ⟨ ⟨ wA' , (λ x∈ → wb (subst (_ ∈_) (sym eq) x∈)) ⟩ , cong (λ X → lam X (λ x → ⟦ b ⟧ (ρ ▹ x))) eq ⟩
↪-sem (ξ-·₁ {e₂ = a} r) {ρ} ⟨ wf , ⟨ wa , d ⟩ ⟩ with ↪-sem r wf
... | ⟨ wf' , eq ⟩ =
  ⟨ ⟨ wf' , ⟨ wa , subst (λ v → ⟦ a ⟧ ρ ∈ dom v) eq d ⟩ ⟩ , cong (λ v → app v (⟦ a ⟧ ρ)) eq ⟩
↪-sem (ξ-·₂ {e₁ = f} r) {ρ} ⟨ wf , ⟨ wa , d ⟩ ⟩ with ↪-sem r wa
... | ⟨ wa' , eq ⟩ =
  ⟨ ⟨ wf , ⟨ wa' , subst (λ v → v ∈ dom (⟦ f ⟧ ρ)) eq d ⟩ ⟩ , cong (app (⟦ f ⟧ ρ)) eq ⟩
↪-sem (ξ-∀₁ {t₂ = B} r) {ρ} ⟨ wA , wB ⟩ with ↪-sem r wA
... | ⟨ wA' , eq ⟩ =
  ⟨ ⟨ wA' , (λ x∈ → wB (subst (_ ∈_) (sym eq) x∈)) ⟩ , cong (λ X → Pi X (λ x → ⟦ B ⟧ (ρ ▹ x))) eq ⟩
↪-sem (ξ-∀₂ r) ⟨ wA , wB ⟩ =
  ⟨ ⟨ wA , (λ x∈ → proj₁ (↪-sem r (wB x∈))) ⟩ , Pi-ext (λ x∈ → proj₂ (↪-sem r (wB x∈))) ⟩
↪-sem β-proj₁ ⟨ wa , wb ⟩ = ⟨ wa , fst-pair ⟩
↪-sem β-proj₂ ⟨ wa , wb ⟩ = ⟨ wb , snd-pair ⟩
↪-sem β-subst ⟨ _ , we ⟩ = ⟨ we , refl ⟩
↪-sem (ξ-∃₁ {t₂ = B} r) {ρ} ⟨ wA , wB ⟩ with ↪-sem r wA
... | ⟨ wA' , eq ⟩ =
  ⟨ ⟨ wA' , (λ x∈ → wB (subst (_ ∈_) (sym eq) x∈)) ⟩ , cong (λ X → Sig X (λ x → ⟦ B ⟧ (ρ ▹ x))) eq ⟩
↪-sem (ξ-∃₂ r) ⟨ wA , wB ⟩ =
  ⟨ ⟨ wA , (λ x∈ → proj₁ (↪-sem r (wB x∈))) ⟩ , Sig-ext (λ x∈ → proj₂ (↪-sem r (wB x∈))) ⟩
↪-sem (ξ-proj₁ r) w with ↪-sem r w
... | ⟨ w' , eq ⟩ = ⟨ w' , cong fst eq ⟩
↪-sem (ξ-proj₂ r) w with ↪-sem r w
... | ⟨ w' , eq ⟩ = ⟨ w' , cong snd eq ⟩
↪-sem (ξ-,₁ {e₂ = b} r) {ρ} ⟨ wa , wb ⟩ with ↪-sem r wa
... | ⟨ wa' , eq ⟩ = ⟨ ⟨ wa' , wb ⟩ , cong (λ v → pair v (⟦ b ⟧ ρ)) eq ⟩
↪-sem (ξ-,₂ {e₁ = a} r) {ρ} ⟨ wa , wb ⟩ with ↪-sem r wb
... | ⟨ wb' , eq ⟩ = ⟨ ⟨ wa , wb' ⟩ , cong (pair (⟦ a ⟧ ρ)) eq ⟩
↪-sem (ξ-≡₁ {t₂ = b} r) {ρ} ⟨ wa , wb ⟩ with ↪-sem r wa
... | ⟨ wa' , eq ⟩ = ⟨ ⟨ wa' , wb ⟩ , cong (λ v → Id v (⟦ b ⟧ ρ)) eq ⟩
↪-sem (ξ-≡₂ {t₁ = a} r) {ρ} ⟨ wa , wb ⟩ with ↪-sem r wb
... | ⟨ wb' , eq ⟩ = ⟨ ⟨ wa , wb' ⟩ , cong (Id (⟦ a ⟧ ρ)) eq ⟩
↪-sem (ξ-subst₁ r) w = ⟨ w , refl ⟩
↪-sem (ξ-subst₂ r) ⟨ w₁ , w₂ ⟩ = ⟨ ⟨ proj₁ (↪-sem r w₁) , w₂ ⟩ , refl ⟩
↪-sem (ξ-subst₃ r) ⟨ w₁ , w₂ ⟩ with ↪-sem r w₂
... | ⟨ w₂' , eq ⟩ = ⟨ ⟨ w₁ , w₂' ⟩ , eq ⟩
↪-sem (β-latom {l = l}) {ρ} w = ⟨ w , toℕ-fromℕ (⟦ l ⟧ ρ) ⟩
↪-sem (ξ-lvl r) w with ↪-sem r w
... | ⟨ w' , eq ⟩ = ⟨ w' , cong fromℕ eq ⟩
↪-sem (ξ-latom r) w with ↪-sem r w
... | ⟨ w' , eq ⟩ = ⟨ w' , cong toℕ eq ⟩
↪-sem (ξ-⊔₁ {t₂ = l₂} r) {ρ} ⟨ w₁ , w₂ ⟩ with ↪-sem r w₁
... | ⟨ w₁' , eq ⟩ = ⟨ ⟨ w₁' , w₂ ⟩ , cong (_⊔ ⟦ l₂ ⟧ ρ) eq ⟩
↪-sem (ξ-⊔₂ {t₁ = l₁} r) {ρ} ⟨ w₁ , w₂ ⟩ with ↪-sem r w₂
... | ⟨ w₂' , eq ⟩ = ⟨ ⟨ w₁ , w₂' ⟩ , cong (⟦ l₁ ⟧ ρ ⊔_) eq ⟩
↪-sem (ξ-lsuc r) w with ↪-sem r w
... | ⟨ w' , eq ⟩ = ⟨ w' , cong suc eq ⟩
↪-sem (ξ-Setn r) w with ↪-sem r w
... | ⟨ w' , eq ⟩ = ⟨ w' , cong (λ k → U (fin k)) eq ⟩
↪-sem (ξ-suc r) ⟨ w , k∈ ⟩ with ↪-sem r w
... | ⟨ w' , eq ⟩ = ⟨ ⟨ w' , subst (_∈ ω) eq k∈ ⟩ , cong (λ v → fromℕ (suc (toℕ v))) eq ⟩
↪-sem (β-natrec-zero {z = z} {s = s}) {ρ} ⟨ wz , _ ⟩ =
  ⟨ wz , cong (natrecᵛ (⟦ z ⟧ ρ) (⟦ s ⟧ ρ)) (toℕ-fromℕ 0) ⟩
↪-sem (β-natrec-suc {P = P} {z = z} {s = s} {k = k}) {ρ} ⟨ wz , ⟨ ws , ⟨ ⟨ wk , k∈ ⟩ , ok ⟩ ⟩ ⟩ =
  ⟨ ⟨ ⟨ ws , ⟨ wk , subst (_∈ dom (⟦ s ⟧ ρ)) kk (proj₁ (ok K)) ⟩ ⟩
    , ⟨ ⟨ wz , ⟨ ws , ⟨ wk , ok ⟩ ⟩ ⟩
      , subst (λ v → natrecᵛ (⟦ z ⟧ ρ) (⟦ s ⟧ ρ) K ∈ dom (app (⟦ s ⟧ ρ) v)) kk (proj₂ (ok K)) ⟩ ⟩
  , trans (cong (natrecᵛ (⟦ z ⟧ ρ) (⟦ s ⟧ ρ)) (toℕ-fromℕ (suc K)))
          (cong (λ v → app (app (⟦ s ⟧ ρ) v) (natrecᵛ (⟦ z ⟧ ρ) (⟦ s ⟧ ρ) K)) kk) ⟩
  where
  K  = toℕ (⟦ k ⟧ ρ)
  kk : fromℕ K ≡ ⟦ k ⟧ ρ
  kk = ω-elim k∈
↪-sem (ξ-natrec₁ r) w = ⟨ w , refl ⟩
↪-sem (ξ-absurd₁ r) ⟨ wP , we ⟩ = ⟨ ⟨ proj₁ (↪-sem r wP) , we ⟩ , refl ⟩
↪-sem (ξ-absurd₂ r) ⟨ wP , we ⟩ = ⟨ ⟨ wP , proj₁ (↪-sem r we) ⟩ , refl ⟩
↪-sem (ξ-natrec₂ {s = s} {t = t} r) {ρ} ⟨ wz , ⟨ ws , ⟨ wt , ok ⟩ ⟩ ⟩ with ↪-sem r wz
... | ⟨ wz' , eq ⟩ =
  ⟨ ⟨ wz' , ⟨ ws , ⟨ wt , subst (λ v → StepOK v (⟦ s ⟧ ρ)) eq ok ⟩ ⟩ ⟩
  , cong (λ v → natrecᵛ v (⟦ s ⟧ ρ) (toℕ (⟦ t ⟧ ρ))) eq ⟩
↪-sem (ξ-natrec₃ {z = z} {t = t} r) {ρ} ⟨ wz , ⟨ ws , ⟨ wt , ok ⟩ ⟩ ⟩ with ↪-sem r ws
... | ⟨ ws' , eq ⟩ =
  ⟨ ⟨ wz , ⟨ ws' , ⟨ wt , subst (StepOK (⟦ z ⟧ ρ)) eq ok ⟩ ⟩ ⟩
  , cong (λ v → natrecᵛ (⟦ z ⟧ ρ) v (toℕ (⟦ t ⟧ ρ))) eq ⟩
↪-sem (ξ-natrec₄ {z = z} {s = s} r) {ρ} ⟨ wz , ⟨ ws , ⟨ wt , ok ⟩ ⟩ ⟩ with ↪-sem r wt
... | ⟨ wt' , eq ⟩ =
  ⟨ ⟨ wz , ⟨ ws , ⟨ wt' , ok ⟩ ⟩ ⟩ , cong (λ v → natrecᵛ (⟦ z ⟧ ρ) (⟦ s ⟧ ρ) (toℕ v)) eq ⟩

-- Level equality ------------------------------------------------------------------------

⊔-lsucℕ : ∀ k → k ⊔ suc k ≡ suc k
⊔-lsucℕ k = m≤n⇒m⊔n≡n (n≤1+n k)

lsuc-⊔ℕ : ∀ a b → suc (a ⊔ b) ≡ suc a ⊔ suc b
lsuc-⊔ℕ a b = refl

-- Meanings are equal for every environment; under binders by fun-ext.
~-⟦⟧-proof : ∀ {s n} {e e' : Tm s n} → e ~ e' → ∀ (ρ : Env n) → ⟦ e ⟧ ρ ≡ ⟦ e' ⟧ ρ
~-⟦⟧-proof ~-refl ρ = refl
~-⟦⟧-proof (~-sym p) ρ = sym (~-⟦⟧-proof p ρ)
~-⟦⟧-proof (~-trans p q) ρ = trans (~-⟦⟧-proof p ρ) (~-⟦⟧-proof q ρ)
~-⟦⟧-proof (⊔-assoc {l₁ = a} {b} {c}) ρ = ⊔ℕ-assoc (⟦ a ⟧ ρ) (⟦ b ⟧ ρ) (⟦ c ⟧ ρ)
~-⟦⟧-proof (⊔-comm {l₁ = a} {b}) ρ = ⊔ℕ-comm (⟦ a ⟧ ρ) (⟦ b ⟧ ρ)
~-⟦⟧-proof (⊔-idem {l = a}) ρ = ⊔ℕ-idem (⟦ a ⟧ ρ)
~-⟦⟧-proof (⊔-lzero {l = a}) ρ = ⊔ℕ-identityʳ (⟦ a ⟧ ρ)
~-⟦⟧-proof (lsuc-⊔ {l₁ = a} {b}) ρ = lsuc-⊔ℕ (⟦ a ⟧ ρ) (⟦ b ⟧ ρ)
~-⟦⟧-proof (⊔-lsuc {l = a}) ρ = ⊔-lsucℕ (⟦ a ⟧ ρ)
~-⟦⟧-proof (~-λ q p) ρ = cong₂ lam (~-⟦⟧-proof q ρ) (fun-ext λ x → ~-⟦⟧-proof p (ρ ▹ x))
~-⟦⟧-proof (~-· p q) ρ = cong₂ app (~-⟦⟧-proof p ρ) (~-⟦⟧-proof q ρ)
~-⟦⟧-proof (~-∀ p q) ρ = cong₂ Pi (~-⟦⟧-proof p ρ) (fun-ext λ x → ~-⟦⟧-proof q (ρ ▹ x))
~-⟦⟧-proof (~-Setn p) ρ = cong (λ k → U (fin k)) (~-⟦⟧-proof p ρ)
~-⟦⟧-proof (~-lvl p) ρ = cong fromℕ (~-⟦⟧-proof p ρ)
~-⟦⟧-proof (~-latom p) ρ = cong toℕ (~-⟦⟧-proof p ρ)
~-⟦⟧-proof (~-lsuc p) ρ = cong suc (~-⟦⟧-proof p ρ)
~-⟦⟧-proof (~-⊔ p q) ρ = cong₂ _⊔_ (~-⟦⟧-proof p ρ) (~-⟦⟧-proof q ρ)
~-⟦⟧-proof (~-∃ p q) ρ = cong₂ Sig (~-⟦⟧-proof p ρ) (fun-ext λ x → ~-⟦⟧-proof q (ρ ▹ x))
~-⟦⟧-proof (~-, p q) ρ = cong₂ pair (~-⟦⟧-proof p ρ) (~-⟦⟧-proof q ρ)
~-⟦⟧-proof (~-proj₁ p) ρ = cong fst (~-⟦⟧-proof p ρ)
~-⟦⟧-proof (~-proj₂ p) ρ = cong snd (~-⟦⟧-proof p ρ)
~-⟦⟧-proof (~-≡ p q) ρ = cong₂ Id (~-⟦⟧-proof p ρ) (~-⟦⟧-proof q ρ)
~-⟦⟧-proof (~-subst p q r) ρ = ~-⟦⟧-proof r ρ
~-⟦⟧-proof (~-suc p) ρ = cong (λ v → fromℕ (suc (toℕ v))) (~-⟦⟧-proof p ρ)
~-⟦⟧-proof (~-absurd p q) ρ = refl
~-⟦⟧-proof (~-natrec a b c d) ρ = natrecᵛ-cong (~-⟦⟧-proof b ρ) (~-⟦⟧-proof c ρ) (cong toℕ (~-⟦⟧-proof d ρ))

~-⟦⟧ : ∀ {s n} {e e' : Tm s n} → e ~ e' → ∀ (ρ : Env n) → ⟦ e ⟧ ρ ≡ ⟦ e' ⟧ ρ
~-⟦⟧ p ρ = primEraseEquality (~-⟦⟧-proof p ρ)

-- Well-denotedness is invariant, in both directions at once (~-sym).
infix 4 _⇔_
_⇔_ : Set → Set → Set
A ⇔ B = (A → B) × (B → A)

private
  ⇔-sym : ∀ {A B} → A ⇔ B → B ⇔ A
  ⇔-sym ⟨ f , g ⟩ = ⟨ g , f ⟩

  ⇔-trans : ∀ {A B C} → A ⇔ B → B ⇔ C → A ⇔ C
  ⇔-trans ⟨ f , g ⟩ ⟨ f' , g' ⟩ = ⟨ (λ x → f' (f x)) , (λ x → g (g' x)) ⟩

  ⇔-× : ∀ {A A' B B'} → A ⇔ A' → B ⇔ B' → (A × B) ⇔ (A' × B')
  ⇔-× ⟨ f , g ⟩ ⟨ f' , g' ⟩ = ⟨ (λ { ⟨ a , b ⟩ → ⟨ f a , f' b ⟩ }) , (λ { ⟨ a , b ⟩ → ⟨ g a , g' b ⟩ }) ⟩

  -- A binder: the domains have equal meaning, the bodies equivalent WD.
  ⇔-bind : ∀ {s n} {A A' : Term n} {B B' : Tm s (suc n)} {ρ : Env n}
    → WD A ρ ⇔ WD A' ρ → ⟦ A ⟧ ρ ≡ ⟦ A' ⟧ ρ → (∀ x → WD B (ρ ▹ x) ⇔ WD B' (ρ ▹ x))
    → (WD A ρ × (∀ {x} → x ∈ ⟦ A ⟧ ρ → WD B (ρ ▹ x))) ⇔ (WD A' ρ × (∀ {x} → x ∈ ⟦ A' ⟧ ρ → WD B' (ρ ▹ x)))
  ⇔-bind ⟨ f , g ⟩ eq h =
    ⟨ (λ { ⟨ a , b ⟩ → ⟨ f a , (λ {x} x∈ → proj₁ (h x) (b (subst (x ∈_) (sym eq) x∈))) ⟩ })
    , (λ { ⟨ a , b ⟩ → ⟨ g a , (λ {x} x∈ → proj₂ (h x) (b (subst (x ∈_) eq x∈))) ⟩ }) ⟩

  ⇔-≡ : ∀ {A B : Set} → A ≡ B → A ⇔ B
  ⇔-≡ refl = ⟨ (λ x → x) , (λ x → x) ⟩

~-WD : ∀ {s n} {e e' : Tm s n} → e ~ e' → ∀ (ρ : Env n) → WD e ρ ⇔ WD e' ρ
~-WD ~-refl ρ = ⟨ (λ x → x) , (λ x → x) ⟩
~-WD (~-sym p) ρ = ⇔-sym (~-WD p ρ)
~-WD (~-trans p q) ρ = ⇔-trans (~-WD p ρ) (~-WD q ρ)
~-WD ⊔-assoc ρ =
  ⟨ (λ { ⟨ ⟨ a , b ⟩ , c ⟩ → ⟨ a , ⟨ b , c ⟩ ⟩ }) , (λ { ⟨ a , ⟨ b , c ⟩ ⟩ → ⟨ ⟨ a , b ⟩ , c ⟩ }) ⟩
~-WD ⊔-comm ρ = ⟨ (λ { ⟨ a , b ⟩ → ⟨ b , a ⟩ }) , (λ { ⟨ a , b ⟩ → ⟨ b , a ⟩ }) ⟩
~-WD ⊔-idem ρ = ⟨ proj₁ , (λ a → ⟨ a , a ⟩) ⟩
~-WD ⊔-lzero ρ = ⟨ proj₁ , (λ a → ⟨ a , tt ⟩) ⟩
~-WD lsuc-⊔ ρ = ⟨ (λ { ⟨ a , b ⟩ → ⟨ a , b ⟩ }) , (λ { ⟨ a , b ⟩ → ⟨ a , b ⟩ }) ⟩
~-WD ⊔-lsuc ρ = ⟨ proj₂ , (λ a → ⟨ a , a ⟩) ⟩
~-WD (~-λ {A = A} {A'} {e} {e'} q p) ρ = ⇔-bind {A = A} {A'} {e} {e'} (~-WD q ρ) (~-⟦⟧ q ρ) (λ x → ~-WD p (ρ ▹ x))
~-WD (~-· {e₁ = f} {f'} {a} {a'} p q) ρ =
  ⇔-× (~-WD p ρ) (⇔-× (~-WD q ρ) (⇔-≡ (cong₂ (λ u v → u ∈ dom v) (~-⟦⟧ q ρ) (~-⟦⟧ p ρ))))
~-WD (~-∀ {t₁ = A} {A'} {B} {B'} p q) ρ = ⇔-bind {A = A} {A'} {B} {B'} (~-WD p ρ) (~-⟦⟧ p ρ) (λ x → ~-WD q (ρ ▹ x))
~-WD (~-Setn p) ρ = ~-WD p ρ
~-WD (~-lvl p) ρ = ~-WD p ρ
~-WD (~-latom p) ρ = ~-WD p ρ
~-WD (~-lsuc p) ρ = ~-WD p ρ
~-WD (~-⊔ p q) ρ = ⇔-× (~-WD p ρ) (~-WD q ρ)
~-WD (~-∃ {t₁ = A} {A'} {B} {B'} p q) ρ = ⇔-bind {A = A} {A'} {B} {B'} (~-WD p ρ) (~-⟦⟧ p ρ) (λ x → ~-WD q (ρ ▹ x))
~-WD (~-, p q) ρ = ⇔-× (~-WD p ρ) (~-WD q ρ)
~-WD (~-proj₁ p) ρ = ~-WD p ρ
~-WD (~-proj₂ p) ρ = ~-WD p ρ
~-WD (~-≡ p q) ρ = ⇔-× (~-WD p ρ) (~-WD q ρ)
~-WD (~-subst p q r) ρ = ⇔-× (~-WD q ρ) (~-WD r ρ)
~-WD (~-suc p) ρ = ⇔-× (~-WD p ρ) (⇔-≡ (cong (_∈ ω) (~-⟦⟧ p ρ)))
~-WD (~-absurd p q) ρ = ⇔-× (~-WD p ρ) (~-WD q ρ)
~-WD (~-natrec a b c d) ρ =
  ⇔-× (~-WD b ρ) (⇔-× (~-WD c ρ) (⇔-× (~-WD d ρ) (⇔-≡ (cong₂ StepOK (~-⟦⟧ b ρ) (~-⟦⟧ c ρ)))))

-- Reduction modulo level equality, and conversion ----------------------------------------

↪~*-sem : ∀ {s n} {e e' : Tm s n} → e ↪~* e' → ∀ {ρ : Env n} → WD e ρ → WD e' ρ × ⟦ e ⟧ ρ ≡ ⟦ e' ⟧ ρ
↪~*-sem ↪~*-refl w = ⟨ w , refl ⟩
↪~*-sem (↪~*-step (↪~-↪ r) rs) w with ↪-sem r w
... | ⟨ w' , eq ⟩ with ↪~*-sem rs w'
...   | ⟨ w'' , eq' ⟩ = ⟨ w'' , trans eq eq' ⟩
↪~*-sem (↪~*-step (↪~-~ p) rs) {ρ} w with ↪~*-sem rs (proj₁ (~-WD p ρ) w)
... | ⟨ w'' , eq' ⟩ = ⟨ w'' , trans (~-⟦⟧ p ρ) eq' ⟩

-- Convertible well-denoted terms have the same meaning.
≈-sem : ∀ {s n} {e e' : Tm s n} → e ≈ e' → ∀ {ρ : Env n} → WD e ρ → WD e' ρ → ⟦ e ⟧ ρ ≡ ⟦ e' ⟧ ρ
≈-sem (mk-≈ _ p q) w w' = trans (proj₂ (↪~*-sem p w)) (sym (proj₂ (↪~*-sem q w')))
