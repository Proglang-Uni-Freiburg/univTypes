module univTypes.Metatheory.Typing.SubjectReduction where

open import Data.Product renaming (_,_ to ⟨_,_⟩)
open import Data.Sum
open import Data.Nat using (ℕ; zero; suc; _+_)
open import Function using (_∘_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst; cong; cong₂; module ≡-Reasoning)
open import Relation.Nullary using (¬_)
open import Data.Empty using (⊥; ⊥-elim)

open import Data.Fin using (zero; suc)
open import univTypes.Specification
open import univTypes.Metatheory.Typing.Inversion using (invert-⊢λ; invert-⊢,; invert-⊢refl; invert-⊢lvl; invert-⊢suc)
open import univTypes.Metatheory.Typing.Substitution using (⊢sub; ⊢sub₁; natrec-step)
open import univTypes.Metatheory.Confluence.Conversion using (≈-sym; ≈σ-sub; ≈σ-sub₁; ≈→≈σ; ↪→≈; ≈-Γ-⊢₁; ≈-trans; ≈-sub; ≈-ren; ≈-refl; ≈-∀; ≈-·; ≡→≈)
open import univTypes.Metatheory.Syntax.Substitution using (wk-extₛ-fusion; wk-0↦-fusion)

-- Subject Reduction

type-two : ∀ {n} {Γ : Context n} {e : Term n}  {x t}
  → Γ ⊢ e ⦂ ∀[x⦂ x ] t
  → Term _
type-two {t = t} _ = t

-- The step function's type, for convertible motives.
natrec-step-≈ : ∀ {n} {P P' : Term n} → P ≈ P' → natrec-step P ≈ natrec-step P'
natrec-step-≈ p = ≈-∀ ≈-refl (≈-∀ (≈-· (≈-ren wk p) ≈-refl) (≈-· (≈-ren wk (≈-ren wk p)) ≈-refl))

-- The type of s · k · natrec P z s k is P · suc k.
natrec-suc-type : ∀ {n} (P k r : Term n)
  → (sub (extₛ (0↦ k)) (ren wk (ren wk P) · `suc (` suc zero))) [ r ] ≡ P · `suc k
natrec-suc-type P k r
  rewrite sym (wk-extₛ-fusion (0↦ k) (ren wk P)) | wk-0↦-fusion k P | wk-0↦-fusion r P | wk-0↦-fusion r k
  = refl

natrec-suc : ∀ {n} {Γ : Context n} {P z s k : Term n}
  → Γ ⊢ `natrec P z s k ⦂ P · k
  → Γ ⊢ s ⦂ natrec-step P
  → Γ ⊢ k ⦂ `ℕ
  → Γ ⊢ s · k · `natrec P z s k ⦂ P · `suc k
natrec-suc {P = P} {z} {s} {k} ⊢rec ⊢s ⊢k =
  ⊢-≈ (≡→≈ (natrec-suc-type P k (`natrec P z s k)))
      (⊢-· (⊢-· ⊢s ⊢k) (⊢-≈ (≡→≈ (cong (_· k) (sym (wk-0↦-fusion k P)))) ⊢rec))

-- Both natrec rules at once: `rule` is ⊢-natrec or ⊢-natrecω, T its motive type.
sr-natrec : ∀ {n} {Γ : Context n} {P z s t e' T : Term n}
  → (∀ {P' z' s' t'} → Γ ⊢ P' ⦂ T → Γ ⊢ z' ⦂ P' · `zero → Γ ⊢ s' ⦂ natrec-step P' → Γ ⊢ t' ⦂ `ℕ
       → Γ ⊢ `natrec P' z' s' t' ⦂ P' · t')
  → Γ ⊢ P ⦂ T → Γ ⊢ z ⦂ P · `zero → Γ ⊢ s ⦂ natrec-step P → Γ ⊢ t ⦂ `ℕ
  → `natrec P z s t ↪ e'
  → Γ ⊢ e' ⦂ P · t

subject-reduction : ∀ {n} {Γ : Context n} {e e' t : Term n}
  → Γ ⊢ e ⦂ t
  → e ↪ e'
    ----------
  → Γ ⊢ e' ⦂ t

subject-reductionₗ : ∀ {n} {Γ : Context n} {l l' : Lvl n}
  → Γ ⊢ₗ l
  → l ↪ l'
    ----------
  → Γ ⊢ₗ l'

subject-reduction (⊢-≈ t≈t ⊢e) e↪e' = ⊢-≈ t≈t (subject-reduction ⊢e e↪e')
subject-reduction (⊢-λ ⊢e₁ ⊢e₂) (ξ-λ e₁↪e₁')  = ⊢-λ ⊢e₁ (subject-reduction ⊢e₂ e₁↪e₁')
subject-reduction (⊢-λ ⊢t ⊢e) (ξ-λ₁ t↪t') =
  ⊢-≈ (≈-∀ (≈-sym (↪→≈ t↪t')) ≈-refl) (⊢-λ (subject-reduction ⊢t t↪t') (≈-Γ-⊢₁ (↪→≈ t↪t') ⊢e))
subject-reduction (⊢-· ⊢e₁ ⊢e₂) (ξ-·₁ e₁↪e₁') = ⊢-· (subject-reduction ⊢e₁ e₁↪e₁') ⊢e₂
subject-reduction (⊢-· ⊢e₁ ⊢e₂) (ξ-·₂ e₂↪e₂') =
    ⊢-≈ (≈-sym (≈σ-sub {e = type-two ⊢e₁} (≈→≈σ (↪→≈ e₂↪e₂')))) (⊢-· ⊢e₁ (subject-reduction ⊢e₂ e₂↪e₂'))
subject-reduction (⊢-· ⊢e₁ ⊢e₂) β-λ with invert-⊢λ ⊢e₁
... | ⟨ t₁' , ⟨ t₂' , ⟨ lvl , ⟨ t₁≈t₁' , ⟨ t₂≈t₂' , ⟨ ⊢t₁' , Γ,t₁'⊢e₁⦂t₂' ⟩ ⟩ ⟩ ⟩ ⟩ ⟩
      = ⊢sub (⊢sub₁ (⊢-≈ t₁≈t₁' ⊢e₂)) ⊢e₁⦂t₂
  where
    ⊢e₁⦂t₂ = ⊢-≈ (≈-sym t₂≈t₂') Γ,t₁'⊢e₁⦂t₂'
subject-reduction (⊢-∀ ⊢t ⊢e ⊢l) (ξ-∀₁ t↪t') = ⊢-∀ (subject-reduction ⊢t t↪t') (≈-Γ-⊢₁ (↪→≈ t↪t') ⊢e) ⊢l
subject-reduction (⊢-∀ ⊢t ⊢e ⊢l) (ξ-∀₂ e↪e') = ⊢-∀ ⊢t (subject-reduction ⊢e e↪e') ⊢l
subject-reduction (⊢-∀ω ⊢t ⊢e) (ξ-∀₁ t↪t') = ⊢-∀ω (subject-reduction ⊢t t↪t') (≈-Γ-⊢₁ (↪→≈ t↪t') ⊢e)
subject-reduction (⊢-∀ω ⊢t ⊢e) (ξ-∀₂ e↪e') = ⊢-∀ω ⊢t (subject-reduction ⊢e e↪e')
subject-reduction (⊢-∀-dep ⊢t ⊢e) (ξ-∀₁ t↪t') = ⊢-∀-dep (subject-reduction ⊢t t↪t') (≈-Γ-⊢₁ (↪→≈ t↪t') ⊢e)
subject-reduction (⊢-∀-dep ⊢t ⊢e) (ξ-∀₂ e↪e') = ⊢-∀-dep ⊢t (subject-reduction ⊢e e↪e')
subject-reduction (⊢-∃ ⊢t ⊢e ⊢l) (ξ-∃₁ t↪t') = ⊢-∃ (subject-reduction ⊢t t↪t') (≈-Γ-⊢₁ (↪→≈ t↪t') ⊢e) ⊢l
subject-reduction (⊢-∃ ⊢t ⊢e ⊢l) (ξ-∃₂ e↪e') = ⊢-∃ ⊢t (subject-reduction ⊢e e↪e') ⊢l
subject-reduction (⊢-∃ω ⊢t ⊢e) (ξ-∃₁ t↪t') = ⊢-∃ω (subject-reduction ⊢t t↪t') (≈-Γ-⊢₁ (↪→≈ t↪t') ⊢e)
subject-reduction (⊢-∃ω ⊢t ⊢e) (ξ-∃₂ e↪e') = ⊢-∃ω ⊢t (subject-reduction ⊢e e↪e')
subject-reduction (⊢-∃-dep ⊢t ⊢e) (ξ-∃₁ t↪t') = ⊢-∃-dep (subject-reduction ⊢t t↪t') (≈-Γ-⊢₁ (↪→≈ t↪t') ⊢e)
subject-reduction (⊢-∃-dep ⊢t ⊢e) (ξ-∃₂ e↪e') = ⊢-∃-dep ⊢t (subject-reduction ⊢e e↪e')
subject-reduction (⊢-, {t₂ = t₂} ⊢l ⊢r ⊢t) (ξ-,₁ l↪l')
  = ⊢-, (subject-reduction ⊢l l↪l')
    (⊢-≈ (≈σ-sub₁ {e = t₂} (↪→≈ l↪l')) ⊢r) ⊢t
-- t₂ [ e₁ ] ≈ t₂ [ e₁' ]
subject-reduction (⊢-, ⊢l ⊢r ⊢t) (ξ-,₂ r↪r') = ⊢-, ⊢l (subject-reduction ⊢r r↪r') ⊢t
subject-reduction (⊢-proj₁ ⊢e) β-proj₁ with invert-⊢, ⊢e
... | ⟨ t₁ , ⟨ t₂ , ⟨ t≈t₁ , ⟨ t₃≈t₂ , ⟨ ⊢e' , ⊢e₂ ⟩ ⟩ ⟩ ⟩ ⟩
  = ⊢e'
subject-reduction (⊢-proj₁ ⊢e) (ξ-proj₁ e↪e') = ⊢-proj₁ (subject-reduction ⊢e e↪e')
subject-reduction (⊢-proj₂ {t₂ = t'} ⊢e) β-proj₂ with invert-⊢, ⊢e
... | ⟨ t₁ , ⟨ t₂ , ⟨ t≈t₁ , ⟨ t₃≈t₂ , ⟨ ⊢e' , ⊢e₂ ⟩ ⟩ ⟩ ⟩ ⟩
  = ⊢-≈ (≈σ-sub₁ {e = t'} (≈-sym (↪→≈ β-proj₁))) ⊢e₂
subject-reduction (⊢-proj₂ {e = e} {t₂ = t₂} ⊢e) (ξ-proj₂ e↪e')
  = ⊢-≈ (≈-sym (≈σ-sub {e = t₂} (≈→≈σ (↪→≈ (ξ-proj₁ e↪e'))))) (⊢-proj₂ (subject-reduction ⊢e e↪e'))
subject-reduction (⊢-≡ ⊢t ⊢e ⊢e₁) (ξ-≡₁ e↪e') = ⊢-≡ ⊢t (subject-reduction ⊢e e↪e') ⊢e₁
subject-reduction (⊢-≡ ⊢t ⊢e ⊢e₁) (ξ-≡₂ e↪e') = ⊢-≡ ⊢t ⊢e (subject-reduction ⊢e₁ e↪e')
subject-reduction (⊢-subst {t = t} ⊢t ⊢u₁ ⊢u₂ ⊢≈ ⊢t[u₁]) β-subst with invert-⊢refl ⊢≈
... | u₁≈u₂
    = ⊢-≈ (≈σ-sub₁ {e = t} u₁≈u₂) ⊢t[u₁]
subject-reduction (⊢-subst {u₁ = u₁} {u₂ = u₂} ⊢t ⊢u₁ ⊢u₂ ⊢≈ ⊢t[u₁]) (ξ-subst₁ t↪t')
  = ⊢-≈ (≈-sym (≈-sub (0↦ u₂) (↪→≈ t↪t'))) (⊢-subst (subject-reduction ⊢t t↪t') ⊢u₁ ⊢u₂ ⊢≈ (⊢-≈ (≈-sub (0↦ u₁) (↪→≈ t↪t')) ⊢t[u₁]))
subject-reduction (⊢-subst ⊢e ⊢e₁ ⊢e₂ ⊢e₃ ⊢e₄) (ξ-subst₂ e↪e') = ⊢-subst ⊢e ⊢e₁ ⊢e₂ (subject-reduction ⊢e₃ e↪e') ⊢e₄
subject-reduction (⊢-subst ⊢e ⊢e₁ ⊢e₂ ⊢e₃ ⊢e₄) (ξ-subst₃ e↪e') = ⊢-subst ⊢e ⊢e₁ ⊢e₂ ⊢e₃ (subject-reduction ⊢e₄ e↪e')
-- New
subject-reduction (⊢-Setn ⊢l) (ξ-Setn l↪l')
  = ⊢-≈ (≈-sym (↪→≈ (ξ-Setn (ξ-lsuc l↪l')))) (⊢-Setn (subject-reductionₗ ⊢l l↪l'))
subject-reduction (⊢-lvl ⊢l) (ξ-lvl l↪l') = ⊢-lvl (subject-reductionₗ ⊢l l↪l')
subject-reduction (⊢-Set<Setω ⊢A) A↪A' = ⊢-Set<Setω (subject-reduction ⊢A A↪A')
subject-reduction (⊢-suc ⊢k) (ξ-suc r) = ⊢-suc (subject-reduction ⊢k r)
subject-reduction (⊢-natrec ⊢P ⊢z ⊢s ⊢t) r = sr-natrec ⊢-natrec ⊢P ⊢z ⊢s ⊢t r
subject-reduction (⊢-natrecω ⊢P ⊢z ⊢s ⊢t) r = sr-natrec ⊢-natrecω ⊢P ⊢z ⊢s ⊢t r
subject-reduction (⊢-absurd ⊢P ⊢e) (ξ-absurd₁ r) =
  ⊢-≈ (≈-sym (↪→≈ r)) (⊢-absurd (subject-reduction ⊢P r) ⊢e)
subject-reduction (⊢-absurd ⊢P ⊢e) (ξ-absurd₂ r) = ⊢-absurd ⊢P (subject-reduction ⊢e r)

sr-natrec rule ⊢P ⊢z ⊢s ⊢t β-natrec-zero = ⊢z
sr-natrec rule ⊢P ⊢z ⊢s ⊢t β-natrec-suc =
  natrec-suc (rule ⊢P ⊢z ⊢s (invert-⊢suc ⊢t)) ⊢s (invert-⊢suc ⊢t)
sr-natrec rule ⊢P ⊢z ⊢s ⊢t (ξ-natrec₁ r) =
  ⊢-≈ (≈-· (≈-sym (↪→≈ r)) ≈-refl)
      (rule (subject-reduction ⊢P r) (⊢-≈ (≈-· (↪→≈ r) ≈-refl) ⊢z) (⊢-≈ (natrec-step-≈ (↪→≈ r)) ⊢s) ⊢t)
sr-natrec rule ⊢P ⊢z ⊢s ⊢t (ξ-natrec₂ r) = rule ⊢P (subject-reduction ⊢z r) ⊢s ⊢t
sr-natrec rule ⊢P ⊢z ⊢s ⊢t (ξ-natrec₃ r) = rule ⊢P ⊢z (subject-reduction ⊢s r) ⊢t
sr-natrec rule ⊢P ⊢z ⊢s ⊢t (ξ-natrec₄ r) =
  ⊢-≈ (≈-· ≈-refl (≈-sym (↪→≈ r))) (rule ⊢P ⊢z ⊢s (subject-reduction ⊢t r))

subject-reductionₗ (⊢-latom ⊢e) (ξ-latom e↪e') = ⊢-latom (subject-reduction ⊢e e↪e')
subject-reductionₗ (⊢-latom ⊢e) β-latom = invert-⊢lvl ⊢e
subject-reductionₗ (⊢-lsuc ⊢l) (ξ-lsuc l↪l') = ⊢-lsuc (subject-reductionₗ ⊢l l↪l')
subject-reductionₗ (⊢-⊔ ⊢l₁ ⊢l₂) (ξ-⊔₁ l↪l') = ⊢-⊔ (subject-reductionₗ ⊢l₁ l↪l') ⊢l₂
subject-reductionₗ (⊢-⊔ ⊢l₁ ⊢l₂) (ξ-⊔₂ l↪l') = ⊢-⊔ ⊢l₁ (subject-reductionₗ ⊢l₂ l↪l')
