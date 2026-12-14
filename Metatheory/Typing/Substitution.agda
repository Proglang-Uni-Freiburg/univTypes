module univTypes.Metatheory.Typing.Substitution where

open import Data.Product renaming (_,_ to ⟨_,_⟩)
open import Data.Sum
open import Data.Nat using (ℕ; zero; suc; _+_)
open import Function using (_∘_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst; cong; cong₂; module ≡-Reasoning)
open import Relation.Nullary using (¬_)
open import Data.Empty using (⊥; ⊥-elim)

open import univTypes.Specification
open import univTypes.Metatheory.Confluence.Conversion using (≈-ren; ≈-sub; ≡→≈)
open import univTypes.Metatheory.Syntax.Substitution using (wk-extᵣ-fusion; swap-0↦-extᵣ-fusion; wk-extₛ-fusion; swap-0↦-extₛ-fusion; wk-0↦-fusion)

open import Data.Fin using (Fin; zero; suc)

-- Renaming Typings

infix 4 _⦂_⇒ᵣ_

_⦂_⇒ᵣ_ : ∀ {m n} → Ren m n → Context m → Context n → Set
ρ ⦂ Γ₁ ⇒ᵣ Γ₂ = ∀ x → lookup Γ₂ (ρ x) ≡ ren ρ (lookup Γ₁ x)

⊢extᵣ : ∀ {m n t ρ} {Γ₁ : Context m} {Γ₂ : Context n}
  → ρ      ⦂ Γ₁     ⇒ᵣ Γ₂ 
  → extᵣ ρ ⦂ Γ₁ , t ⇒ᵣ Γ₂ , (ren ρ t)
⊢extᵣ {ρ = ρ} ⊢ρ zero = wk-extᵣ-fusion _ _ 
⊢extᵣ ⊢ρ (suc x) rewrite ⊢ρ x = wk-extᵣ-fusion _ _
type : ∀ {n} {Γ : Context n} {e t : Term n} → Γ ⊢ e ⦂ t → Term n
type {t = t} _ = t

term : ∀ {n} {Γ : Context n} {e t : Term n} → Γ ⊢ e ⦂ t → Term n
term {e = e} _ = e

∀-type : ∀ {n} {Γ : Context n} {e : Term n}  {x t}
  → Γ ⊢ e ⦂ ∀[x⦂ x ] t
  → Term _
∀-type {t = t} _ = t

∃-type : ∀ {n} {Γ : Context n} {e : Term n}  {x t}
  → Γ ⊢ e ⦂ ∃[x⦂ x ] t
  → Term _
∃-type {t = t} _ = t

sub-type : ∀ {n} {Γ : Context n} {e : Term n}  {a b}
  → Γ ⊢ e ⦂ a [ b ] 
  → Term _
sub-type {a = a} _ = a



⊢ren : ∀ {m n} {Γ₁ : Context m} {Γ₂ : Context n} {e t ρ}
  → ρ ⦂ Γ₁ ⇒ᵣ Γ₂
  → Γ₁ ⊢ e ⦂ t
  ------------------------
  → Γ₂ ⊢ ren ρ e ⦂ ren ρ t

⊢renₗ : ∀ {m n} {Γ₁ : Context m} {Γ₂ : Context n} {l ρ}
  → ρ ⦂ Γ₁ ⇒ᵣ Γ₂
  → Γ₁ ⊢ₗ l
  → Γ₂ ⊢ₗ ren ρ l

-- A codomain level weakened under a binder, renamed under the binder.
wk-Setn-ren : ∀ {m n} (ρ : Ren m n) (l : Lvl m)
  → `Setn ren (extᵣ ρ) (ren wk l) ≈ `Setn ren wk (ren ρ l)
wk-Setn-ren ρ l = ≡→≈ (cong `Setn_ (sym (wk-extᵣ-fusion ρ l)))

-- The type of the step function of natrec (see ⊢-natrec).
natrec-step : ∀ {n} → Term n → Term n
natrec-step P = ∀[x⦂ `ℕ ] ∀[x⦂ ren wk P · ` zero ] (ren wk (ren wk P) · `suc (` suc zero))

natrec-step-ren : ∀ {m n} (ρ : Ren m n) (P : Term m) → ren ρ (natrec-step P) ≡ natrec-step (ren ρ P)
natrec-step-ren ρ P rewrite sym (wk-extᵣ-fusion (extᵣ ρ) (ren wk P)) | sym (wk-extᵣ-fusion ρ P) = refl

motive-ren : ∀ {m n} (ρ : Ren m n) (l : Lvl m)
  → ren ρ (∀[x⦂ `ℕ ] `Setn (ren wk l)) ≈ ∀[x⦂ `ℕ ] `Setn (ren wk (ren ρ l))
motive-ren ρ l = ≡→≈ (cong (λ x → ∀[x⦂ `ℕ ] `Setn x) (sym (wk-extᵣ-fusion ρ l)))

⊢ren ⊢ρ (⊢-refl ⊢-e) = ⊢-refl (⊢ren ⊢ρ ⊢-e)
⊢ren ⊢ρ (⊢-` x refl) = ⊢-` _ (⊢ρ x)
⊢ren ⊢ρ (⊢-≡ ⊢t ⊢l ⊢r) = ⊢-≡ (⊢ren ⊢ρ ⊢t) (⊢ren ⊢ρ ⊢l) (⊢ren ⊢ρ ⊢r)
⊢ren {m} {n} {Γ₁} {Γ₂} {e} { ∃[x⦂ _ ] a } {ρ} ⊢ρ (⊢-, ⊢l ⊢r ⊢t)
  = ⊢-, (⊢ren ⊢ρ ⊢l) (⊢-≈ (≡→≈ (sym (swap-0↦-extᵣ-fusion ρ (term ⊢l) a) )) (⊢ren {Γ₂ = Γ₂} ⊢ρ ⊢r))
        (⊢ren (⊢extᵣ ⊢ρ) ⊢t)
⊢ren ⊢ρ (⊢-≈ t₁≈t ⊢e) = ⊢-≈ (≈-ren _ t₁≈t) (⊢ren ⊢ρ ⊢e)
⊢ren {ρ = ρ} ⊢ρ (⊢-∀ {l₂ = l₂} ⊢e₁ ⊢e₂ ⊢l) = ⊢-∀ (⊢ren ⊢ρ ⊢e₁) (⊢-≈ (wk-Setn-ren ρ l₂) (⊢ren (⊢extᵣ ⊢ρ) ⊢e₂)) (⊢renₗ ⊢ρ ⊢l)
⊢ren ⊢ρ (⊢-∀ω ⊢e₁ ⊢e₂) = ⊢-∀ω (⊢ren ⊢ρ ⊢e₁) (⊢ren (⊢extᵣ ⊢ρ) ⊢e₂)
⊢ren ⊢ρ (⊢-∀-dep ⊢e₁ ⊢e₂) = ⊢-∀-dep (⊢ren ⊢ρ ⊢e₁) (⊢ren (⊢extᵣ ⊢ρ) ⊢e₂)
⊢ren {ρ = ρ} ⊢ρ (⊢-∃ {l₂ = l₂} ⊢e₁ ⊢e₂ ⊢l) = ⊢-∃ (⊢ren ⊢ρ ⊢e₁) (⊢-≈ (wk-Setn-ren ρ l₂) (⊢ren (⊢extᵣ ⊢ρ) ⊢e₂)) (⊢renₗ ⊢ρ ⊢l)
⊢ren ⊢ρ (⊢-∃ω ⊢e₁ ⊢e₂) = ⊢-∃ω (⊢ren ⊢ρ ⊢e₁) (⊢ren (⊢extᵣ ⊢ρ) ⊢e₂)
⊢ren ⊢ρ (⊢-∃-dep ⊢e₁ ⊢e₂) = ⊢-∃-dep (⊢ren ⊢ρ ⊢e₁) (⊢ren (⊢extᵣ ⊢ρ) ⊢e₂)
⊢ren ⊢ρ (⊢-λ ⊢t t⊢e) = ⊢-λ (⊢ren ⊢ρ ⊢t) (⊢ren (⊢extᵣ ⊢ρ) t⊢e)
⊢ren {ρ = ρ} ⊢ρ (⊢-· ⊢l ⊢r) = ⊢-≈ (≡→≈ ((swap-0↦-extᵣ-fusion ρ (term ⊢r) (∀-type ⊢l)))) (⊢-· (⊢ren ⊢ρ ⊢l)  (⊢ren ⊢ρ ⊢r))
⊢ren ⊢ρ (⊢-proj₁ ⊢e) = ⊢-proj₁ (⊢ren ⊢ρ ⊢e)
⊢ren {m} {n} {Γ₁} {Γ₂} {e} {t} {ρ} ⊢ρ (⊢-proj₂ ⊢e)
  = ⊢-≈ (≡→≈ (swap-0↦-extᵣ-fusion ρ (`proj₁ (term ⊢e)) (∃-type ⊢e))) (⊢-proj₂ (⊢ren ⊢ρ ⊢e))
⊢ren {m} {n} {Γ₁} {Γ₂} {e} {t} {ρ} ⊢ρ x@(⊢-subst {l = l} {t = t*} t'⊢t ⊢u₁ ⊢u₂ ⊢≡ ⊢t[u₁])
  = ⊢-≈ (≡→≈ (swap-0↦-extᵣ-fusion ρ (term ⊢u₂) t* ))
        (⊢-subst (⊢-≈ (wk-Setn-ren ρ l) (⊢ren (⊢extᵣ ⊢ρ) t'⊢t)) (⊢ren ⊢ρ ⊢u₁) (⊢ren ⊢ρ ⊢u₂) (⊢ren ⊢ρ ⊢≡)
          (⊢-≈ (≡→≈ (sym (swap-0↦-extᵣ-fusion ρ (term ⊢u₁) (t*)))) (⊢ren ⊢ρ ⊢t[u₁])))
-- New
⊢ren ⊢ρ (⊢-Setn ⊢l) = ⊢-Setn (⊢renₗ ⊢ρ ⊢l)
⊢ren ⊢ρ ⊢-Setω = ⊢-Setω
⊢ren ⊢ρ (⊢-lvl ⊢l) = ⊢-lvl (⊢renₗ ⊢ρ ⊢l)
⊢ren ⊢ρ ⊢-Level = ⊢-Level
⊢ren ⊢ρ (⊢-Set<Setω ⊢A) = ⊢-Set<Setω (⊢ren ⊢ρ ⊢A)
⊢ren ⊢ρ ⊢-tt = ⊢-tt
⊢ren ⊢ρ ⊢-Unit = ⊢-Unit
⊢ren ⊢ρ ⊢-False = ⊢-False
⊢ren ⊢ρ (⊢-absurd ⊢P ⊢e) = ⊢-absurd (⊢ren ⊢ρ ⊢P) (⊢ren ⊢ρ ⊢e)
⊢ren ⊢ρ ⊢-ℕ = ⊢-ℕ
⊢ren ⊢ρ ⊢-zero = ⊢-zero
⊢ren ⊢ρ (⊢-suc ⊢k) = ⊢-suc (⊢ren ⊢ρ ⊢k)
⊢ren {ρ = ρ} ⊢ρ (⊢-natrec {P = P} {l = l} ⊢P ⊢z ⊢s ⊢t) =
  ⊢-natrec {l = ren ρ l} (⊢-≈ (motive-ren ρ l) (⊢ren ⊢ρ ⊢P)) (⊢ren ⊢ρ ⊢z)
    (⊢-≈ (≡→≈ (natrec-step-ren ρ P)) (⊢ren ⊢ρ ⊢s)) (⊢ren ⊢ρ ⊢t)
⊢ren {ρ = ρ} ⊢ρ (⊢-natrecω {P = P} ⊢P ⊢z ⊢s ⊢t) =
  ⊢-natrecω (⊢ren ⊢ρ ⊢P) (⊢ren ⊢ρ ⊢z) (⊢-≈ (≡→≈ (natrec-step-ren ρ P)) (⊢ren ⊢ρ ⊢s)) (⊢ren ⊢ρ ⊢t)

⊢renₗ ⊢ρ (⊢-latom ⊢e) = ⊢-latom (⊢ren ⊢ρ ⊢e)
⊢renₗ ⊢ρ ⊢-lzero = ⊢-lzero
⊢renₗ ⊢ρ (⊢-lsuc ⊢l) = ⊢-lsuc (⊢renₗ ⊢ρ ⊢l)
⊢renₗ ⊢ρ (⊢-⊔ ⊢l ⊢r) = ⊢-⊔ (⊢renₗ ⊢ρ ⊢l) (⊢renₗ ⊢ρ ⊢r)

⊢wk : ∀ {n} {Γ : Context n} {t : Term n}
  → wk ⦂ Γ ⇒ᵣ (Γ , t)
⊢wk x = refl

-- Substitution Typings

infix 4 _⦂_⇒ₛ_

_⦂_⇒ₛ_ : ∀ {m n} → Sub m n → Context m → Context n → Set
σ ⦂ Γ₁ ⇒ₛ Γ₂ = ∀ x → Γ₂ ⊢ σ x ⦂ sub σ (lookup Γ₁ x)

⊢extₛ : ∀ {m n σ} {t : Term m} {Γ₁ : Context m} {Γ₂ : Context n}
  → σ      ⦂ Γ₁     ⇒ₛ Γ₂ 
  → extₛ σ ⦂ Γ₁ , t ⇒ₛ Γ₂ , (sub σ t)
⊢extₛ {σ = σ} {t = t} ⊢σ zero = ⊢-` zero (wk-extₛ-fusion σ t)
⊢extₛ {σ = σ} {Γ₁ = Γ₁} ⊢σ (suc x) = ⊢-≈ (≡→≈ (wk-extₛ-fusion σ (lookup Γ₁ x))) (⊢ren (λ _ → refl)  (⊢σ x))

⊢sub : ∀ {m n} {Γ₁ : Context m} {Γ₂ : Context n} {e t σ}
  → σ ⦂ Γ₁ ⇒ₛ Γ₂
  → Γ₁ ⊢ e ⦂ t
  ------------------------
  → Γ₂ ⊢ sub σ e ⦂ sub σ t

⊢subₗ : ∀ {m n} {Γ₁ : Context m} {Γ₂ : Context n} {l σ}
  → σ ⦂ Γ₁ ⇒ₛ Γ₂
  → Γ₁ ⊢ₗ l
  → Γ₂ ⊢ₗ sub σ l

wk-Setn-sub : ∀ {m n} (σ : Sub m n) (l : Lvl m)
  → `Setn sub (extₛ σ) (ren wk l) ≈ `Setn ren wk (sub σ l)
wk-Setn-sub σ l = ≡→≈ (cong `Setn_ (sym (wk-extₛ-fusion σ l)))

natrec-step-sub : ∀ {m n} (σ : Sub m n) (P : Term m) → sub σ (natrec-step P) ≡ natrec-step (sub σ P)
natrec-step-sub σ P rewrite sym (wk-extₛ-fusion (extₛ σ) (ren wk P)) | sym (wk-extₛ-fusion σ P) = refl

motive-sub : ∀ {m n} (σ : Sub m n) (l : Lvl m)
  → sub σ (∀[x⦂ `ℕ ] `Setn (ren wk l)) ≈ ∀[x⦂ `ℕ ] `Setn (ren wk (sub σ l))
motive-sub σ l = ≡→≈ (cong (λ x → ∀[x⦂ `ℕ ] `Setn x) (sym (wk-extₛ-fusion σ l)))

⊢sub ⊢σ (⊢-` x refl) = ⊢σ x
⊢sub ⊢σ (⊢-refl e) = ⊢-refl (⊢sub ⊢σ e)
⊢sub {σ = σ} ⊢σ (⊢-· ⊢l ⊢r) = ⊢-≈ (≡→≈ (swap-0↦-extₛ-fusion σ (term ⊢r) (∀-type ⊢l))) (⊢-· (⊢sub ⊢σ ⊢l) (⊢sub ⊢σ ⊢r))
⊢sub ⊢σ (⊢-≡ ⊢t ⊢l ⊢r) = ⊢-≡ (⊢sub ⊢σ ⊢t) (⊢sub ⊢σ ⊢l) (⊢sub ⊢σ ⊢r)
⊢sub {σ = σ} ⊢σ (⊢-, {e₁ = e₁} {t₂ = t₂} ⊢l ⊢r ⊢t)
  = ⊢-, (⊢sub ⊢σ ⊢l) (⊢-≈ (≡→≈ (sym (swap-0↦-extₛ-fusion σ e₁ t₂))) (⊢sub ⊢σ ⊢r))
        (⊢sub (⊢extₛ ⊢σ) ⊢t)
⊢sub {σ = σ} ⊢σ (⊢-≈ t'≈t ⊢e) = ⊢-≈ (≈-sub σ t'≈t) (⊢sub ⊢σ ⊢e)
⊢sub ⊢σ (⊢-λ ⊢e₁ ⊢e₂) = ⊢-λ (⊢sub ⊢σ ⊢e₁) (⊢sub (⊢extₛ ⊢σ) ⊢e₂)
⊢sub {σ = σ} ⊢σ (⊢-∀ {l₂ = l₂} ⊢e₁ ⊢e₂ ⊢l) = ⊢-∀ (⊢sub ⊢σ ⊢e₁) (⊢-≈ (wk-Setn-sub σ l₂) (⊢sub (⊢extₛ ⊢σ) ⊢e₂)) (⊢subₗ ⊢σ ⊢l)
⊢sub ⊢σ (⊢-∀ω ⊢e₁ ⊢e₂) = ⊢-∀ω (⊢sub ⊢σ ⊢e₁) (⊢sub (⊢extₛ ⊢σ) ⊢e₂)
⊢sub ⊢σ (⊢-∀-dep ⊢e₁ ⊢e₂) = ⊢-∀-dep (⊢sub ⊢σ ⊢e₁) (⊢sub (⊢extₛ ⊢σ) ⊢e₂)
⊢sub {σ = σ} ⊢σ (⊢-∃ {l₂ = l₂} ⊢e₁ ⊢e₂ ⊢l) = ⊢-∃ (⊢sub ⊢σ ⊢e₁) (⊢-≈ (wk-Setn-sub σ l₂) (⊢sub (⊢extₛ ⊢σ) ⊢e₂)) (⊢subₗ ⊢σ ⊢l)
⊢sub ⊢σ (⊢-∃ω ⊢e₁ ⊢e₂) = ⊢-∃ω (⊢sub ⊢σ ⊢e₁) (⊢sub (⊢extₛ ⊢σ) ⊢e₂)
⊢sub ⊢σ (⊢-∃-dep ⊢e₁ ⊢e₂) = ⊢-∃-dep (⊢sub ⊢σ ⊢e₁) (⊢sub (⊢extₛ ⊢σ) ⊢e₂)
⊢sub ⊢σ (⊢-proj₁ e) = ⊢-proj₁ (⊢sub ⊢σ e)
⊢sub {m} {n} {Γ₁} {Γ₂} {e} {t} {σ} ⊢σ (⊢-proj₂ {e = a} {t₂ = t₂} ⊢e)
  = ⊢-≈ (≡→≈ (swap-0↦-extₛ-fusion σ (`proj₁ a) t₂)) (⊢-proj₂ (⊢sub ⊢σ ⊢e))
⊢sub {m} {n} {Γ₁} {Γ₂} {e} {t} {σ} ⊢σ (⊢-subst {l = l} {t = t*} t'⊢t ⊢u₁ ⊢u₂ ⊢≡ ⊢t[u₁])
  = ⊢-≈ (≡→≈ (swap-0↦-extₛ-fusion σ (term ⊢u₂) t* ))
        (⊢-subst (⊢-≈ (wk-Setn-sub σ l) (⊢sub (⊢extₛ ⊢σ) t'⊢t)) (⊢sub ⊢σ ⊢u₁) (⊢sub ⊢σ ⊢u₂) (⊢sub ⊢σ ⊢≡)
          (⊢-≈ (≡→≈ (sym (swap-0↦-extₛ-fusion σ (term ⊢u₁) (t*)))) (⊢sub ⊢σ ⊢t[u₁])))
-- New
⊢sub ⊢σ (⊢-Setn ⊢l) = ⊢-Setn (⊢subₗ ⊢σ ⊢l)
⊢sub ⊢σ ⊢-Setω = ⊢-Setω
⊢sub ⊢σ (⊢-lvl ⊢l) = ⊢-lvl (⊢subₗ ⊢σ ⊢l)
⊢sub ⊢σ ⊢-Level = ⊢-Level
⊢sub ⊢σ (⊢-Set<Setω ⊢A) = ⊢-Set<Setω (⊢sub ⊢σ ⊢A)
⊢sub ⊢σ ⊢-tt = ⊢-tt
⊢sub ⊢σ ⊢-Unit = ⊢-Unit
⊢sub ⊢σ ⊢-False = ⊢-False
⊢sub ⊢σ (⊢-absurd ⊢P ⊢e) = ⊢-absurd (⊢sub ⊢σ ⊢P) (⊢sub ⊢σ ⊢e)
⊢sub ⊢σ ⊢-ℕ = ⊢-ℕ
⊢sub ⊢σ ⊢-zero = ⊢-zero
⊢sub ⊢σ (⊢-suc ⊢k) = ⊢-suc (⊢sub ⊢σ ⊢k)
⊢sub {σ = σ} ⊢σ (⊢-natrec {P = P} {l = l} ⊢P ⊢z ⊢s ⊢t) =
  ⊢-natrec {l = sub σ l} (⊢-≈ (motive-sub σ l) (⊢sub ⊢σ ⊢P)) (⊢sub ⊢σ ⊢z)
    (⊢-≈ (≡→≈ (natrec-step-sub σ P)) (⊢sub ⊢σ ⊢s)) (⊢sub ⊢σ ⊢t)
⊢sub {σ = σ} ⊢σ (⊢-natrecω {P = P} ⊢P ⊢z ⊢s ⊢t) =
  ⊢-natrecω (⊢sub ⊢σ ⊢P) (⊢sub ⊢σ ⊢z) (⊢-≈ (≡→≈ (natrec-step-sub σ P)) (⊢sub ⊢σ ⊢s)) (⊢sub ⊢σ ⊢t)

⊢subₗ ⊢σ (⊢-latom ⊢e) = ⊢-latom (⊢sub ⊢σ ⊢e)
⊢subₗ ⊢σ ⊢-lzero = ⊢-lzero
⊢subₗ ⊢σ (⊢-lsuc ⊢l) = ⊢-lsuc (⊢subₗ ⊢σ ⊢l)
⊢subₗ ⊢σ (⊢-⊔ ⊢l ⊢r) = ⊢-⊔ (⊢subₗ ⊢σ ⊢l) (⊢subₗ ⊢σ ⊢r)

⊢sub₁ : ∀ {n} {Γ : Context n} {e : Term n} {t}
  → Γ ⊢ e ⦂ t
  → 0↦ e ⦂ Γ , t ⇒ₛ Γ
⊢sub₁ {n} {Γ} {e} {t} ⊢e zero = ⊢-≈ (≡→≈ (sym (wk-0↦-fusion e t)))  ⊢e
⊢sub₁ {n} {Γ} {e} {t} ⊢e (suc x) = ⊢-` x (sym (wk-0↦-fusion e (lookup Γ x) ))
