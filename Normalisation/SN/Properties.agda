module univTypes.Normalisation.SN.Properties where

open import Data.Empty using (⊥)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (suc)
open import Data.Fin using (Fin; zero; suc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

open import univTypes.Specification
open import univTypes.Foundations.Postulates using (fun-ext)
open import Agda.Builtin.Equality.Erase using (primEraseEquality)
open import univTypes.Metatheory.Syntax.Substitution
  using (swap-0↦-extᵣ-fusion; fusion-∘ₛᵣ; _∘ₛᵣ_; sub-id; idₛ)
open import univTypes.Metatheory.Confluence.Conversion using (↪*→≈)
open import univTypes.Metatheory.Levels.Equality using (~-ren; ~→≋; _≋_)
open _≋_
open import univTypes.Metatheory.Typing.Progress using (head; ↪~*-head)
open import univTypes.Normalisation.SN.Inductive

-- Weak head reduction sequences ---------------------------------------------------

infix 4 _⇒*_

data _⇒*_ {s n} : Tm s n → Tm s n → Set where
  ⇒*-refl : ∀ {e} → e ⇒* e
  ⇒*-step : ∀ {e e' e''} → e ⇒ e' → e' ⇒* e'' → e ⇒* e''

⇒*-trans : ∀ {s n} {e₁ e₂ e₃ : Tm s n} → e₁ ⇒* e₂ → e₂ ⇒* e₃ → e₁ ⇒* e₃
⇒*-trans ⇒*-refl        q = q
⇒*-trans (⇒*-step r rs) q = ⇒*-step r (⇒*-trans rs q)

⇒*→↪* : ∀ {s n} {e e' : Tm s n} → e ⇒* e' → e ↪* e'
⇒*→↪* ⇒*-refl        = ↪*-refl
⇒*→↪* (⇒*-step r rs) = ↪*-step (⇒→↪ r) (⇒*→↪* rs)

⇒*→≈ : ∀ {s n} {e e' : Tm s n} → e ⇒* e' → e ≈ e'
⇒*→≈ rs = ↪*→≈ (⇒*→↪* rs)

-- Closure under weak head expansion.
SN-⇒* : ∀ {s n} {e e' : Tm s n} → e ⇒* e' → SN e' → SN e
SN-⇒* ⇒*-refl        s = s
SN-⇒* (⇒*-step r rs) s = sn-⇒ r (SN-⇒* rs s)

-- Congruences of _⇒*_ along the eliminated position.
⇒*-map : ∀ {s s' m n} (f : Tm s m → Tm s' n)
  → (∀ {a b} → a ⇒ b → f a ⇒ f b)
  → ∀ {a b} → a ⇒* b → f a ⇒* f b
⇒*-map f ⇒f ⇒*-refl        = ⇒*-refl
⇒*-map f ⇒f (⇒*-step r rs) = ⇒*-step (⇒f r) (⇒*-map f ⇒f rs)

-- Renaming ------------------------------------------------------------------------

mutual
  ⇒-ren : ∀ {s m n} {e e' : Tm s m} (ρ : Ren m n) → e ⇒ e' → ren ρ e ⇒ ren ρ e'
  ⇒-ren ρ (⇒β {A = A} {b = b} {a} s₀ s) =
    subst (λ x → ren ρ ((`λ[x⦂ A ] b) · a) ⇒ x) (swap-0↦-extᵣ-fusion ρ a b)
          (⇒β {b = ren (extᵣ ρ) b} (SN-ren ρ s₀) (SN-ren ρ s))
  ⇒-ren ρ (⇒· r)          = ⇒· (⇒-ren ρ r)
  ⇒-ren ρ (⇒π₁ s)         = ⇒π₁ (SN-ren ρ s)
  ⇒-ren ρ (⇒π₂ s)         = ⇒π₂ (SN-ren ρ s)
  ⇒-ren ρ (⇒proj₁ r)      = ⇒proj₁ (⇒-ren ρ r)
  ⇒-ren ρ (⇒proj₂ r)      = ⇒proj₂ (⇒-ren ρ r)
  ⇒-ren ρ (⇒subst-refl s) = ⇒subst-refl (SN-ren (extᵣ ρ) s)
  ⇒-ren ρ (⇒subst r)      = ⇒subst (⇒-ren ρ r)
  ⇒-ren ρ ⇒latom          = ⇒latom
  ⇒-ren ρ (⇒latom-cong r) = ⇒latom-cong (⇒-ren ρ r)
  ⇒-ren ρ (⇒natrec-zero s₁ s₂) = ⇒natrec-zero (SN-ren ρ s₁) (SN-ren ρ s₂)
  ⇒-ren ρ ⇒natrec-suc     = ⇒natrec-suc
  ⇒-ren ρ (⇒natrec r)     = ⇒natrec (⇒-ren ρ r)
  ⇒-ren ρ (⇒absurd r)     = ⇒absurd (⇒-ren ρ r)

  SNe-ren : ∀ {m n} {e : Term m} (ρ : Ren m n) → SNe e → SNe (ren ρ e)
  SNe-ren ρ ne-`             = ne-`
  SNe-ren ρ (ne-· s₁ s₂)     = ne-· (SNe-ren ρ s₁) (SN-ren ρ s₂)
  SNe-ren ρ (ne-proj₁ s)     = ne-proj₁ (SNe-ren ρ s)
  SNe-ren ρ (ne-proj₂ s)     = ne-proj₂ (SNe-ren ρ s)
  SNe-ren ρ (ne-subst s₁ s₂ s₃) =
    ne-subst (SN-ren (extᵣ ρ) s₁) (SNe-ren ρ s₂) (SN-ren ρ s₃)
  SNe-ren ρ (ne-natrec s₁ s₂ s₃ s₄) =
    ne-natrec (SN-ren ρ s₁) (SN-ren ρ s₂) (SN-ren ρ s₃) (SNe-ren ρ s₄)
  SNe-ren ρ (ne-absurd s₁ s₂) = ne-absurd (SN-ren ρ s₁) (SNe-ren ρ s₂)

  SN-ren : ∀ {s m n} {e : Tm s m} (ρ : Ren m n) → SN e → SN (ren ρ e)
  SN-ren ρ (sn-λ s₀ s)    = sn-λ (SN-ren ρ s₀) (SN-ren (extᵣ ρ) s)
  SN-ren ρ (sn-∀ s₁ s₂)   = sn-∀ (SN-ren ρ s₁) (SN-ren (extᵣ ρ) s₂)
  SN-ren ρ (sn-∃ s₁ s₂)   = sn-∃ (SN-ren ρ s₁) (SN-ren (extᵣ ρ) s₂)
  SN-ren ρ (sn-, s₁ s₂)   = sn-, (SN-ren ρ s₁) (SN-ren ρ s₂)
  SN-ren ρ (sn-≡ s₁ s₂)   = sn-≡ (SN-ren ρ s₁) (SN-ren ρ s₂)
  SN-ren ρ sn-refl        = sn-refl
  SN-ren ρ sn-tt          = sn-tt
  SN-ren ρ sn-Unit        = sn-Unit
  SN-ren ρ sn-Level       = sn-Level
  SN-ren ρ sn-Setω        = sn-Setω
  SN-ren ρ (sn-Setn s)    = sn-Setn (SN-ren ρ s)
  SN-ren ρ (sn-lvl s)     = sn-lvl (SN-ren ρ s)
  SN-ren ρ sn-lzero       = sn-lzero
  SN-ren ρ (sn-lsuc s)    = sn-lsuc (SN-ren ρ s)
  SN-ren ρ (sn-⊔ s₁ s₂)   = sn-⊔ (SN-ren ρ s₁) (SN-ren ρ s₂)
  SN-ren ρ (sn-latom s)   = sn-latom (SNe-ren ρ s)
  SN-ren ρ sn-ℕ           = sn-ℕ
  SN-ren ρ sn-False       = sn-False
  SN-ren ρ sn-zero        = sn-zero
  SN-ren ρ (sn-suc s)     = sn-suc (SN-ren ρ s)
  SN-ren ρ (sn-ne s)      = sn-ne (SNe-ren ρ s)
  SN-ren ρ (sn-⇒ r s)     = sn-⇒ (⇒-ren ρ r) (SN-ren ρ s)

⇒*-ren : ∀ {s m n} {e e' : Tm s m} (ρ : Ren m n) → e ⇒* e' → ren ρ e ⇒* ren ρ e'
⇒*-ren ρ ⇒*-refl        = ⇒*-refl
⇒*-ren ρ (⇒*-step r rs) = ⇒*-step (⇒-ren ρ r) (⇒*-ren ρ rs)

-- Identity renaming, and the variable substituted back into a weakened body.

idᵣ : ∀ {n} → Ren n n
idᵣ x = x

-- Renaming by a pointwise identity is the identity.
ren-id' : ∀ {s n} (ρ : Ren n n) → (∀ x → ρ x ≡ x) → (e : Tm s n) → ren ρ e ≡ e
ren-id' ρ h (` x)            = cong `_ (h x)
ren-id' ρ h (`λ[x⦂ A ] e)    = cong₂ `λ[x⦂_]_ (ren-id' ρ h A) (ren-id' (extᵣ ρ) (ext h) e)
  where ext : (∀ x → ρ x ≡ x) → ∀ x → extᵣ ρ x ≡ x
        ext h zero    = refl
        ext h (suc x) = cong suc (h x)
ren-id' ρ h (e₁ · e₂)        = cong₂ _·_ (ren-id' ρ h e₁) (ren-id' ρ h e₂)
ren-id' ρ h (∀[x⦂ e₁ ] e₂)   = cong₂ ∀[x⦂_]_ (ren-id' ρ h e₁) (ren-id' (extᵣ ρ) (ext h) e₂)
  where ext : (∀ x → ρ x ≡ x) → ∀ x → extᵣ ρ x ≡ x
        ext h zero    = refl
        ext h (suc x) = cong suc (h x)
ren-id' ρ h `Unit            = refl
ren-id' ρ h `tt              = refl
ren-id' ρ h (`Setω l)        = refl
ren-id' ρ h (`Setn l)        = cong `Setn_ (ren-id' ρ h l)
ren-id' ρ h `Level           = refl
ren-id' ρ h (`lvl l)         = cong `lvl (ren-id' ρ h l)
ren-id' ρ h (`latom e)       = cong `latom (ren-id' ρ h e)
ren-id' ρ h `lzero           = refl
ren-id' ρ h (`lsuc l)        = cong `lsuc (ren-id' ρ h l)
ren-id' ρ h (l₁ `⊔ l₂)       = cong₂ _`⊔_ (ren-id' ρ h l₁) (ren-id' ρ h l₂)
ren-id' ρ h (∃[x⦂ e₁ ] e₂)   = cong₂ ∃[x⦂_]_ (ren-id' ρ h e₁) (ren-id' (extᵣ ρ) (ext h) e₂)
  where ext : (∀ x → ρ x ≡ x) → ∀ x → extᵣ ρ x ≡ x
        ext h zero    = refl
        ext h (suc x) = cong suc (h x)
ren-id' ρ h (e₁ `, e₂)       = cong₂ _`,_ (ren-id' ρ h e₁) (ren-id' ρ h e₂)
ren-id' ρ h (`proj₁ e)       = cong `proj₁ (ren-id' ρ h e)
ren-id' ρ h (`proj₂ e)       = cong `proj₂ (ren-id' ρ h e)
ren-id' ρ h (e₁ `≡ e₂)       = cong₂ _`≡_ (ren-id' ρ h e₁) (ren-id' ρ h e₂)
ren-id' ρ h `refl            = refl
ren-id' ρ h `False           = refl
ren-id' ρ h (`absurd P e)    = cong₂ `absurd (ren-id' ρ h P) (ren-id' ρ h e)
ren-id' ρ h `ℕ               = refl
ren-id' ρ h `zero            = refl
ren-id' ρ h (`suc k)         = cong `suc_ (ren-id' ρ h k)
ren-id' ρ h (`natrec P z s t)
  rewrite ren-id' ρ h P | ren-id' ρ h z | ren-id' ρ h s | ren-id' ρ h t = refl
ren-id' ρ h (`subst t e₁ e₂) =
  cong₂ (λ t' p → `subst t' (proj p) (proj' p)) (ren-id' (extᵣ ρ) (ext h) t)
        (cong₂ pair (ren-id' ρ h e₁) (ren-id' ρ h e₂))
  where ext : (∀ x → ρ x ≡ x) → ∀ x → extᵣ ρ x ≡ x
        ext h zero    = refl
        ext h (suc x) = cong suc (h x)
        record P : Set where
          constructor pair
          field proj proj' : Term _
        open P

ren-id : ∀ {s n} (e : Tm s n) → ren idᵣ e ≡ e
ren-id = ren-id' idᵣ (λ _ → refl)

-- ren (extᵣ wk) e [ ` zero ] ≡ e: weaken under the binder, then put the
-- fresh variable back.
ext-wk-0 : ∀ {s n} (e : Tm s (suc n)) → ren (extᵣ wk) e [ ` zero ] ≡ e
ext-wk-0 e = primEraseEquality
  (trans (fusion-∘ₛᵣ (0↦ (` zero)) (extᵣ wk) e)
         (trans (cong (λ σ → sub σ e) eq) (sub-id e)))
  where
  eq : (0↦ (` zero)) ∘ₛᵣ extᵣ wk ≡ idₛ
  eq = primEraseEquality (fun-ext λ { zero → refl ; (suc x) → refl })

-- Neutral shapes ------------------------------------------------------------------

-- A variable under eliminations. Reduction and level equality keep this
-- shape, so a neutral type is never convertible to a type former.

data Spine {n} : Term n → Set where
  sp-`     : ∀ {x : Fin n} → Spine (` x)
  sp-·     : ∀ {f a : Term n} → Spine f → Spine (f · a)
  sp-proj₁ : ∀ {e : Term n} → Spine e → Spine (`proj₁ e)
  sp-proj₂ : ∀ {e : Term n} → Spine e → Spine (`proj₂ e)
  sp-subst : ∀ {t : Term (suc n)} {e₁ e₂ : Term n} → Spine e₁ → Spine (`subst t e₁ e₂)
  sp-natrec : ∀ {P z s t : Term n} → Spine t → Spine (`natrec P z s t)
  sp-absurd : ∀ {P e : Term n} → Spine e → Spine (`absurd P e)

↪-Spine : ∀ {n} {e e' : Term n} → Spine e → e ↪ e' → Spine e'
↪-Spine sp-`            ()
↪-Spine (sp-· ())       β-λ
↪-Spine (sp-· sp)       (ξ-·₁ r)     = sp-· (↪-Spine sp r)
↪-Spine (sp-· sp)       (ξ-·₂ r)     = sp-· sp
↪-Spine (sp-proj₁ ())   β-proj₁
↪-Spine (sp-proj₁ sp)   (ξ-proj₁ r)  = sp-proj₁ (↪-Spine sp r)
↪-Spine (sp-proj₂ ())   β-proj₂
↪-Spine (sp-proj₂ sp)   (ξ-proj₂ r)  = sp-proj₂ (↪-Spine sp r)
↪-Spine (sp-subst ())   β-subst
↪-Spine (sp-subst sp)   (ξ-subst₁ r) = sp-subst sp
↪-Spine (sp-subst sp)   (ξ-subst₂ r) = sp-subst (↪-Spine sp r)
↪-Spine (sp-subst sp)   (ξ-subst₃ r) = sp-subst sp
↪-Spine (sp-natrec ())  β-natrec-zero
↪-Spine (sp-natrec ())  β-natrec-suc
↪-Spine (sp-natrec sp)  (ξ-natrec₁ r) = sp-natrec sp
↪-Spine (sp-natrec sp)  (ξ-natrec₂ r) = sp-natrec sp
↪-Spine (sp-natrec sp)  (ξ-natrec₃ r) = sp-natrec sp
↪-Spine (sp-natrec sp)  (ξ-natrec₄ r) = sp-natrec (↪-Spine sp r)
↪-Spine (sp-absurd sp)  (ξ-absurd₁ r) = sp-absurd sp
↪-Spine (sp-absurd sp)  (ξ-absurd₂ r) = sp-absurd (↪-Spine sp r)

~-Spine : ∀ {n} {e e' : Term n} → Spine e → e ~ e' → Spine e'
~-Spine sp p with ~→≋ p
~-Spine sp-`          p | ≋-`           = sp-`
~-Spine (sp-· sp)     p | ≋-· q _       = sp-· (~-Spine sp q)
~-Spine (sp-proj₁ sp) p | ≋-proj₁ q     = sp-proj₁ (~-Spine sp q)
~-Spine (sp-proj₂ sp) p | ≋-proj₂ q     = sp-proj₂ (~-Spine sp q)
~-Spine (sp-subst sp) p | ≋-subst _ q _ = sp-subst (~-Spine sp q)
~-Spine (sp-natrec sp) p | ≋-natrec _ _ _ q = sp-natrec (~-Spine sp q)
~-Spine (sp-absurd sp) p | ≋-absurd _ q = sp-absurd (~-Spine sp q)

↪~*-Spine : ∀ {n} {e e' : Term n} → Spine e → e ↪~* e' → Spine e'
↪~*-Spine sp ↪~*-refl                = sp
↪~*-Spine sp (↪~*-step (↪~-↪ r) rs) = ↪~*-Spine (↪-Spine sp r) rs
↪~*-Spine sp (↪~*-step (↪~-~ p) rs) = ↪~*-Spine (~-Spine sp p) rs

SNe→Spine : ∀ {n} {e : Term n} → SNe e → Spine e
SNe→Spine ne-`             = sp-`
SNe→Spine (ne-· s _)       = sp-· (SNe→Spine s)
SNe→Spine (ne-proj₁ s)     = sp-proj₁ (SNe→Spine s)
SNe→Spine (ne-proj₂ s)     = sp-proj₂ (SNe→Spine s)
SNe→Spine (ne-subst _ s _) = sp-subst (SNe→Spine s)
SNe→Spine (ne-natrec _ _ _ s) = sp-natrec (SNe→Spine s)
SNe→Spine (ne-absurd _ s) = sp-absurd (SNe→Spine s)

Spine-head : ∀ {n} {e : Term n} → Spine e → head e ≡ nothing
Spine-head sp-`         = refl
Spine-head (sp-· _)     = refl
Spine-head (sp-proj₁ _) = refl
Spine-head (sp-proj₂ _) = refl
Spine-head (sp-subst _) = refl
Spine-head (sp-natrec _) = refl
Spine-head (sp-absurd _) = refl

-- A neutral term is never convertible to a type former.
Spine≉head : ∀ {n} {N W : Term n} {h} → Spine N → N ≈ W → head W ≡ just h → ⊥
Spine≉head sp (mk-≈ _ p q) hW with trans (sym (Spine-head (↪~*-Spine sp p))) (↪~*-head q hW)
... | ()
