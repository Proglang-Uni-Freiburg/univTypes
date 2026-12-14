module univTypes.Metatheory.Syntax.Substitution where

open import Data.Product
open import Data.Sum
open import Data.Nat using (ℕ; zero; suc; _+_)
open import Function using (_∘_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst; cong; cong₂; module ≡-Reasoning)
open import Relation.Nullary using (¬_)
open import Data.Empty using (⊥; ⊥-elim)

open import univTypes.Specification
open import univTypes.Foundations.Postulates using (fun-ext)
open import Agda.Builtin.Equality.Erase using (primEraseEquality)
open import Data.Fin using (Fin; zero; suc)

--------------------------------------------------------------------------------

-- Composition of two renamings

_∘ᵣᵣ_ : ∀ {n₁ n₂ n₃} → Ren n₂ n₃ → Ren n₁ n₂ → Ren n₁ n₃
(ρ₁ ∘ᵣᵣ ρ₂) x = ρ₁ (ρ₂ x)

ext-dist-∘ᵣᵣ : ∀ {n₁ n₂ n₃} (ρ₁ : Ren n₂ n₃) (ρ₂ : Ren n₁ n₂)
  → extᵣ (ρ₁ ∘ᵣᵣ ρ₂) ≡ (extᵣ ρ₁) ∘ᵣᵣ (extᵣ ρ₂)
ext-dist-∘ᵣᵣ ρ₁ ρ₂ = primEraseEquality (fun-ext eq)
  where
    eq : ∀ {n₁ n₂ n₃} {ρ₁ : Ren n₂ n₃} {ρ₂ : Ren n₁ n₂}
      → (x : Fin (suc n₁)) → extᵣ (ρ₁ ∘ᵣᵣ ρ₂) x ≡ (extᵣ ρ₁ ∘ᵣᵣ extᵣ ρ₂) x
    eq zero = refl
    eq (suc x) = refl


fusion-∘ᵣᵣ-proof : ∀ {s n₁ n₂ n₃} (ρ₁ : Ren n₂ n₃) (ρ₂ : Ren n₁ n₂) (e : Tm s n₁)
  → ren ρ₁ (ren ρ₂ e) ≡ ren (ρ₁ ∘ᵣᵣ ρ₂) e
fusion-∘ᵣᵣ-proof ρ₁ ρ₂ (` x) = refl
fusion-∘ᵣᵣ-proof ρ₁ ρ₂ (`Setω e) = refl
fusion-∘ᵣᵣ-proof ρ₁ ρ₂ (`Setn e) = cong `Setn_  (fusion-∘ᵣᵣ-proof ρ₁ ρ₂ e)
fusion-∘ᵣᵣ-proof ρ₁ ρ₂ `Level = refl
fusion-∘ᵣᵣ-proof ρ₁ ρ₂ (`lvl e) = cong `lvl (fusion-∘ᵣᵣ-proof ρ₁ ρ₂ e)
fusion-∘ᵣᵣ-proof ρ₁ ρ₂ (`latom e) = cong `latom (fusion-∘ᵣᵣ-proof ρ₁ ρ₂ e)
fusion-∘ᵣᵣ-proof ρ₁ ρ₂ `lzero = refl
fusion-∘ᵣᵣ-proof ρ₁ ρ₂ (`lsuc e) = cong `lsuc (fusion-∘ᵣᵣ-proof ρ₁ ρ₂ e)
fusion-∘ᵣᵣ-proof ρ₁ ρ₂ (l `⊔ r) rewrite fusion-∘ᵣᵣ-proof ρ₁ ρ₂ l | fusion-∘ᵣᵣ-proof ρ₁ ρ₂ r = refl
fusion-∘ᵣᵣ-proof ρ₁ ρ₂ `refl = refl
fusion-∘ᵣᵣ-proof ρ₁ ρ₂ `tt = refl
fusion-∘ᵣᵣ-proof ρ₁ ρ₂ `Unit = refl
fusion-∘ᵣᵣ-proof ρ₁ ρ₂ `False = refl
fusion-∘ᵣᵣ-proof ρ₁ ρ₂ (`absurd P e) rewrite fusion-∘ᵣᵣ-proof ρ₁ ρ₂ P | fusion-∘ᵣᵣ-proof ρ₁ ρ₂ e = refl
fusion-∘ᵣᵣ-proof ρ₁ ρ₂ `ℕ = refl
fusion-∘ᵣᵣ-proof ρ₁ ρ₂ `zero = refl
fusion-∘ᵣᵣ-proof ρ₁ ρ₂ (`suc k) rewrite fusion-∘ᵣᵣ-proof ρ₁ ρ₂ k = refl
fusion-∘ᵣᵣ-proof ρ₁ ρ₂ (`natrec P z s t) rewrite fusion-∘ᵣᵣ-proof ρ₁ ρ₂ P | fusion-∘ᵣᵣ-proof ρ₁ ρ₂ z | fusion-∘ᵣᵣ-proof ρ₁ ρ₂ s | fusion-∘ᵣᵣ-proof ρ₁ ρ₂ t = refl
fusion-∘ᵣᵣ-proof ρ₁ ρ₂ (∀[x⦂ x ] e) 
  rewrite fusion-∘ᵣᵣ-proof ρ₁ ρ₂ x | (fusion-∘ᵣᵣ-proof (extᵣ ρ₁) (extᵣ ρ₂) e) | ext-dist-∘ᵣᵣ ρ₁ ρ₂ = refl
fusion-∘ᵣᵣ-proof ρ₁ ρ₂ (l · r) rewrite fusion-∘ᵣᵣ-proof ρ₁ ρ₂ l | fusion-∘ᵣᵣ-proof ρ₁ ρ₂ r = refl
fusion-∘ᵣᵣ-proof ρ₁ ρ₂ (`λ[x⦂ A ] e) rewrite fusion-∘ᵣᵣ-proof ρ₁ ρ₂ A | fusion-∘ᵣᵣ-proof (extᵣ ρ₁) (extᵣ ρ₂) e | ext-dist-∘ᵣᵣ ρ₁ ρ₂ = refl
fusion-∘ᵣᵣ-proof ρ₁ ρ₂ (∃[x⦂ x ] e) 
  rewrite fusion-∘ᵣᵣ-proof ρ₁ ρ₂ x | fusion-∘ᵣᵣ-proof (extᵣ ρ₁) (extᵣ ρ₂) e | ext-dist-∘ᵣᵣ ρ₁ ρ₂ = refl
fusion-∘ᵣᵣ-proof ρ₁ ρ₂ (l `, r) rewrite fusion-∘ᵣᵣ-proof ρ₁ ρ₂ l | fusion-∘ᵣᵣ-proof ρ₁ ρ₂ r = refl
fusion-∘ᵣᵣ-proof ρ₁ ρ₂ (`proj₁ e) rewrite fusion-∘ᵣᵣ-proof ρ₁ ρ₂ e = refl
fusion-∘ᵣᵣ-proof ρ₁ ρ₂ (`proj₂ e) rewrite fusion-∘ᵣᵣ-proof ρ₁ ρ₂ e = refl
fusion-∘ᵣᵣ-proof ρ₁ ρ₂ (l `≡ r) rewrite fusion-∘ᵣᵣ-proof ρ₁ ρ₂ l | fusion-∘ᵣᵣ-proof ρ₁ ρ₂ r = refl
fusion-∘ᵣᵣ-proof ρ₁ ρ₂ (`subst t e₁ e₂) 
  rewrite fusion-∘ᵣᵣ-proof (extᵣ ρ₁) (extᵣ ρ₂) t | fusion-∘ᵣᵣ-proof ρ₁ ρ₂ e₁ | fusion-∘ᵣᵣ-proof ρ₁ ρ₂ e₂ | ext-dist-∘ᵣᵣ ρ₁ ρ₂
    = refl

wk-extᵣ : ∀ {m n} (ρ : Ren m n)
  → wk ∘ᵣᵣ ρ ≡ extᵣ ρ ∘ᵣᵣ wk
wk-extᵣ ρ = refl
open import Relation.Binary.PropositionalEquality using (trans)
wk-extᵣ-fusion-proof : ∀ {s m n} (ρ : Ren m n) (e : Tm s m)
  → ren wk (ren ρ e) ≡ ren (extᵣ ρ) (ren wk e)
wk-extᵣ-fusion-proof ρ e = trans (fusion-∘ᵣᵣ-proof wk ρ e) (trans (cong (λ x → ren x e ) (wk-extᵣ ρ))  (sym (fusion-∘ᵣᵣ-proof (extᵣ ρ) wk e)))

--------------------------------------------------------------------------------

-- Composition of a substitution and a renaming

_∘ₛᵣ_ : ∀ {n₁ n₂ n₃} → Sub n₂ n₃ → Ren n₁ n₂ → Sub n₁ n₃
(σ₁ ∘ₛᵣ ρ₂) x = σ₁ (ρ₂ x)

ext-dist-∘ₛᵣ : ∀ {n₁ n₂ n₃} (σ₁ : Sub n₂ n₃) (ρ₂ : Ren n₁ n₂)
  → extₛ (σ₁ ∘ₛᵣ ρ₂) ≡ (extₛ σ₁) ∘ₛᵣ (extᵣ ρ₂)
ext-dist-∘ₛᵣ _ _ = primEraseEquality (fun-ext λ{zero → refl; (suc x) → refl })

fusion-∘ₛᵣ-proof : ∀ {s n₁ n₂ n₃} (σ₁ : Sub n₂ n₃) (ρ₂ : Ren n₁ n₂) (e : Tm s n₁)
  → sub σ₁ (ren ρ₂ e) ≡ sub (σ₁ ∘ₛᵣ ρ₂) e
fusion-∘ₛᵣ-proof σ ρ (` x)                                                            = refl
fusion-∘ₛᵣ-proof σ ρ (`Setω e) = refl
fusion-∘ₛᵣ-proof σ ρ (`Setn e) rewrite fusion-∘ₛᵣ-proof σ ρ e = refl
fusion-∘ₛᵣ-proof σ ρ `Level = refl
fusion-∘ₛᵣ-proof σ ρ (`lvl e) rewrite fusion-∘ₛᵣ-proof σ ρ e = refl
fusion-∘ₛᵣ-proof σ ρ (`latom e) rewrite fusion-∘ₛᵣ-proof σ ρ e = refl
fusion-∘ₛᵣ-proof σ ρ `lzero = refl
fusion-∘ₛᵣ-proof σ ρ `tt = refl
fusion-∘ₛᵣ-proof σ ρ `Unit = refl
fusion-∘ₛᵣ-proof σ ρ `False = refl
fusion-∘ₛᵣ-proof σ ρ (`absurd P e) rewrite fusion-∘ₛᵣ-proof σ ρ P | fusion-∘ₛᵣ-proof σ ρ e = refl
fusion-∘ₛᵣ-proof σ ρ `ℕ = refl
fusion-∘ₛᵣ-proof σ ρ `zero = refl
fusion-∘ₛᵣ-proof σ ρ (`suc k) rewrite fusion-∘ₛᵣ-proof σ ρ k = refl
fusion-∘ₛᵣ-proof σ ρ (`natrec P z s t) rewrite fusion-∘ₛᵣ-proof σ ρ P | fusion-∘ₛᵣ-proof σ ρ z | fusion-∘ₛᵣ-proof σ ρ s | fusion-∘ₛᵣ-proof σ ρ t = refl
fusion-∘ₛᵣ-proof σ ρ (`lsuc e) rewrite fusion-∘ₛᵣ-proof σ ρ e = refl
fusion-∘ₛᵣ-proof σ ρ (l `⊔ r) rewrite fusion-∘ₛᵣ-proof σ ρ l |  fusion-∘ₛᵣ-proof σ ρ r             = refl
fusion-∘ₛᵣ-proof σ ρ `refl = refl
fusion-∘ₛᵣ-proof σ ρ (`λ[x⦂ A ] e) rewrite fusion-∘ₛᵣ-proof σ ρ A | fusion-∘ₛᵣ-proof (extₛ σ) (extᵣ ρ) e | ext-dist-∘ₛᵣ σ ρ = refl
fusion-∘ₛᵣ-proof σ ρ (l · r) rewrite fusion-∘ₛᵣ-proof σ ρ l |  fusion-∘ₛᵣ-proof σ ρ r             = refl
fusion-∘ₛᵣ-proof σ ρ (∀[x⦂ x ] e) rewrite fusion-∘ₛᵣ-proof σ ρ x 
                                  | fusion-∘ₛᵣ-proof (extₛ σ) (extᵣ ρ) e 
                                  | ext-dist-∘ₛᵣ σ ρ                            = refl
fusion-∘ₛᵣ-proof σ ρ (∃[x⦂ x ] e) rewrite fusion-∘ₛᵣ-proof σ ρ x 
                                  | fusion-∘ₛᵣ-proof (extₛ σ) (extᵣ ρ) e 
                                  | ext-dist-∘ₛᵣ σ ρ                            = refl
fusion-∘ₛᵣ-proof σ ρ (l `, r) rewrite fusion-∘ₛᵣ-proof σ ρ l |  fusion-∘ₛᵣ-proof σ ρ r            = refl
fusion-∘ₛᵣ-proof σ ρ (l `≡ r) rewrite fusion-∘ₛᵣ-proof σ ρ l |  fusion-∘ₛᵣ-proof σ ρ r            = refl
fusion-∘ₛᵣ-proof σ ρ (`proj₁ e) rewrite fusion-∘ₛᵣ-proof σ ρ e = refl
fusion-∘ₛᵣ-proof σ ρ (`proj₂ e) rewrite fusion-∘ₛᵣ-proof σ ρ e = refl
fusion-∘ₛᵣ-proof σ ρ (`subst t e₁ e₂) 
  rewrite fusion-∘ₛᵣ-proof (extₛ σ) (extᵣ ρ) t  | fusion-∘ₛᵣ-proof σ ρ e₁
        | fusion-∘ₛᵣ-proof σ ρ e₂               | ext-dist-∘ₛᵣ σ ρ
                                                                                = refl
--------------------------------------------------------------------------------

-- Composition of a renaming and a substitution

_∘ᵣₛ_ : ∀ {n₁ n₂ n₃} → Ren n₂ n₃ → Sub n₁ n₂ → Sub n₁ n₃
(ρ₁ ∘ᵣₛ σ₂) x = ren ρ₁ (σ₂ x)

suc' : ∀ {n} → (x : Fin n) → Fin (suc n)
suc' x = suc x

fun-ext-aux₁ : ∀ {n₁ n₂ n₃} (ρ₁ : Ren n₂ n₃) (σ₂ : Sub n₁ n₂) (x : Fin (suc n₁))

  → extₛ (ρ₁ ∘ᵣₛ σ₂) x ≡ (extᵣ ρ₁ ∘ᵣₛ extₛ σ₂) x
fun-ext-aux₁ ρ σ zero = refl
fun-ext-aux₁ ρ σ (suc x) = 
                  extₛ (ρ ∘ᵣₛ σ) (suc x)
                    ≡⟨ refl  ⟩
                  ren suc' (ren ρ (σ x))
                    ≡⟨ fusion-∘ᵣᵣ-proof suc' ρ (σ x)  ⟩
                  ren (suc' ∘ᵣᵣ ρ) (σ x)
                    ≡⟨ refl  ⟩
                  ren (extᵣ ρ ∘ᵣᵣ suc') (σ x)
                    ≡⟨ sym (fusion-∘ᵣᵣ-proof (extᵣ ρ) suc' (σ x))  ⟩
                  ren (extᵣ ρ) (ren suc' (σ x))
                    ≡⟨ refl  ⟩
                  ((extᵣ ρ ∘ᵣₛ extₛ σ) (suc x)) ∎
  where open ≡-Reasoning

ext-dist-∘ᵣₛ : ∀ {n₁ n₂ n₃} (ρ₁ : Ren n₂ n₃) (σ₂ : Sub n₁ n₂)
  → extₛ (ρ₁ ∘ᵣₛ σ₂) ≡ (extᵣ ρ₁) ∘ᵣₛ (extₛ σ₂)
ext-dist-∘ᵣₛ ρ σ = primEraseEquality (fun-ext (fun-ext-aux₁ ρ σ))

fusion-∘ᵣₛ-proof : ∀ {s n₁ n₂ n₃} (ρ₁ : Ren n₂ n₃) (σ₂ : Sub n₁ n₂) (e : Tm s n₁)
  → ren ρ₁ (sub σ₂ e) ≡ sub (ρ₁ ∘ᵣₛ σ₂) e
fusion-∘ᵣₛ-proof ρ σ (` x)                                          = refl
fusion-∘ᵣₛ-proof ρ σ (`Setn e) rewrite fusion-∘ᵣₛ-proof ρ σ e = refl
fusion-∘ᵣₛ-proof ρ σ (`Setω e) = refl
fusion-∘ᵣₛ-proof ρ σ `Level = refl
fusion-∘ᵣₛ-proof ρ σ (`lvl e) rewrite fusion-∘ᵣₛ-proof ρ σ e = refl
fusion-∘ᵣₛ-proof ρ σ (`latom e) rewrite fusion-∘ᵣₛ-proof ρ σ e = refl
fusion-∘ᵣₛ-proof ρ σ `lzero = refl
fusion-∘ᵣₛ-proof ρ σ `tt = refl
fusion-∘ᵣₛ-proof ρ σ `Unit = refl
fusion-∘ᵣₛ-proof ρ σ `False = refl
fusion-∘ᵣₛ-proof ρ σ (`absurd P e) rewrite fusion-∘ᵣₛ-proof ρ σ P | fusion-∘ᵣₛ-proof ρ σ e = refl
fusion-∘ᵣₛ-proof ρ σ `ℕ = refl
fusion-∘ᵣₛ-proof ρ σ `zero = refl
fusion-∘ᵣₛ-proof ρ σ (`suc k) rewrite fusion-∘ᵣₛ-proof ρ σ k = refl
fusion-∘ᵣₛ-proof ρ σ (`natrec P z s t) rewrite fusion-∘ᵣₛ-proof ρ σ P | fusion-∘ᵣₛ-proof ρ σ z | fusion-∘ᵣₛ-proof ρ σ s | fusion-∘ᵣₛ-proof ρ σ t = refl
fusion-∘ᵣₛ-proof ρ σ (`lsuc e) rewrite fusion-∘ᵣₛ-proof ρ σ e = refl
fusion-∘ᵣₛ-proof ρ σ (l `⊔ r) rewrite fusion-∘ᵣₛ-proof ρ σ l
                            | fusion-∘ᵣₛ-proof ρ σ r                = refl
fusion-∘ᵣₛ-proof ρ σ `refl = refl
fusion-∘ᵣₛ-proof ρ σ (`λ[x⦂ A ] e) rewrite fusion-∘ᵣₛ-proof ρ σ A | fusion-∘ᵣₛ-proof (extᵣ ρ) (extₛ σ) e 
                            | ext-dist-∘ᵣₛ ρ σ                = refl
fusion-∘ᵣₛ-proof ρ σ (l · r) rewrite fusion-∘ᵣₛ-proof ρ σ l
                            | fusion-∘ᵣₛ-proof ρ σ r                = refl
fusion-∘ᵣₛ-proof ρ σ (∀[x⦂ x ] e) rewrite fusion-∘ᵣₛ-proof ρ σ x
                            | fusion-∘ᵣₛ-proof (extᵣ ρ) (extₛ σ) e
                            |  ext-dist-∘ᵣₛ ρ σ               = refl
fusion-∘ᵣₛ-proof ρ σ (∃[x⦂ x ] e) rewrite fusion-∘ᵣₛ-proof ρ σ x
                            | fusion-∘ᵣₛ-proof (extᵣ ρ) (extₛ σ) e
                            |  ext-dist-∘ᵣₛ ρ σ               = refl
fusion-∘ᵣₛ-proof ρ σ (l `, r) rewrite fusion-∘ᵣₛ-proof ρ σ l
                            | fusion-∘ᵣₛ-proof ρ σ r                = refl
fusion-∘ᵣₛ-proof ρ σ (l `≡ r) rewrite fusion-∘ᵣₛ-proof ρ σ l
                            | fusion-∘ᵣₛ-proof ρ σ r                = refl
fusion-∘ᵣₛ-proof ρ σ (`proj₁ e) rewrite fusion-∘ᵣₛ-proof ρ σ e = refl
fusion-∘ᵣₛ-proof ρ σ (`proj₂ e) rewrite fusion-∘ᵣₛ-proof ρ σ e = refl
fusion-∘ᵣₛ-proof ρ σ (`subst t e₁ e₂) rewrite fusion-∘ᵣₛ-proof (extᵣ ρ) (extₛ σ) t 
                            | fusion-∘ᵣₛ-proof ρ σ e₁ | fusion-∘ᵣₛ-proof ρ σ e₂
                            |  ext-dist-∘ᵣₛ ρ σ               = refl

wk-extₛ : ∀ {m n} (σ : Sub m n)
  → wk ∘ᵣₛ σ ≡ extₛ σ ∘ₛᵣ wk
wk-extₛ σ = refl

wk-extₛ-fusion-proof : ∀ {s m n} (σ : Sub m n) (e : Tm s m)
  → ren wk (sub σ e) ≡ sub (extₛ σ) (ren wk e)
wk-extₛ-fusion-proof σ e = trans (fusion-∘ᵣₛ-proof wk σ e) (trans (cong (λ x → sub x e) (wk-extₛ σ)) (sym (fusion-∘ₛᵣ-proof (extₛ σ) wk e))) 
--------------------------------------------------------------------------------

-- Composition of two substitutions

_∘ₛₛ_ : ∀ {n₁ n₂ n₃} → Sub n₂ n₃ → Sub n₁ n₂ → Sub n₁ n₃
(σ₁ ∘ₛₛ σ₂) x = sub σ₁ (σ₂ x)


fun-ext-aux₂ : ∀ {n₁ n₂ n₃} (σ₁ : Sub n₂ n₃) (σ₂ : Sub n₁ n₂) (x : Fin (suc n₁)) 
  → extₛ (σ₁ ∘ₛₛ σ₂) x ≡ (extₛ σ₁ ∘ₛₛ extₛ σ₂) x
fun-ext-aux₂ _ _ zero = refl
fun-ext-aux₂ σ₁ σ₂ (suc x) = 
                ren suc' (sub σ₁ (σ₂ x))
                  ≡⟨ fusion-∘ᵣₛ-proof suc' σ₁ (σ₂ x) ⟩
                sub (suc' ∘ᵣₛ σ₁) (σ₂ x)
                  ≡⟨ sym (fusion-∘ᵣₛ-proof suc'  σ₁ (σ₂ x)) ⟩
                ren wk (sub σ₁ (σ₂ x))
                  ≡⟨ wk-extₛ-fusion-proof σ₁ (σ₂ x) ⟩
                sub (extₛ σ₁) (ren wk (σ₂ x)) ≡⟨ refl ⟩
                (sub (extₛ σ₁) (ren suc' (σ₂ x))) ∎ 
  where open ≡-Reasoning

ext-dist-∘ₛₛ : ∀ {n₁ n₂ n₃} (σ₁ : Sub n₂ n₃) (σ₂ : Sub n₁ n₂)
  → extₛ (σ₁ ∘ₛₛ σ₂) ≡ (extₛ σ₁) ∘ₛₛ (extₛ σ₂)
ext-dist-∘ₛₛ σ₁ σ₂ = primEraseEquality (fun-ext  (fun-ext-aux₂ σ₁ σ₂))

fusion-∘ₛₛ-proof : ∀ {s n₁ n₂ n₃} (σ₁ : Sub n₂ n₃) (σ₂ : Sub n₁ n₂) (e : Tm s n₁)
  → sub σ₁ (sub σ₂ e) ≡ sub (σ₁ ∘ₛₛ σ₂) e
fusion-∘ₛₛ-proof σ₁ σ₂ (` x) = refl
fusion-∘ₛₛ-proof σ₁ σ₂ (`Setn e) rewrite fusion-∘ₛₛ-proof σ₁ σ₂ e = refl
fusion-∘ₛₛ-proof σ₁ σ₂ (`Setω e) = refl
fusion-∘ₛₛ-proof σ₁ σ₂ `Level = refl
fusion-∘ₛₛ-proof σ₁ σ₂ `tt = refl
fusion-∘ₛₛ-proof σ₁ σ₂ `Unit = refl
fusion-∘ₛₛ-proof σ₁ σ₂ `False = refl
fusion-∘ₛₛ-proof σ₁ σ₂ (`absurd P e) rewrite fusion-∘ₛₛ-proof σ₁ σ₂ P | fusion-∘ₛₛ-proof σ₁ σ₂ e = refl
fusion-∘ₛₛ-proof σ₁ σ₂ `ℕ = refl
fusion-∘ₛₛ-proof σ₁ σ₂ `zero = refl
fusion-∘ₛₛ-proof σ₁ σ₂ (`suc k) rewrite fusion-∘ₛₛ-proof σ₁ σ₂ k = refl
fusion-∘ₛₛ-proof σ₁ σ₂ (`natrec P z s t) rewrite fusion-∘ₛₛ-proof σ₁ σ₂ P | fusion-∘ₛₛ-proof σ₁ σ₂ z | fusion-∘ₛₛ-proof σ₁ σ₂ s | fusion-∘ₛₛ-proof σ₁ σ₂ t = refl
fusion-∘ₛₛ-proof σ₁ σ₂ (`lvl e) rewrite fusion-∘ₛₛ-proof σ₁ σ₂ e = refl
fusion-∘ₛₛ-proof σ₁ σ₂ (`latom e) rewrite fusion-∘ₛₛ-proof σ₁ σ₂ e = refl
fusion-∘ₛₛ-proof σ₁ σ₂ `lzero = refl
fusion-∘ₛₛ-proof σ₁ σ₂ (`lsuc e) rewrite fusion-∘ₛₛ-proof σ₁ σ₂ e = refl
fusion-∘ₛₛ-proof σ₁ σ₂ (l `⊔ r) rewrite fusion-∘ₛₛ-proof σ₁ σ₂ l | fusion-∘ₛₛ-proof σ₁ σ₂ r = refl
fusion-∘ₛₛ-proof σ₁ σ₂ `refl = refl
fusion-∘ₛₛ-proof σ₁ σ₂ (`λ[x⦂ A ] e) rewrite fusion-∘ₛₛ-proof σ₁ σ₂ A | fusion-∘ₛₛ-proof (extₛ σ₁) (extₛ σ₂) e | ext-dist-∘ₛₛ σ₁ σ₂ = refl
fusion-∘ₛₛ-proof σ₁ σ₂ (l · r) rewrite fusion-∘ₛₛ-proof σ₁ σ₂ l | fusion-∘ₛₛ-proof σ₁ σ₂ r = refl
fusion-∘ₛₛ-proof σ₁ σ₂ (l `≡ r) rewrite fusion-∘ₛₛ-proof σ₁ σ₂ l | fusion-∘ₛₛ-proof σ₁ σ₂ r = refl
fusion-∘ₛₛ-proof σ₁ σ₂ (l `, r) rewrite fusion-∘ₛₛ-proof σ₁ σ₂ l | fusion-∘ₛₛ-proof σ₁ σ₂ r = refl
fusion-∘ₛₛ-proof σ₁ σ₂ (∀[x⦂ x ] t) rewrite fusion-∘ₛₛ-proof σ₁ σ₂ x | fusion-∘ₛₛ-proof (extₛ σ₁) (extₛ σ₂) t | ext-dist-∘ₛₛ σ₁ σ₂ = refl
fusion-∘ₛₛ-proof σ₁ σ₂ (∃[x⦂ x ] t) rewrite fusion-∘ₛₛ-proof σ₁ σ₂ x | fusion-∘ₛₛ-proof (extₛ σ₁) (extₛ σ₂) t | ext-dist-∘ₛₛ σ₁ σ₂ = refl
fusion-∘ₛₛ-proof σ₁ σ₂ (`proj₁ e) rewrite fusion-∘ₛₛ-proof σ₁ σ₂ e = refl
fusion-∘ₛₛ-proof σ₁ σ₂ (`proj₂ e) rewrite fusion-∘ₛₛ-proof σ₁ σ₂ e = refl
fusion-∘ₛₛ-proof σ₁ σ₂ (`subst t e₁ e₂) rewrite fusion-∘ₛₛ-proof (extₛ σ₁) (extₛ σ₂) t 
                                          | fusion-∘ₛₛ-proof σ₁ σ₂ e₁
                                          | fusion-∘ₛₛ-proof σ₁ σ₂ e₂
                                          | ext-dist-∘ₛₛ σ₁ σ₂ = refl

-------------------------------------------------------------------------------

-- Identity substitution does nothing

idₛ : ∀ {n} → Sub n n
idₛ x = ` x

extₛ-idₛ : ∀ {n} →
  extₛ (idₛ {n}) ≡ idₛ {suc n}
extₛ-idₛ {n} = primEraseEquality (fun-ext λ{zero → refl; (suc x) → refl})

sub-id-proof : ∀ {s n} (e : Tm s n)
  → sub idₛ e ≡ e
sub-id-proof (` x) = refl
sub-id-proof (`Setn e) = cong (`Setn_) (trans (cong (λ a → sub a e) refl) (sub-id-proof e))
sub-id-proof (`Setω e) = refl
sub-id-proof (`lsuc e) = cong (`lsuc) (trans (cong (λ a → sub a e) refl) (sub-id-proof e))
sub-id-proof `Level = refl
sub-id-proof `tt = refl
sub-id-proof `Unit = refl
sub-id-proof `False = refl
sub-id-proof (`absurd P e) rewrite sub-id-proof P | sub-id-proof e = refl
sub-id-proof `ℕ = refl
sub-id-proof `zero = refl
sub-id-proof (`suc k) rewrite sub-id-proof k = refl
sub-id-proof (`natrec P z s t) rewrite sub-id-proof P | sub-id-proof z | sub-id-proof s | sub-id-proof t = refl
sub-id-proof (`lvl e) = cong `lvl (sub-id-proof e)
sub-id-proof (`latom e) = cong `latom (sub-id-proof e)
sub-id-proof `lzero = refl
sub-id-proof (l `⊔ r) rewrite sub-id-proof l | sub-id-proof r = refl
sub-id-proof `refl = refl
sub-id-proof (`λ[x⦂ A ] e) rewrite sub-id-proof A = cong (λ a → `λ[x⦂ A ] a) (trans (cong (λ a → sub a e) extₛ-idₛ) (sub-id-proof e))
sub-id-proof (`proj₁ e) = cong (λ a → `proj₁ a) (trans (cong (λ a → sub a e) refl) (sub-id-proof e))
sub-id-proof (`proj₂ e) = cong (λ a → `proj₂ a) (trans (cong (λ a → sub a e) refl) (sub-id-proof e))
sub-id-proof (l · r) rewrite sub-id-proof l | sub-id-proof r = refl
sub-id-proof (l `≡ r) rewrite sub-id-proof l | sub-id-proof r = refl
sub-id-proof (l `, r) rewrite sub-id-proof l | sub-id-proof r = refl
sub-id-proof (∀[x⦂ x ] e) rewrite sub-id-proof x = cong (λ a → ∀[x⦂ x ] a) (trans (cong (λ a → sub a e) extₛ-idₛ) (sub-id-proof e))
sub-id-proof (∃[x⦂ x ] e) rewrite sub-id-proof x = cong (λ a → ∃[x⦂ x ] a) (trans (cong (λ a → sub a e) extₛ-idₛ) (sub-id-proof e))
sub-id-proof (`subst t e₁ e₂) rewrite sub-id-proof e₁ | sub-id-proof e₂ 
                                     = cong (λ a → `subst a e₁ e₂) (trans (cong (λ a → sub a t) extₛ-idₛ) (sub-id-proof t))

--------------------------------------------------------------------------------

-- Weakening cancels singleton-substitution

wk-0↦ : ∀ {n} (e : Term n)
  → 0↦ e ∘ₛᵣ wk ≡ idₛ
wk-0↦ e = refl

wk-0↦-fusion-proof : ∀ {s n} (e : Term n) (e' : Tm s n)
  → sub (0↦ e) (ren wk e') ≡ e'
wk-0↦-fusion-proof e e' = trans (fusion-∘ₛᵣ-proof (0↦ e) wk e') (trans (cong (λ a → sub a e') (wk-0↦  e)) (sub-id-proof e')) 

--------------------------------------------------------------------------------

-- Swap singleton-substitution with renaming

swap-0↦-extᵣ : ∀ {m n} (ρ : Ren m n) (e : Term m)
  → (0↦ (ren ρ e)) ∘ₛᵣ (extᵣ ρ)  ≡ ρ ∘ᵣₛ (0↦ e)
swap-0↦-extᵣ ρ e = primEraseEquality (fun-ext λ{zero → refl; (suc x) → refl})

swap-0↦-extᵣ-fusion-proof : ∀ {s m n} (ρ : Ren m n) (e : Term m) (e' : Tm s (suc m))
  → sub (0↦ (ren ρ e)) (ren (extᵣ ρ) e') ≡ ren ρ (sub (0↦ e) e')
swap-0↦-extᵣ-fusion-proof ρ e e' = trans          (fusion-∘ₛᵣ-proof (0↦ (ren ρ e)) (extᵣ ρ) e') 
                                    (trans  (cong (λ a → sub a e') (swap-0↦-extᵣ ρ e))
                                            (sym (fusion-∘ᵣₛ-proof ρ (0↦  e) e')))

-- Swap singleton-substitution with substitution

fun-ext-aux₃ : ∀ {m n} (σ : Sub m n) (e : Term m) (x : _)
  → ((0↦ (sub σ e)) ∘ₛₛ (extₛ σ)) x  ≡ (σ ∘ₛₛ (0↦ e)) x 
fun-ext-aux₃ σ e zero = refl
fun-ext-aux₃ σ e (suc x) = 
                sub (0↦ (sub σ e)) (ren suc' (σ x)) 
                  ≡⟨ cong (sub (0↦ (sub σ e))) (sym (sub-id-proof (ren suc' (σ x)))) ⟩ 
                sub (0↦ (sub σ e)) (sub idₛ (ren suc' (σ x))) 
                  ≡⟨ fusion-∘ₛₛ-proof (0↦ (sub σ e)) idₛ (ren suc' (σ x)) ⟩ 
                sub (0↦ (sub σ e) ∘ₛₛ idₛ) (ren suc' (σ x))
                  ≡⟨ refl ⟩ 
                sub (0↦ (sub σ e)) (ren suc' (σ x))
                  ≡⟨ fusion-∘ₛᵣ-proof (0↦ (sub σ e)) suc' (σ x) ⟩
                sub ((0↦ (sub σ e)) ∘ₛᵣ suc') (σ x)
                  ≡⟨ refl ⟩ 
                sub idₛ (σ x)
                  ≡⟨ sub-id-proof _ ⟩ 
                (σ x) ∎
  where open ≡-Reasoning

swap-0↦-extₛ : ∀ {m n} (σ : Sub m n) (e : Term m)
  → (0↦ (sub σ e)) ∘ₛₛ (extₛ σ)  ≡ σ ∘ₛₛ (0↦ e)
swap-0↦-extₛ σ e = primEraseEquality (fun-ext (fun-ext-aux₃ σ e))

swap-0↦-extₛ-fusion-proof : ∀ {s m n} (σ : Sub m n) (e : Term m) (e' : Tm s (suc m))
  → sub (0↦ (sub σ e)) (sub (extₛ σ) e') ≡ sub σ (sub (0↦ e) e')
swap-0↦-extₛ-fusion-proof σ e e' = 
                      sub (0↦ (sub σ e)) (sub (extₛ σ) e')   
                        ≡⟨ fusion-∘ₛₛ-proof (0↦ (sub σ e)) (extₛ σ) e' ⟩
                      sub (0↦ (sub σ e) ∘ₛₛ extₛ σ) e'
                        ≡⟨ cong (λ a → sub a e') (swap-0↦-extₛ σ e) ⟩
                      sub (σ ∘ₛₛ 0↦ e) e' 
                        ≡⟨ sym (fusion-∘ₛₛ-proof σ (0↦ e) e') ⟩
                      sub σ (sub (0↦ e) e') ∎ 
  where open ≡-Reasoning

--------------------------------------------------------------------------------
-- The lemmas above, with their proofs erased: each reduces to refl once its two
-- sides normalise to the same term. The proofs go through fun-ext, which is a
-- postulate and does not compute; without this, transporting along them (as
-- subject reduction does) gets stuck, and closed derivations do not evaluate.


fusion-∘ᵣᵣ : ∀ {s n₁ n₂ n₃} (ρ₁ : Ren n₂ n₃) (ρ₂ : Ren n₁ n₂) (e : Tm s n₁)
  → ren ρ₁ (ren ρ₂ e) ≡ ren (ρ₁ ∘ᵣᵣ ρ₂) e
fusion-∘ᵣᵣ a b c = primEraseEquality (fusion-∘ᵣᵣ-proof a b c)

wk-extᵣ-fusion : ∀ {s m n} (ρ : Ren m n) (e : Tm s m)
  → ren wk (ren ρ e) ≡ ren (extᵣ ρ) (ren wk e)
wk-extᵣ-fusion a b = primEraseEquality (wk-extᵣ-fusion-proof a b)

fusion-∘ₛᵣ : ∀ {s n₁ n₂ n₃} (σ₁ : Sub n₂ n₃) (ρ₂ : Ren n₁ n₂) (e : Tm s n₁)
  → sub σ₁ (ren ρ₂ e) ≡ sub (σ₁ ∘ₛᵣ ρ₂) e
fusion-∘ₛᵣ a b c = primEraseEquality (fusion-∘ₛᵣ-proof a b c)

fusion-∘ᵣₛ : ∀ {s n₁ n₂ n₃} (ρ₁ : Ren n₂ n₃) (σ₂ : Sub n₁ n₂) (e : Tm s n₁)
  → ren ρ₁ (sub σ₂ e) ≡ sub (ρ₁ ∘ᵣₛ σ₂) e
fusion-∘ᵣₛ a b c = primEraseEquality (fusion-∘ᵣₛ-proof a b c)

wk-extₛ-fusion : ∀ {s m n} (σ : Sub m n) (e : Tm s m)
  → ren wk (sub σ e) ≡ sub (extₛ σ) (ren wk e)
wk-extₛ-fusion a b = primEraseEquality (wk-extₛ-fusion-proof a b)

fusion-∘ₛₛ : ∀ {s n₁ n₂ n₃} (σ₁ : Sub n₂ n₃) (σ₂ : Sub n₁ n₂) (e : Tm s n₁)
  → sub σ₁ (sub σ₂ e) ≡ sub (σ₁ ∘ₛₛ σ₂) e
fusion-∘ₛₛ a b c = primEraseEquality (fusion-∘ₛₛ-proof a b c)

sub-id : ∀ {s n} (e : Tm s n)
  → sub idₛ e ≡ e
sub-id a = primEraseEquality (sub-id-proof a)

wk-0↦-fusion : ∀ {s n} (e : Term n) (e' : Tm s n)
  → sub (0↦ e) (ren wk e') ≡ e'
wk-0↦-fusion a b = primEraseEquality (wk-0↦-fusion-proof a b)

swap-0↦-extᵣ-fusion : ∀ {s m n} (ρ : Ren m n) (e : Term m) (e' : Tm s (suc m))
  → sub (0↦ (ren ρ e)) (ren (extᵣ ρ) e') ≡ ren ρ (sub (0↦ e) e')
swap-0↦-extᵣ-fusion a b c = primEraseEquality (swap-0↦-extᵣ-fusion-proof a b c)

swap-0↦-extₛ-fusion : ∀ {s m n} (σ : Sub m n) (e : Term m) (e' : Tm s (suc m))
  → sub (0↦ (sub σ e)) (sub (extₛ σ) e') ≡ sub σ (sub (0↦ e) e')
swap-0↦-extₛ-fusion a b c = primEraseEquality (swap-0↦-extₛ-fusion-proof a b c)
