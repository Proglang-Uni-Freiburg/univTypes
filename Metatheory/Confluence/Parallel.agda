module univTypes.Metatheory.Confluence.Parallel where

open import Data.Product renaming (_,_ to ⟨_,_⟩)
open import Data.Sum
open import Data.Nat using (ℕ; zero; suc; _+_)
open import Function using (_∘_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst; cong; cong₂; module ≡-Reasoning; trans)
open import Relation.Nullary using (¬_)
open import Data.Empty using (⊥; ⊥-elim)

open import univTypes.Specification
open import univTypes.Metatheory.Syntax.Substitution using (swap-0↦-extᵣ-fusion; swap-0↦-extₛ-fusion)
open import Data.Fin using (Fin; zero; suc)

--------------------------------------------------------------------------------

-- Congruency rules, but using ↪* instead of ↪

ξ*-λ : ∀ {n} {A : Term n} {e e' : Term (suc n)}
  → e ↪* e'
  ---------------
  → `λ[x⦂ A ] e ↪* `λ[x⦂ A ] e'
ξ*-λ ↪*-refl = ↪*-refl
ξ*-λ (↪*-step x e↪*e') = ↪*-step (ξ-λ x) (ξ*-λ e↪*e')

ξ*-λ₁ : ∀ {n} {A A' : Term n} {e : Term (suc n)}
  → A ↪* A'
  → `λ[x⦂ A ] e ↪* `λ[x⦂ A' ] e
ξ*-λ₁ ↪*-refl = ↪*-refl
ξ*-λ₁ (↪*-step x r) = ↪*-step (ξ-λ₁ x) (ξ*-λ₁ r)

ξ*-·₁ : ∀ {n} {e₁ e₂ e₁' : Term n}
  → e₁ ↪* e₁'
  ---------------------
  → e₁ · e₂ ↪* e₁' · e₂ 
ξ*-·₁ ↪*-refl = ↪*-refl
ξ*-·₁ (↪*-step ↪ ↪*) = ↪*-step (ξ-·₁ ↪) (ξ*-·₁ ↪*)

ξ*-·₂ : ∀ {n} {e₁ e₂ e₂' : Term n}
  → e₂ ↪* e₂'
  ---------------------
  → e₁ · e₂ ↪* e₁ · e₂'
ξ*-·₂ ↪*-refl = ↪*-refl
ξ*-·₂ (↪*-step ↪ ↪*) = ↪*-step (ξ-·₂ ↪) (ξ*-·₂ ↪*)

ξ*-≡₁ : ∀ {n} {e₁ e₂ e₁' : Term n}
  → e₁ ↪* e₁'
  ---------------------
  → e₁ `≡ e₂ ↪* e₁' `≡ e₂ 
ξ*-≡₁ ↪*-refl = ↪*-refl
ξ*-≡₁ (↪*-step ↪ ↪*) = ↪*-step (ξ-≡₁ ↪) (ξ*-≡₁ ↪*)

ξ*-≡₂ : ∀ {n} {e₁ e₂ e₂' : Term n}
  → e₂ ↪* e₂'
  ---------------------
  → e₁ `≡ e₂ ↪* e₁ `≡ e₂'
ξ*-≡₂ ↪*-refl = ↪*-refl
ξ*-≡₂ (↪*-step ↪ ↪*) = ↪*-step (ξ-≡₂ ↪) (ξ*-≡₂ ↪*)

ξ*-,₁ : ∀ {n} {e₁ e₂ e₁' : Term n}
  → e₁ ↪* e₁'
  ---------------------
  → e₁ `, e₂ ↪* e₁' `, e₂ 
ξ*-,₁ ↪*-refl = ↪*-refl
ξ*-,₁ (↪*-step ↪ ↪*) = ↪*-step (ξ-,₁ ↪) (ξ*-,₁ ↪*)

ξ*-,₂ : ∀ {n} {e₁ e₂ e₂' : Term n}
  → e₂ ↪* e₂'
  ---------------------
  → e₁ `, e₂ ↪* e₁ `, e₂'
ξ*-,₂ ↪*-refl = ↪*-refl
ξ*-,₂ (↪*-step ↪ ↪*) = ↪*-step (ξ-,₂ ↪) (ξ*-,₂ ↪*)


ξ*-∀₁ : ∀ {n} {t₁ t₁' : Term n} {t₂ : Term (suc n)}
  → t₁ ↪* t₁'
  -------------------------------
  → ∀[x⦂ t₁ ] t₂ ↪* ∀[x⦂ t₁' ] t₂
ξ*-∀₁ ↪*-refl = ↪*-refl
ξ*-∀₁ (↪*-step ↪ ↪*) = ↪*-step (ξ-∀₁ ↪) (ξ*-∀₁ ↪*)

ξ*-∀₂ : ∀ {n} {t₁ : Term n} {t₂ t₂' : Term (suc n)}
  → t₂ ↪* t₂'
  -------------------------------
  → ∀[x⦂ t₁ ] t₂ ↪* ∀[x⦂ t₁ ] t₂'
ξ*-∀₂ ↪*-refl = ↪*-refl
ξ*-∀₂ (↪*-step ↪ ↪*) = ↪*-step (ξ-∀₂ ↪) (ξ*-∀₂ ↪*)

ξ*-∃₁ : ∀ {n} {t₁ t₁' : Term n} {t₂ : Term (suc n)}
  → t₁ ↪* t₁'
  -------------------------------
  → ∃[x⦂ t₁ ] t₂ ↪* ∃[x⦂ t₁' ] t₂
ξ*-∃₁ ↪*-refl = ↪*-refl
ξ*-∃₁ (↪*-step ↪ ↪*) = ↪*-step (ξ-∃₁ ↪) (ξ*-∃₁ ↪*)

ξ*-∃₂ : ∀ {n} {t₁ : Term n} {t₂ t₂' : Term (suc n)}
  → t₂ ↪* t₂'
  -------------------------------
  → ∃[x⦂ t₁ ] t₂ ↪* ∃[x⦂ t₁ ] t₂'
ξ*-∃₂ ↪*-refl = ↪*-refl
ξ*-∃₂ (↪*-step ↪ ↪*) = ↪*-step (ξ-∃₂ ↪) (ξ*-∃₂ ↪*)

ξ*-proj₁ : ∀ {n} {x x' : Term n}
  → x ↪* x'
  -------------------------------
  → `proj₁ x ↪* `proj₁ x'
ξ*-proj₁ ↪*-refl = ↪*-refl
ξ*-proj₁ (↪*-step x ↪*) = ↪*-step (ξ-proj₁ x) (ξ*-proj₁ ↪*)

ξ*-proj₂ : ∀ {n} {x x' : Term n}
  → x ↪* x'
  -------------------------------
  → `proj₂ x ↪* `proj₂ x'
ξ*-proj₂ ↪*-refl = ↪*-refl
ξ*-proj₂ (↪*-step x ↪*) = ↪*-step (ξ-proj₂ x) (ξ*-proj₂ ↪*)

ξ*-subst₁ : ∀ {n} {t t' : Term (suc n)} {e₁ e₂ : Term n}
  → t ↪* t'
  -------------------------------
  → `subst t e₁ e₂ ↪* `subst t' e₁ e₂
ξ*-subst₁ ↪*-refl = ↪*-refl
ξ*-subst₁ (↪*-step ↪ ↪*) = ↪*-step (ξ-subst₁ ↪) (ξ*-subst₁ ↪* )

ξ*-subst₂ : ∀ {n} {t : Term (suc n)} {e₁ e₁' e₂ : Term n}
  → e₁ ↪* e₁'
  -------------------------------
  → `subst t e₁ e₂ ↪* `subst t e₁' e₂
ξ*-subst₂ ↪*-refl = ↪*-refl
ξ*-subst₂ (↪*-step ↪ ↪*) = ↪*-step (ξ-subst₂ ↪) (ξ*-subst₂ ↪* )

ξ*-subst₃ : ∀ {n} {t : Term (suc n)} {e₁ e₂ e₂' : Term n}
  → e₂ ↪* e₂'
  -------------------------------
  → `subst t e₁ e₂ ↪* `subst t e₁ e₂'
ξ*-subst₃ ↪*-refl = ↪*-refl
ξ*-subst₃ (↪*-step ↪ ↪*) = ↪*-step (ξ-subst₃ ↪) (ξ*-subst₃ ↪* )
-- New
ξ*-lvl : ∀ {n} {x x' : Lvl n}
    → x ↪* x'
    → `lvl x ↪* `lvl x'
ξ*-lvl ↪*-refl = ↪*-refl
ξ*-lvl (↪*-step ↪ ↪*) = ↪*-step (ξ-lvl ↪) (ξ*-lvl ↪*)

ξ*-latom : ∀ {n} {x x' : Term n}
    → x ↪* x'
    → `latom x ↪* `latom x'
ξ*-latom ↪*-refl = ↪*-refl
ξ*-latom (↪*-step ↪ ↪*) = ↪*-step (ξ-latom ↪) (ξ*-latom ↪*)

ξ*-lsuc : ∀ {n} {x x' : Lvl n}
    → x ↪* x'
  -------------------------------
    → `lsuc x ↪* `lsuc x'
ξ*-lsuc ↪*-refl = ↪*-refl
ξ*-lsuc (↪*-step ↪ ↪*) = ↪*-step (ξ-lsuc ↪) (ξ*-lsuc ↪*)

ξ*-Setn : ∀ {n} {x x' : Lvl n}
    → x ↪* x'
  -------------------------------
    → `Setn x ↪* `Setn x'
ξ*-Setn ↪*-refl = ↪*-refl
ξ*-Setn (↪*-step ↪ ↪*) = ↪*-step (ξ-Setn ↪) (ξ*-Setn ↪*)

ξ*-⊔₁ : ∀ {n} {l l' r : Lvl n}
    → l ↪* l'
  -------------------------------
    → l `⊔ r  ↪* l' `⊔ r
ξ*-⊔₁ ↪*-refl = ↪*-refl
ξ*-⊔₁ (↪*-step x l↪l') = ↪*-step (ξ-⊔₁ x) (ξ*-⊔₁ l↪l')

ξ*-⊔₂ : ∀ {n} {l r r' : Lvl n}
    → r ↪* r'
  -------------------------------
    → l `⊔ r  ↪* l `⊔ r'
ξ*-⊔₂ ↪*-refl = ↪*-refl
ξ*-⊔₂ (↪*-step x r↪r') = ↪*-step (ξ-⊔₂ x) (ξ*-⊔₂ r↪r')
--------------------------------------------------------------------------------
-- Parallel Reduction

ξ*-suc : ∀ {n} {k k' : Term n} → k ↪* k' → `suc k ↪* `suc k'
ξ*-suc ↪*-refl = ↪*-refl
ξ*-suc (↪*-step x r) = ↪*-step (ξ-suc x) (ξ*-suc r)

ξ*-absurd : ∀ {n} {P P' e e' : Term n} → P ↪* P' → e ↪* e' → `absurd P e ↪* `absurd P' e'
ξ*-absurd rP re = ↪*-trans (a rP) (b re)
  where
    a : ∀ {n} {P P' e : Term n} → P ↪* P' → `absurd P e ↪* `absurd P' e
    a ↪*-refl = ↪*-refl
    a (↪*-step x r) = ↪*-step (ξ-absurd₁ x) (a r)
    b : ∀ {n} {P e e' : Term n} → e ↪* e' → `absurd P e ↪* `absurd P e'
    b ↪*-refl = ↪*-refl
    b (↪*-step x r) = ↪*-step (ξ-absurd₂ x) (b r)

ξ*-natrec : ∀ {n} {P P' z z' s s' t t' : Term n}
  → P ↪* P' → z ↪* z' → s ↪* s' → t ↪* t' → `natrec P z s t ↪* `natrec P' z' s' t'
ξ*-natrec rP rz rs rt = ↪*-trans (a rP) (↪*-trans (b rz) (↪*-trans (c rs) (d rt)))
  where
    a : ∀ {n} {P P' z s t : Term n} → P ↪* P' → `natrec P z s t ↪* `natrec P' z s t
    a ↪*-refl = ↪*-refl
    a (↪*-step x r) = ↪*-step (ξ-natrec₁ x) (a r)
    b : ∀ {n} {P z z' s t : Term n} → z ↪* z' → `natrec P z s t ↪* `natrec P z' s t
    b ↪*-refl = ↪*-refl
    b (↪*-step x r) = ↪*-step (ξ-natrec₂ x) (b r)
    c : ∀ {n} {P z s s' t : Term n} → s ↪* s' → `natrec P z s t ↪* `natrec P z s' t
    c ↪*-refl = ↪*-refl
    c (↪*-step x r) = ↪*-step (ξ-natrec₃ x) (c r)
    d : ∀ {n} {P z s t t' : Term n} → t ↪* t' → `natrec P z s t ↪* `natrec P z s t'
    d ↪*-refl = ↪*-refl
    d (↪*-step x r) = ↪*-step (ξ-natrec₄ x) (d r)

infix   3  _↪ₚ_
data _↪ₚ_ : ∀ {s n} → Tm s n → Tm s n → Set where
  ξ-` : ∀ {n} {x : Fin n} →
    ` x ↪ₚ ` x
  β-proj₁ : ∀ {n} {x x' a : Term n} →
    x ↪ₚ x' →
    `proj₁ ( x `, a ) ↪ₚ x'
  β-proj₂ : ∀ {n} {x x' a : Term n} →
    x ↪ₚ x' →
    `proj₂ ( a `, x ) ↪ₚ x'
  ξ-proj₁ : ∀ {n} {x x' : Term n} →
    x ↪ₚ x' →
    `proj₁ x ↪ₚ `proj₁ x'
  ξ-proj₂ : ∀ {n} {x x' : Term n} →
    x ↪ₚ x' →
    `proj₂ x ↪ₚ `proj₂ x'
  β-λ : ∀ {n} {A : Term n} {e₁ e₁' : Term (suc n)} {e₂ e₂' : Term n} →
    e₁ ↪ₚ e₁' →
    e₂ ↪ₚ e₂' →
    (`λ[x⦂ A ] e₁) · e₂ ↪ₚ e₁' [ e₂' ]
  ξ-λ : ∀ {n} {A A' : Term n} {e e' : Term (suc n)} →
    A ↪ₚ A' →
    e ↪ₚ e' →
    `λ[x⦂ A ] e ↪ₚ `λ[x⦂ A' ] e'
  ξ-∀ : ∀ {n} {t₁ t₁' : Term n} {t₂ t₂' : Term (suc n)} →
    t₁ ↪ₚ t₁' →
    t₂ ↪ₚ t₂' →
    ∀[x⦂ t₁ ] t₂ ↪ₚ ∀[x⦂ t₁' ] t₂'
  ξ-∃ : ∀ {n} {t₁ t₁' : Term n} {t₂ t₂' : Term (suc n)} →
    t₁ ↪ₚ t₁' →
    t₂ ↪ₚ t₂' →
    ∃[x⦂ t₁ ] t₂ ↪ₚ ∃[x⦂ t₁' ] t₂'
  ξ-· : ∀ {n} {e₁ e₁' e₂ e₂' : Term n} →
    e₁ ↪ₚ e₁' →
    e₂ ↪ₚ e₂' →
    e₁ · e₂ ↪ₚ e₁' · e₂'
  ξ-≡ : ∀ {n} {e₁ e₁' e₂ e₂' : Term n} →
    e₁ ↪ₚ e₁' →
    e₂ ↪ₚ e₂' →
    e₁ `≡ e₂ ↪ₚ e₁' `≡ e₂'
  ξ-, : ∀ {n} {e₁ e₁' e₂ e₂' : Term n} →
    e₁ ↪ₚ e₁' →
    e₂ ↪ₚ e₂' →
    e₁ `, e₂ ↪ₚ e₁' `, e₂'
  ξ-subst : ∀ {n} {e₁ e₁' e₂ e₂' : Term n} {t t' : Term (suc n)} →
    t ↪ₚ t' →
    e₁ ↪ₚ e₁' →
    e₂ ↪ₚ e₂' →
    `subst t e₁ e₂ ↪ₚ `subst t' e₁' e₂'
  β-subst : ∀ {n} {t : Term (suc n)} {e e' : Term n} 
    → e ↪ₚ e'
    → `subst t `refl e ↪ₚ e'
  ξ-refl : ∀ {n} →
    `refl ↪ₚ (`refl {n = n})
-- New:
  ξ-Setω : ∀ {n} {l : ℕ} →
    `Setω l ↪ₚ `Setω_ {n} l
  ξ-Setn : ∀ {n} {x x' : Lvl n} →
    x ↪ₚ x' →
    `Setn x ↪ₚ (`Setn x')
  ξ-Level : ∀ {n} →
    `Level ↪ₚ `Level {n = n}
  ξ-lzero : ∀ {n} →
    `lzero ↪ₚ `lzero {n = n}
  ξ-lsuc : ∀ {n} {x x' : Lvl n} →
    x ↪ₚ x' →
    `lsuc x ↪ₚ `lsuc x'
  ξ-lvl : ∀ {n} {x x' : Lvl n} →
    x ↪ₚ x' →
    `lvl x ↪ₚ `lvl x'
  ξ-latom : ∀ {n} {x x' : Term n} →
    x ↪ₚ x' →
    `latom x ↪ₚ `latom x'
  β-latom : ∀ {n} {x x' : Lvl n} →
    x ↪ₚ x' →
    `latom (`lvl x) ↪ₚ x'
  ξ-⊔ : ∀ {n} {e₁ e₁' e₂ e₂' : Lvl n} →
    e₁ ↪ₚ e₁' →
    e₂ ↪ₚ e₂' →
    e₁ `⊔ e₂ ↪ₚ e₁' `⊔ e₂'
  ξ-tt : ∀ {n} →
    `tt ↪ₚ (`tt {n = n})
  ξ-Unit : ∀ {n} →
    `Unit ↪ₚ (`Unit {n = n})
  ξ-False : ∀ {n} →
    `False ↪ₚ (`False {n = n})
  ξ-absurd : ∀ {n} {P P' e e' : Term n} →
    P ↪ₚ P' → e ↪ₚ e' →
    `absurd P e ↪ₚ `absurd P' e'
  ξ-ℕ : ∀ {n} →
    `ℕ ↪ₚ (`ℕ {n = n})
  ξ-zero : ∀ {n} →
    `zero ↪ₚ (`zero {n = n})
  ξ-suc : ∀ {n} {k k' : Term n} →
    k ↪ₚ k' →
    `suc k ↪ₚ `suc k'
  ξ-natrec : ∀ {n} {P P' z z' s s' t t' : Term n} →
    P ↪ₚ P' → z ↪ₚ z' → s ↪ₚ s' → t ↪ₚ t' →
    `natrec P z s t ↪ₚ `natrec P' z' s' t'
  β-natrec-zero : ∀ {n} {P z z' s : Term n} →
    z ↪ₚ z' →
    `natrec P z s `zero ↪ₚ z'
  β-natrec-suc : ∀ {n} {P P' z z' s s' k k' : Term n} →
    P ↪ₚ P' → z ↪ₚ z' → s ↪ₚ s' → k ↪ₚ k' →
    `natrec P z s (`suc k) ↪ₚ s' · k' · `natrec P' z' s' k'

↪ₚ₁ : ∀ {s n} {fst snd : Tm s n} → (fst ↪ₚ snd) → Tm s n
↪ₚ₁ {fst = fst} _ = fst

↪ₚ₂ : ∀ {s n} {fst snd : Tm s n} → (fst ↪ₚ snd) → Tm s n
↪ₚ₂ {snd = snd} _ = snd
--------------------------------------------------------------------------------

-- Reflexive, transitive closure of parallel reduction

infix   3  _↪ₚ*_
data _↪ₚ*_ : ∀ {s n} → Tm s n → Tm s n → Set where
  ↪ₚ*-refl : ∀ {s n} {e : Tm s n}
    → e ↪ₚ* e
  ↪ₚ*-step : ∀ {s n} {e₁ e₂ e₃ : Tm s n}
    → e₁ ↪ₚ  e₂
    → e₂ ↪ₚ* e₃
    → e₁ ↪ₚ* e₃

↪ₚ*-trans : ∀ {s n} {e₁ e₂ e₃ : Tm s n}
  → e₁ ↪ₚ* e₂
  → e₂ ↪ₚ* e₃
  → e₁ ↪ₚ* e₃
↪ₚ*-trans ↪ₚ*-refl ↪* = ↪*
↪ₚ*-trans (↪ₚ*-step e₁↪ ↪*₁) ↪*₂ = ↪ₚ*-step e₁↪ (↪ₚ*-trans ↪*₁ ↪*₂)

module ↪ₚ*-Reasoning where
  infix 1 begin_
  infixr 2 _↪ₚ⟨_⟩_ _↪ₚ*⟨_⟩_ _≡⟨_⟩_ _≡⟨⟩_
  infix 3 _∎

  begin_ : ∀ {s n} {e₁ e₂ : Tm s n} → e₁ ↪ₚ* e₂ → e₁ ↪ₚ* e₂
  begin p = p

  _↪ₚ⟨_⟩_ : ∀ {s n} (e₁ {e₂} {e₃} : Tm s n) → e₁ ↪ₚ e₂ → e₂ ↪ₚ* e₃ → e₁ ↪ₚ* e₃
  _ ↪ₚ⟨ p ⟩ q = ↪ₚ*-step p q

  _↪ₚ*⟨_⟩_ : ∀ {s n} (e₁ {e₂} {e₃} : Tm s n) → e₁ ↪ₚ* e₂ → e₂ ↪ₚ* e₃ → e₁ ↪ₚ* e₃
  _ ↪ₚ*⟨ p ⟩ q = ↪ₚ*-trans p q

  _≡⟨_⟩_ : ∀ {s n} (e₁ {e₂} {e₃} : Tm s n) → e₁ ≡ e₂ → e₂ ↪ₚ* e₃ → e₁ ↪ₚ* e₃
  _ ≡⟨ refl ⟩ q = q

  _≡⟨⟩_ : ∀ {s n} (e₁ {e₂} {e₃} : Tm s n) → e₁ ↪ₚ* e₂ → e₁ ↪ₚ* e₂
  _ ≡⟨⟩ q = q

  _∎ : ∀ {s n} (e : Tm s n) → e ↪ₚ* e
  _ ∎ = ↪ₚ*-refl

--------------------------------------------------------------------------------

-- Parallel reduction is reflexive

↪ₚ-refl : ∀ {s n} {t : Tm s n}
  → t ↪ₚ t
↪ₚ-refl {n = n} {`refl} = ξ-refl
↪ₚ-refl {n = n} {`tt} = ξ-tt
↪ₚ-refl {n = n} {`Unit} = ξ-Unit
↪ₚ-refl {n = n} {`False} = ξ-False
↪ₚ-refl {n = n} {`absurd P e} = ξ-absurd ↪ₚ-refl ↪ₚ-refl
↪ₚ-refl {n = n} {`ℕ} = ξ-ℕ
↪ₚ-refl {n = n} {`zero} = ξ-zero
↪ₚ-refl {n = n} {`suc k} = ξ-suc ↪ₚ-refl
↪ₚ-refl {n = n} {`natrec P z s t} = ξ-natrec ↪ₚ-refl ↪ₚ-refl ↪ₚ-refl ↪ₚ-refl
↪ₚ-refl {n = n} {` x} = ξ-`
↪ₚ-refl {n = n} {`proj₁ t} = ξ-proj₁ ↪ₚ-refl
↪ₚ-refl {n = n} {`proj₂ t} = ξ-proj₂ ↪ₚ-refl 
↪ₚ-refl {n = n} {`λ[x⦂ A ] t} = ξ-λ ↪ₚ-refl ↪ₚ-refl
↪ₚ-refl {n = n} {t · t₁} = ξ-· ↪ₚ-refl ↪ₚ-refl
↪ₚ-refl {n = n} {∀[x⦂ t ] t₁} = ξ-∀ ↪ₚ-refl ↪ₚ-refl
↪ₚ-refl {n = n} {∃[x⦂ t ] t₁} = ξ-∃ ↪ₚ-refl ↪ₚ-refl
↪ₚ-refl {n = n} {t `, t₁} = ξ-, ↪ₚ-refl ↪ₚ-refl
↪ₚ-refl {n = n} {t `≡ t₁} = ξ-≡ ↪ₚ-refl ↪ₚ-refl
↪ₚ-refl {n = n} {`subst t t₁ t₂} = ξ-subst ↪ₚ-refl ↪ₚ-refl ↪ₚ-refl
↪ₚ-refl {n = n} {`Setω x} = ξ-Setω
↪ₚ-refl {n = n} {`Setn x} = ξ-Setn ↪ₚ-refl
↪ₚ-refl {n = n} {`Level} = ξ-Level
↪ₚ-refl {n = n} {`lvl x} = ξ-lvl ↪ₚ-refl
↪ₚ-refl {n = n} {`latom x} = ξ-latom ↪ₚ-refl
↪ₚ-refl {n = n} {`lzero} = ξ-lzero
↪ₚ-refl {n = n} {`lsuc x} = ξ-lsuc ↪ₚ-refl
↪ₚ-refl {n = n} {x `⊔ x₁} = ξ-⊔ ↪ₚ-refl ↪ₚ-refl

--------------------------------------------------------------------------------

-- Regular reduction implies parallel reduction

↪→↪ₚ : ∀ {s n} {t t' : Tm s n}
  → t ↪ t'
  → t ↪ₚ t'
↪→↪ₚ β-λ          = β-λ ↪ₚ-refl ↪ₚ-refl
↪→↪ₚ (ξ-λ  t↪t')  = ξ-λ ↪ₚ-refl (↪→↪ₚ t↪t')
↪→↪ₚ (ξ-λ₁ t↪t')  = ξ-λ (↪→↪ₚ t↪t') ↪ₚ-refl
↪→↪ₚ (ξ-·₁ t↪t')  = ξ-· (↪→↪ₚ t↪t') ↪ₚ-refl
↪→↪ₚ (ξ-·₂ t↪t')  = ξ-· ↪ₚ-refl (↪→↪ₚ t↪t')
↪→↪ₚ (ξ-∀₁ t↪t')  = ξ-∀ (↪→↪ₚ t↪t') ↪ₚ-refl
↪→↪ₚ (ξ-∀₂ t↪t')  = ξ-∀ ↪ₚ-refl (↪→↪ₚ t↪t')
↪→↪ₚ β-subst = β-subst ↪ₚ-refl
↪→↪ₚ (ξ-∃₁ t↪t') = ξ-∃ (↪→↪ₚ t↪t') ↪ₚ-refl
↪→↪ₚ (ξ-∃₂ t↪t') = ξ-∃ ↪ₚ-refl (↪→↪ₚ t↪t')
↪→↪ₚ (ξ-proj₁ t↪t') = ξ-proj₁ (↪→↪ₚ t↪t')
↪→↪ₚ (ξ-proj₂ t↪t') = ξ-proj₂ (↪→↪ₚ t↪t')
↪→↪ₚ (ξ-,₁ t↪t') = ξ-, (↪→↪ₚ t↪t') ↪ₚ-refl
↪→↪ₚ (ξ-,₂ t↪t') = ξ-, ↪ₚ-refl (↪→↪ₚ t↪t')
↪→↪ₚ (ξ-≡₁ t↪t') = ξ-≡ (↪→↪ₚ t↪t') ↪ₚ-refl
↪→↪ₚ (ξ-≡₂ t↪t') = ξ-≡ ↪ₚ-refl (↪→↪ₚ t↪t')
↪→↪ₚ (ξ-subst₁ t↪t') = ξ-subst (↪→↪ₚ t↪t') ↪ₚ-refl ↪ₚ-refl
↪→↪ₚ (ξ-subst₂ t↪t') = ξ-subst ↪ₚ-refl (↪→↪ₚ t↪t') ↪ₚ-refl
↪→↪ₚ (ξ-subst₃ t↪t') = ξ-subst ↪ₚ-refl ↪ₚ-refl(↪→↪ₚ t↪t')
↪→↪ₚ β-proj₁ = β-proj₁ ↪ₚ-refl
↪→↪ₚ β-proj₂ = β-proj₂ ↪ₚ-refl
-- New
↪→↪ₚ (ξ-⊔₁ x) = ξ-⊔ (↪→↪ₚ x) ↪ₚ-refl
↪→↪ₚ (ξ-⊔₂ x) = ξ-⊔ ↪ₚ-refl (↪→↪ₚ x)
↪→↪ₚ (ξ-Setn x) = ξ-Setn (↪→↪ₚ x)
↪→↪ₚ (ξ-lsuc x) = ξ-lsuc (↪→↪ₚ x)
↪→↪ₚ β-latom = β-latom ↪ₚ-refl
↪→↪ₚ (ξ-lvl x) = ξ-lvl (↪→↪ₚ x)
↪→↪ₚ (ξ-latom x) = ξ-latom (↪→↪ₚ x)
↪→↪ₚ (ξ-suc x) = ξ-suc (↪→↪ₚ x)
↪→↪ₚ β-natrec-zero = β-natrec-zero ↪ₚ-refl
↪→↪ₚ β-natrec-suc = β-natrec-suc ↪ₚ-refl ↪ₚ-refl ↪ₚ-refl ↪ₚ-refl
↪→↪ₚ (ξ-natrec₁ x) = ξ-natrec (↪→↪ₚ x) ↪ₚ-refl ↪ₚ-refl ↪ₚ-refl
↪→↪ₚ (ξ-natrec₂ x) = ξ-natrec ↪ₚ-refl (↪→↪ₚ x) ↪ₚ-refl ↪ₚ-refl
↪→↪ₚ (ξ-natrec₃ x) = ξ-natrec ↪ₚ-refl ↪ₚ-refl (↪→↪ₚ x) ↪ₚ-refl
↪→↪ₚ (ξ-natrec₄ x) = ξ-natrec ↪ₚ-refl ↪ₚ-refl ↪ₚ-refl (↪→↪ₚ x)
↪→↪ₚ (ξ-absurd₁ x) = ξ-absurd (↪→↪ₚ x) ↪ₚ-refl
↪→↪ₚ (ξ-absurd₂ x) = ξ-absurd ↪ₚ-refl (↪→↪ₚ x)

↪*→↪ₚ* : ∀ {s n} {t t' : Tm s n}
  → t ↪* t'
  → t ↪ₚ* t'
↪*→↪ₚ* ↪*-refl = ↪ₚ*-refl
↪*→↪ₚ* (↪*-step t↪x x↪*t') = ↪ₚ*-step (↪→↪ₚ t↪x) (↪*→↪ₚ* x↪*t')

--------------------------------------------------------------------------------

-- Parallel reduction implies regular reduction
↪ₚ→↪* : ∀ {s n} {t t' : Tm s n}
  → t ↪ₚ t'
  → t ↪* t'
↪ₚ→↪* ξ-` = ↪*-refl
↪ₚ→↪* (ξ-λ ↪₀ ↪₁) = ↪*-trans (ξ*-λ₁ (↪ₚ→↪* ↪₀)) (ξ*-λ (↪ₚ→↪* ↪₁))
↪ₚ→↪* (ξ-∀ ↪₁ ↪₂) = b
  where
    a = ξ*-∀₁ (↪ₚ→↪* ↪₁) 
    b = ↪*-trans a (ξ*-∀₂ (↪ₚ→↪* ↪₂))
↪ₚ→↪* (ξ-∃ ↪₁ ↪₂) = b
  where
    a = ξ*-∃₁ (↪ₚ→↪* ↪₁) 
    b = ↪*-trans a (ξ*-∃₂ (↪ₚ→↪* ↪₂))
↪ₚ→↪* (ξ-· ↪₁ ↪₂) = b
  where
    a = ξ*-·₁ (↪ₚ→↪* ↪₁) 
    b = ↪*-trans a (ξ*-·₂ (↪ₚ→↪* ↪₂))
↪ₚ→↪* (ξ-≡ ↪₁ ↪₂) = b
  where
    a = ξ*-≡₁ (↪ₚ→↪* ↪₁) 
    b = ↪*-trans a (ξ*-≡₂ (↪ₚ→↪* ↪₂))
↪ₚ→↪* (ξ-, ↪₁ ↪₂) = b
  where
    a = ξ*-,₁ (↪ₚ→↪* ↪₁) 
    b = ↪*-trans a (ξ*-,₂ (↪ₚ→↪* ↪₂))
↪ₚ→↪* (β-λ ↪₁ ↪₂ ) = d
  where
    a = ξ*-·₁ (ξ*-λ (↪ₚ→↪* ↪₁))
    b = ξ*-·₂ (↪ₚ→↪* (↪₂) )
    c = ↪*-trans a b
    d = ↪*-trans c (↪*-step β-λ ↪*-refl)
↪ₚ→↪* (β-subst e↪e') = ↪*-step β-subst (↪ₚ→↪* e↪e')
↪ₚ→↪* ξ-refl = ↪*-refl
↪ₚ→↪* (ξ-proj₁ ↪) = ξ*-proj₁ (↪ₚ→↪* ↪)
↪ₚ→↪* (ξ-proj₂ ↪) = ξ*-proj₂ (↪ₚ→↪* ↪)
↪ₚ→↪* (ξ-subst t↪ e₁↪ e₂↪) = e
  where
    a = ξ*-subst₁ (↪ₚ→↪* t↪)
    b = ξ*-subst₂ (↪ₚ→↪* e₁↪)
    c = ξ*-subst₃ (↪ₚ→↪* e₂↪)
    d = ↪*-trans a b
    e = ↪*-trans c d
↪ₚ→↪* (β-proj₁ x↪x') = ↪*-step β-proj₁ (↪ₚ→↪* x↪x')
↪ₚ→↪* (β-proj₂ x↪x') = ↪*-step β-proj₂ (↪ₚ→↪* x↪x')
↪ₚ→↪* ξ-Setω = ↪*-refl
↪ₚ→↪* ξ-tt = ↪*-refl
↪ₚ→↪* ξ-Unit = ↪*-refl
↪ₚ→↪* (ξ-Setn x↪x') = ξ*-Setn (↪ₚ→↪* x↪x')
↪ₚ→↪* ξ-Level = ↪*-refl
↪ₚ→↪* ξ-lzero = ↪*-refl
↪ₚ→↪* (ξ-lsuc x↪x') = ξ*-lsuc (↪ₚ→↪* x↪x')
↪ₚ→↪* (ξ-lvl x↪x') = ξ*-lvl (↪ₚ→↪* x↪x')
↪ₚ→↪* (ξ-latom x↪x') = ξ*-latom (↪ₚ→↪* x↪x')
↪ₚ→↪* (β-latom x↪x') = ↪*-step β-latom (↪ₚ→↪* x↪x')
↪ₚ→↪* ξ-ℕ = ↪*-refl
↪ₚ→↪* ξ-zero = ↪*-refl
↪ₚ→↪* (ξ-suc x) = ξ*-suc (↪ₚ→↪* x)
↪ₚ→↪* (ξ-natrec a b c d) = ξ*-natrec (↪ₚ→↪* a) (↪ₚ→↪* b) (↪ₚ→↪* c) (↪ₚ→↪* d)
↪ₚ→↪* (β-natrec-zero x) = ↪*-step β-natrec-zero (↪ₚ→↪* x)
↪ₚ→↪* (β-natrec-suc a b c d) =
  ↪*-step β-natrec-suc
    (↪*-trans (ξ*-·₁ (↪*-trans (ξ*-·₁ (↪ₚ→↪* c)) (ξ*-·₂ (↪ₚ→↪* d))))
              (ξ*-·₂ (ξ*-natrec (↪ₚ→↪* a) (↪ₚ→↪* b) (↪ₚ→↪* c) (↪ₚ→↪* d))))
↪ₚ→↪* ξ-False = ↪*-refl
↪ₚ→↪* (ξ-absurd a b) = ξ*-absurd (↪ₚ→↪* a) (↪ₚ→↪* b)
↪ₚ→↪* (ξ-⊔ l↪l' r↪r') = ↪*-trans a b
  where
    a = ξ*-⊔₁ (↪ₚ→↪* l↪l') 
    b = ξ*-⊔₂ (↪ₚ→↪* r↪r') 

↪ₚ*→↪* : ∀ {s n} {t t' : Tm s n}
  → t ↪ₚ* t'
  → t ↪* t'
↪ₚ*→↪* ↪ₚ*-refl = ↪*-refl
↪ₚ*→↪* (↪ₚ*-step ↪ₚ ↪ₚ*) = ↪*-trans (↪ₚ→↪* ↪ₚ) (↪ₚ*→↪* ↪ₚ*)

--------------------------------------------------------------------------------

↪ₚ-≡ : ∀ {s m} {a b b' : Tm s m} → a ↪ₚ b → b ≡ b' → a ↪ₚ b'
↪ₚ-≡ a↪ₚb b≡b' rewrite b≡b' = a↪ₚb

-- Parallel reduction is preserved under renaming
↪ₚ-ren :
  ∀ {s m n} {t t' : Tm s m} (ρ : Ren m n) →
  t ↪ₚ t' →
  ren ρ t ↪ₚ ren ρ t'
↪ₚ-ren ρ ξ-` = ξ-`
↪ₚ-ren ρ (β-λ ↪₁ ↪₂) = ↪ₚ-≡ (β-λ a b) (swap-0↦-extᵣ-fusion ρ (↪ₚ₂ ↪₂) (↪ₚ₂ ↪₁))
  where 
    a = ↪ₚ-ren (extᵣ ρ) ↪₁
    b = (↪ₚ-ren ρ ↪₂)
↪ₚ-ren ρ (ξ-λ ↪₀ ↪) = ξ-λ (↪ₚ-ren ρ ↪₀) (↪ₚ-ren (extᵣ ρ) ↪)
↪ₚ-ren ρ (ξ-∀ ↪₁ ↪₂) = ξ-∀ (↪ₚ-ren ρ ↪₁) (↪ₚ-ren (extᵣ ρ) ↪₂)
↪ₚ-ren ρ (ξ-· ↪₁ ↪₂) = ξ-· (↪ₚ-ren ρ ↪₁) (↪ₚ-ren ρ ↪₂)
↪ₚ-ren ρ (ξ-proj₁ t↪t') = ξ-proj₁ (↪ₚ-ren ρ t↪t')
↪ₚ-ren ρ (ξ-proj₂ t↪t') = ξ-proj₂ (↪ₚ-ren ρ t↪t')
↪ₚ-ren ρ (ξ-∃ t↪t' t↪t'') = ξ-∃ (↪ₚ-ren ρ t↪t') (↪ₚ-ren (extᵣ ρ) t↪t'')
↪ₚ-ren ρ (ξ-≡ t↪t' t↪t'') = ξ-≡ (↪ₚ-ren ρ t↪t') (↪ₚ-ren ρ t↪t'')
↪ₚ-ren ρ (ξ-, t↪t' t↪t'') = ξ-, (↪ₚ-ren ρ t↪t') (↪ₚ-ren ρ t↪t'')
↪ₚ-ren ρ (ξ-subst t↪t' e₁↪e₁' e₂↪e₂') = ξ-subst (↪ₚ-ren (extᵣ ρ) t↪t') (↪ₚ-ren ρ e₁↪e₁') (↪ₚ-ren ρ e₂↪e₂')
↪ₚ-ren ρ (β-subst e↪e') = β-subst (↪ₚ-ren ρ e↪e')
↪ₚ-ren ρ ξ-refl = ξ-refl
↪ₚ-ren ρ (β-proj₁ x↪x') = β-proj₁ (↪ₚ-ren ρ x↪x')
↪ₚ-ren ρ (β-proj₂ x↪x') = β-proj₂ (↪ₚ-ren ρ x↪x')
↪ₚ-ren ρ ξ-Setω = ξ-Setω
↪ₚ-ren ρ ξ-tt = ξ-tt
↪ₚ-ren ρ ξ-Unit = ξ-Unit
↪ₚ-ren ρ (ξ-Setn x) = ξ-Setn (↪ₚ-ren ρ x)
↪ₚ-ren ρ ξ-Level = ξ-Level
↪ₚ-ren ρ ξ-lzero = ξ-lzero
↪ₚ-ren ρ (ξ-lsuc x) = ξ-lsuc (↪ₚ-ren ρ x)
↪ₚ-ren ρ (ξ-lvl x) = ξ-lvl (↪ₚ-ren ρ x)
↪ₚ-ren ρ (ξ-latom x) = ξ-latom (↪ₚ-ren ρ x)
↪ₚ-ren ρ (β-latom x) = β-latom (↪ₚ-ren ρ x)
↪ₚ-ren ρ (ξ-⊔ l r) = ξ-⊔ (↪ₚ-ren ρ l) (↪ₚ-ren ρ r)
↪ₚ-ren ρ ξ-False = ξ-False
↪ₚ-ren ρ (ξ-absurd a b) = ξ-absurd (↪ₚ-ren ρ a) (↪ₚ-ren ρ b)
↪ₚ-ren ρ ξ-ℕ = ξ-ℕ
↪ₚ-ren ρ ξ-zero = ξ-zero
↪ₚ-ren ρ (ξ-suc x) = ξ-suc (↪ₚ-ren ρ x)
↪ₚ-ren ρ (ξ-natrec a b c d) = ξ-natrec (↪ₚ-ren ρ a) (↪ₚ-ren ρ b) (↪ₚ-ren ρ c) (↪ₚ-ren ρ d)
↪ₚ-ren ρ (β-natrec-zero x) = β-natrec-zero (↪ₚ-ren ρ x)
↪ₚ-ren ρ (β-natrec-suc a b c d) = β-natrec-suc (↪ₚ-ren ρ a) (↪ₚ-ren ρ b) (↪ₚ-ren ρ c) (↪ₚ-ren ρ d)

------------------------------------------------------------------------------

-- A substitution σ₁ reduces to σ₂, if each term of σ₁ reduces to the
-- corresponding term of σ₂.
_↪ₚσ_ : ∀ {m n} (σ₁ σ₂ : Sub m n) → Set
σ₁ ↪ₚσ σ₂ = ∀ x → σ₁ x ↪ₚ σ₂ x

↪ₚσ-refl : ∀ {m n} {σ : Sub m n} →
  σ ↪ₚσ σ
↪ₚσ-refl x = ↪ₚ-refl

↪ₚσ-ext :  ∀ {m n} {σ σ' : Sub m n}
  → σ ↪ₚσ σ'
  → extₛ σ ↪ₚσ extₛ σ'
↪ₚσ-ext ↪σ zero = ξ-`
↪ₚσ-ext ↪σ (suc x) = ↪ₚ-ren wk (↪σ x)

↪ₚσ-sub : ∀ {s m n} {e e' : Tm s m} {σ σ' : Sub m n} →
  σ ↪ₚσ σ' →
  e ↪ₚ e' →
  sub σ e ↪ₚ sub σ' e'
↪ₚσ-sub ↪σ ξ-refl = ξ-refl
↪ₚσ-sub ↪σ ξ-` = ↪σ _
↪ₚσ-sub ↪σ (ξ-λ A↪ₚA' e↪ₚe') = ξ-λ (↪ₚσ-sub ↪σ A↪ₚA') (↪ₚσ-sub (↪ₚσ-ext ↪σ) e↪ₚe')
↪ₚσ-sub ↪σ (ξ-∀ x↪ₚx' e↪ₚe') = ξ-∀ (↪ₚσ-sub ↪σ x↪ₚx') (↪ₚσ-sub (↪ₚσ-ext ↪σ) e↪ₚe')
↪ₚσ-sub ↪σ (ξ-∃ x↪ₚx' e↪ₚe') = ξ-∃ (↪ₚσ-sub ↪σ x↪ₚx') (↪ₚσ-sub (↪ₚσ-ext ↪σ) e↪ₚe')
↪ₚσ-sub ↪σ (ξ-· l↪ₚl' r↪ₚr') = ξ-· (↪ₚσ-sub ↪σ l↪ₚl') (↪ₚσ-sub ↪σ r↪ₚr')
↪ₚσ-sub ↪σ (ξ-≡ l↪ₚl' r↪ₚr') = ξ-≡ (↪ₚσ-sub ↪σ l↪ₚl') (↪ₚσ-sub ↪σ r↪ₚr')
↪ₚσ-sub ↪σ (ξ-, l↪ₚl' r↪ₚr') = ξ-, (↪ₚσ-sub ↪σ l↪ₚl') (↪ₚσ-sub ↪σ r↪ₚr')
↪ₚσ-sub {σ' = σ'} ↪σ (β-λ ₁↪ₚ ₂↪ₚ) 
  = ↪ₚ-≡ (β-λ (↪ₚσ-sub (↪ₚσ-ext ↪σ) ₁↪ₚ) (↪ₚσ-sub ↪σ ₂↪ₚ)) (swap-0↦-extₛ-fusion σ' (↪ₚ₂ ₂↪ₚ) (↪ₚ₂ ₁↪ₚ))
↪ₚσ-sub ↪σ (ξ-proj₁ e↪ₚe') = ξ-proj₁ (↪ₚσ-sub ↪σ e↪ₚe')
↪ₚσ-sub ↪σ (ξ-proj₂ e↪ₚe') = ξ-proj₂ (↪ₚσ-sub ↪σ e↪ₚe')
↪ₚσ-sub ↪σ (ξ-subst t↪ₚt' e₁↪ₚe₁' e₂↪ₚe₂) = ξ-subst (↪ₚσ-sub (↪ₚσ-ext ↪σ) t↪ₚt') (↪ₚσ-sub ↪σ e₁↪ₚe₁') (↪ₚσ-sub ↪σ e₂↪ₚe₂)
↪ₚσ-sub ↪σ (β-subst e↪e') = β-subst (↪ₚσ-sub ↪σ e↪e')
↪ₚσ-sub ↪σ (β-proj₁ x) = β-proj₁ (↪ₚσ-sub ↪σ x)
↪ₚσ-sub ↪σ (β-proj₂ x) = β-proj₂ (↪ₚσ-sub ↪σ x)
↪ₚσ-sub ↪σ ξ-Setω = ξ-Setω
↪ₚσ-sub ↪σ ξ-Unit = ξ-Unit
↪ₚσ-sub ↪σ ξ-tt = ξ-tt
↪ₚσ-sub ↪σ (ξ-Setn x) = ξ-Setn (↪ₚσ-sub ↪σ x)
↪ₚσ-sub ↪σ ξ-Level = ξ-Level
↪ₚσ-sub ↪σ ξ-lzero = ξ-lzero
↪ₚσ-sub ↪σ (ξ-lsuc x) = ξ-lsuc (↪ₚσ-sub ↪σ x)
↪ₚσ-sub ↪σ (ξ-lvl x) = ξ-lvl (↪ₚσ-sub ↪σ x)
↪ₚσ-sub ↪σ (ξ-latom x) = ξ-latom (↪ₚσ-sub ↪σ x)
↪ₚσ-sub ↪σ (β-latom x) = β-latom (↪ₚσ-sub ↪σ x)
↪ₚσ-sub ↪σ (ξ-⊔ x x₁) = ξ-⊔ (↪ₚσ-sub ↪σ x) (↪ₚσ-sub ↪σ x₁)
↪ₚσ-sub ↪σ ξ-False = ξ-False
↪ₚσ-sub ↪σ (ξ-absurd a b) = ξ-absurd (↪ₚσ-sub ↪σ a) (↪ₚσ-sub ↪σ b)
↪ₚσ-sub ↪σ ξ-ℕ = ξ-ℕ
↪ₚσ-sub ↪σ ξ-zero = ξ-zero
↪ₚσ-sub ↪σ (ξ-suc x) = ξ-suc (↪ₚσ-sub ↪σ x)
↪ₚσ-sub ↪σ (ξ-natrec a b c d) = ξ-natrec (↪ₚσ-sub ↪σ a) (↪ₚσ-sub ↪σ b) (↪ₚσ-sub ↪σ c) (↪ₚσ-sub ↪σ d)
↪ₚσ-sub ↪σ (β-natrec-zero x) = β-natrec-zero (↪ₚσ-sub ↪σ x)
↪ₚσ-sub ↪σ (β-natrec-suc a b c d) = β-natrec-suc (↪ₚσ-sub ↪σ a) (↪ₚσ-sub ↪σ b) (↪ₚσ-sub ↪σ c) (↪ₚσ-sub ↪σ d)

↪ₚσ-0↦ : ∀ {n} {e₁ e₂ : Term n} →
  e₁ ↪ₚ e₂ →
  (0↦ e₁) ↪ₚσ (0↦ e₂)
↪ₚσ-0↦ ↪ₚ zero = ↪ₚ
↪ₚσ-0↦ _ (suc x) = ξ-`

↪ₚσ-[] : ∀ {s n} {e₁ e₁' : Tm s (suc n)}  {e₂ e₂' : Term n} →
  e₁ ↪ₚ e₁' →
  e₂ ↪ₚ e₂' →
  e₁ [ e₂ ] ↪ₚ e₁' [ e₂' ]
↪ₚσ-[] ₁↪ₚ ₂↪ₚ = ↪ₚσ-sub (↪ₚσ-0↦  ₂↪ₚ)  ₁↪ₚ

--------------------------------------------------------------------------------

_⁺ : ∀ {s n} → Tm s n → Tm s n
(` x) ⁺               = ` x
(`λ[x⦂ A ] e) ⁺       = `λ[x⦂ A ⁺ ] (e ⁺)
((`λ[x⦂ A ] e₁) · e₂) ⁺ = e₁ ⁺ [ e₂ ⁺ ]
(e₁ · e₂) ⁺           = e₁ ⁺ · (e₂ ⁺)
(e₁ `, e₂) ⁺          = (e₁ ⁺) `, (e₂ ⁺)
(e₁ `≡ e₂) ⁺          = (e₁ ⁺) `≡ (e₂ ⁺)
(∀[x⦂ t₁ ] t₂) ⁺      = ∀[x⦂ (t₁ ⁺) ] (t₂ ⁺)
(∃[x⦂ t₁ ] t₂) ⁺      = ∃[x⦂ (t₁ ⁺) ] (t₂ ⁺)
`refl ⁺               = `refl
`proj₁ (e `, _) ⁺     = (e ⁺)
`proj₂ (_ `, e) ⁺     = (e ⁺)
`proj₁ e ⁺            = `proj₁ (e ⁺)
`proj₂ e ⁺            = `proj₂ (e ⁺)
(`subst t `refl e) ⁺  = (e ⁺)
(`subst t e₁ e₂) ⁺    = `subst (t ⁺) (e₁ ⁺) (e₂ ⁺)
(`Setω x) ⁺ = `Setω x
`Unit ⁺     = `Unit
`tt ⁺       = `tt
(`Setn x) ⁺ = `Setn (x ⁺)
`Level ⁺ = `Level
`lvl x ⁺ = `lvl (x ⁺)
`latom (`lvl x) ⁺ = x ⁺
`latom x ⁺ = `latom (x ⁺)
`lzero ⁺ = `lzero
`lsuc x ⁺ = `lsuc (x ⁺)
(x `⊔ x₁) ⁺ = (x ⁺) `⊔ (x₁ ⁺)
`False ⁺ = `False
(`absurd P e) ⁺ = `absurd (P ⁺) (e ⁺)
`ℕ ⁺ = `ℕ
`zero ⁺ = `zero
(`suc k) ⁺ = `suc (k ⁺)
(`natrec P z s `zero) ⁺ = z ⁺
(`natrec P z s (`suc k)) ⁺ = (s ⁺) · (k ⁺) · `natrec (P ⁺) (z ⁺) (s ⁺) (k ⁺)
(`natrec P z s t) ⁺ = `natrec (P ⁺) (z ⁺) (s ⁺) (t ⁺)

-- Note, in part 4, this proof might have *many* cases. That's to be
-- expected, and most of them are actually very similar.

par-triangle : ∀ {s n} {e e' : Tm s n}
  → e ↪ₚ e'
  → e' ↪ₚ (e ⁺)
par-triangle ξ-` = ξ-`
par-triangle ξ-refl = ξ-refl
par-triangle ξ-Level = ξ-Level
par-triangle ξ-lzero = ξ-lzero
par-triangle (β-λ ₁↪ₚ ₂↪ₚ) = ↪ₚσ-[] (par-triangle ₁↪ₚ) (par-triangle ₂↪ₚ)
par-triangle (β-proj₁ e) = par-triangle e
par-triangle (β-proj₂ e) = par-triangle e
par-triangle (β-subst e) = par-triangle e
par-triangle (β-latom e) = par-triangle e
par-triangle (ξ-λ a x) = ξ-λ (par-triangle a) (par-triangle x)
par-triangle (ξ-∀ x e) = ξ-∀ (par-triangle x) (par-triangle e)
par-triangle (ξ-∃ e e₁) = ξ-∃ (par-triangle e) (par-triangle e₁)
par-triangle (ξ-≡ e e₁) = ξ-≡ (par-triangle e) (par-triangle e₁)
par-triangle (ξ-, e e₁) = ξ-, (par-triangle e) (par-triangle e₁)
par-triangle ξ-Setω = ξ-Setω
par-triangle ξ-tt = ξ-tt
par-triangle ξ-Unit = ξ-Unit
par-triangle (ξ-Setn x) = ξ-Setn (par-triangle x)
par-triangle (ξ-lvl x) = ξ-lvl (par-triangle x)
par-triangle (ξ-lsuc x) = ξ-lsuc (par-triangle x)
par-triangle (ξ-⊔ x x₁) = ξ-⊔ (par-triangle x) (par-triangle x₁)
-- The remaining constructors have a redex position; the contractum of the
-- complete development depends on the shape of the term in that position.
par-triangle (ξ-· (ξ-λ _ l) r) = β-λ (par-triangle l) (par-triangle r)
par-triangle (ξ-proj₁ (ξ-, e e₁)) = β-proj₁ (par-triangle e)
par-triangle (ξ-proj₂ (ξ-, e e₁)) = β-proj₂ (par-triangle e₁)
par-triangle (ξ-subst t ξ-refl e) = β-subst (par-triangle e)
par-triangle (ξ-latom (ξ-lvl l)) = β-latom (par-triangle l)
par-triangle (ξ-· d@ξ-` r) = ξ-· (par-triangle d) (par-triangle r)
par-triangle (ξ-· d@(β-proj₁ _) r) = ξ-· (par-triangle d) (par-triangle r)
par-triangle (ξ-· d@(β-proj₂ _) r) = ξ-· (par-triangle d) (par-triangle r)
par-triangle (ξ-· d@(ξ-proj₁ _) r) = ξ-· (par-triangle d) (par-triangle r)
par-triangle (ξ-· d@(ξ-proj₂ _) r) = ξ-· (par-triangle d) (par-triangle r)
par-triangle (ξ-· d@(β-λ _ _) r) = ξ-· (par-triangle d) (par-triangle r)
par-triangle (ξ-· d@(ξ-∀ _ _) r) = ξ-· (par-triangle d) (par-triangle r)
par-triangle (ξ-· d@(ξ-∃ _ _) r) = ξ-· (par-triangle d) (par-triangle r)
par-triangle (ξ-· d@(ξ-· _ _) r) = ξ-· (par-triangle d) (par-triangle r)
par-triangle (ξ-· d@(ξ-≡ _ _) r) = ξ-· (par-triangle d) (par-triangle r)
par-triangle (ξ-· d@(ξ-, _ _) r) = ξ-· (par-triangle d) (par-triangle r)
par-triangle (ξ-· d@(ξ-subst _ _ _) r) = ξ-· (par-triangle d) (par-triangle r)
par-triangle (ξ-· d@(β-subst _) r) = ξ-· (par-triangle d) (par-triangle r)
par-triangle (ξ-· d@ξ-refl r) = ξ-· (par-triangle d) (par-triangle r)
par-triangle (ξ-· d@ξ-Setω r) = ξ-· (par-triangle d) (par-triangle r)
par-triangle (ξ-· d@(ξ-Setn _) r) = ξ-· (par-triangle d) (par-triangle r)
par-triangle (ξ-· d@ξ-Level r) = ξ-· (par-triangle d) (par-triangle r)
par-triangle (ξ-· d@(ξ-lvl _) r) = ξ-· (par-triangle d) (par-triangle r)
par-triangle (ξ-· d@(ξ-tt) r) = ξ-· (par-triangle d) (par-triangle r)
par-triangle (ξ-· d@(ξ-Unit) r) = ξ-· (par-triangle d) (par-triangle r)
par-triangle (ξ-proj₁ d@ξ-`) = ξ-proj₁ (par-triangle d)
par-triangle (ξ-proj₁ d@(β-proj₁ _)) = ξ-proj₁ (par-triangle d)
par-triangle (ξ-proj₁ d@(β-proj₂ _)) = ξ-proj₁ (par-triangle d)
par-triangle (ξ-proj₁ d@(ξ-proj₁ _)) = ξ-proj₁ (par-triangle d)
par-triangle (ξ-proj₁ d@(ξ-proj₂ _)) = ξ-proj₁ (par-triangle d)
par-triangle (ξ-proj₁ d@(β-λ _ _)) = ξ-proj₁ (par-triangle d)
par-triangle (ξ-proj₁ d@(ξ-λ _ _)) = ξ-proj₁ (par-triangle d)
par-triangle (ξ-proj₁ d@(ξ-∀ _ _)) = ξ-proj₁ (par-triangle d)
par-triangle (ξ-proj₁ d@(ξ-∃ _ _)) = ξ-proj₁ (par-triangle d)
par-triangle (ξ-proj₁ d@(ξ-· _ _)) = ξ-proj₁ (par-triangle d)
par-triangle (ξ-proj₁ d@(ξ-≡ _ _)) = ξ-proj₁ (par-triangle d)
par-triangle (ξ-proj₁ d@(ξ-subst _ _ _)) = ξ-proj₁ (par-triangle d)
par-triangle (ξ-proj₁ d@(β-subst _)) = ξ-proj₁ (par-triangle d)
par-triangle (ξ-proj₁ d@ξ-refl) = ξ-proj₁ (par-triangle d)
par-triangle (ξ-proj₁ d@ξ-Setω) = ξ-proj₁ (par-triangle d)
par-triangle (ξ-proj₁ d@ξ-tt)   = ξ-proj₁ (par-triangle d)
par-triangle (ξ-proj₁ d@ξ-Unit) = ξ-proj₁ (par-triangle d)
par-triangle (ξ-proj₁ d@(ξ-Setn _)) = ξ-proj₁ (par-triangle d)
par-triangle (ξ-proj₁ d@ξ-Level) = ξ-proj₁ (par-triangle d)
par-triangle (ξ-proj₁ d@(ξ-lvl _)) = ξ-proj₁ (par-triangle d)
par-triangle (ξ-proj₂ d@ξ-`) = ξ-proj₂ (par-triangle d)
par-triangle (ξ-proj₂ d@(β-proj₁ _)) = ξ-proj₂ (par-triangle d)
par-triangle (ξ-proj₂ d@(β-proj₂ _)) = ξ-proj₂ (par-triangle d)
par-triangle (ξ-proj₂ d@(ξ-proj₁ _)) = ξ-proj₂ (par-triangle d)
par-triangle (ξ-proj₂ d@(ξ-proj₂ _)) = ξ-proj₂ (par-triangle d)
par-triangle (ξ-proj₂ d@(β-λ _ _)) = ξ-proj₂ (par-triangle d)
par-triangle (ξ-proj₂ d@(ξ-λ _ _)) = ξ-proj₂ (par-triangle d)
par-triangle (ξ-proj₂ d@(ξ-∀ _ _)) = ξ-proj₂ (par-triangle d)
par-triangle (ξ-proj₂ d@(ξ-∃ _ _)) = ξ-proj₂ (par-triangle d)
par-triangle (ξ-proj₂ d@(ξ-· _ _)) = ξ-proj₂ (par-triangle d)
par-triangle (ξ-proj₂ d@(ξ-≡ _ _)) = ξ-proj₂ (par-triangle d)
par-triangle (ξ-proj₂ d@(ξ-subst _ _ _)) = ξ-proj₂ (par-triangle d)
par-triangle (ξ-proj₂ d@(β-subst _)) = ξ-proj₂ (par-triangle d)
par-triangle (ξ-proj₂ d@ξ-refl) = ξ-proj₂ (par-triangle d)
par-triangle (ξ-proj₂ d@ξ-Setω) = ξ-proj₂ (par-triangle d)
par-triangle (ξ-proj₂ d@ξ-tt) = ξ-proj₂ (par-triangle d)
par-triangle (ξ-proj₂ d@ξ-Unit) = ξ-proj₂ (par-triangle d)
par-triangle (ξ-proj₂ d@(ξ-Setn _)) = ξ-proj₂ (par-triangle d)
par-triangle (ξ-proj₂ d@ξ-Level) = ξ-proj₂ (par-triangle d)
par-triangle (ξ-proj₂ d@(ξ-lvl _)) = ξ-proj₂ (par-triangle d)
par-triangle (ξ-subst t d@ξ-` e) = ξ-subst (par-triangle t) (par-triangle d) (par-triangle e)
par-triangle (ξ-subst t d@(β-proj₁ _) e) = ξ-subst (par-triangle t) (par-triangle d) (par-triangle e)
par-triangle (ξ-subst t d@(β-proj₂ _) e) = ξ-subst (par-triangle t) (par-triangle d) (par-triangle e)
par-triangle (ξ-subst t d@(ξ-proj₁ _) e) = ξ-subst (par-triangle t) (par-triangle d) (par-triangle e)
par-triangle (ξ-subst t d@(ξ-proj₂ _) e) = ξ-subst (par-triangle t) (par-triangle d) (par-triangle e)
par-triangle (ξ-subst t d@(β-λ _ _) e) = ξ-subst (par-triangle t) (par-triangle d) (par-triangle e)
par-triangle (ξ-subst t d@(ξ-λ _ _) e) = ξ-subst (par-triangle t) (par-triangle d) (par-triangle e)
par-triangle (ξ-subst t d@(ξ-∀ _ _) e) = ξ-subst (par-triangle t) (par-triangle d) (par-triangle e)
par-triangle (ξ-subst t d@(ξ-∃ _ _) e) = ξ-subst (par-triangle t) (par-triangle d) (par-triangle e)
par-triangle (ξ-subst t d@(ξ-· _ _) e) = ξ-subst (par-triangle t) (par-triangle d) (par-triangle e)
par-triangle (ξ-subst t d@(ξ-≡ _ _) e) = ξ-subst (par-triangle t) (par-triangle d) (par-triangle e)
par-triangle (ξ-subst t d@(ξ-, _ _) e) = ξ-subst (par-triangle t) (par-triangle d) (par-triangle e)
par-triangle (ξ-subst t d@(ξ-subst _ _ _) e) = ξ-subst (par-triangle t) (par-triangle d) (par-triangle e)
par-triangle (ξ-subst t d@(β-subst _) e) = ξ-subst (par-triangle t) (par-triangle d) (par-triangle e)
par-triangle (ξ-subst t d@ξ-Setω e) = ξ-subst (par-triangle t) (par-triangle d) (par-triangle e)
par-triangle (ξ-subst t d@ξ-Unit e) = ξ-subst (par-triangle t) (par-triangle d) (par-triangle e)
par-triangle (ξ-subst t d@ξ-tt e) = ξ-subst (par-triangle t) (par-triangle d) (par-triangle e)
par-triangle (ξ-subst t d@(ξ-Setn _) e) = ξ-subst (par-triangle t) (par-triangle d) (par-triangle e)
par-triangle (ξ-subst t d@ξ-Level e) = ξ-subst (par-triangle t) (par-triangle d) (par-triangle e)
par-triangle (ξ-subst t d@(ξ-lvl _) e) = ξ-subst (par-triangle t) (par-triangle d) (par-triangle e)
par-triangle (ξ-latom d@ξ-`) = ξ-latom (par-triangle d)
par-triangle (ξ-latom d@(β-proj₁ _)) = ξ-latom (par-triangle d)
par-triangle (ξ-latom d@(β-proj₂ _)) = ξ-latom (par-triangle d)
par-triangle (ξ-latom d@(ξ-proj₁ _)) = ξ-latom (par-triangle d)
par-triangle (ξ-latom d@(ξ-proj₂ _)) = ξ-latom (par-triangle d)
par-triangle (ξ-latom d@(β-λ _ _)) = ξ-latom (par-triangle d)
par-triangle (ξ-latom d@(ξ-λ _ _)) = ξ-latom (par-triangle d)
par-triangle (ξ-latom d@(ξ-∀ _ _)) = ξ-latom (par-triangle d)
par-triangle (ξ-latom d@(ξ-∃ _ _)) = ξ-latom (par-triangle d)
par-triangle (ξ-latom d@(ξ-· _ _)) = ξ-latom (par-triangle d)
par-triangle (ξ-latom d@(ξ-≡ _ _)) = ξ-latom (par-triangle d)
par-triangle (ξ-latom d@(ξ-, _ _)) = ξ-latom (par-triangle d)
par-triangle (ξ-latom d@(ξ-subst _ _ _)) = ξ-latom (par-triangle d)
par-triangle (ξ-latom d@(β-subst _)) = ξ-latom (par-triangle d)
par-triangle (ξ-latom d@ξ-refl) = ξ-latom (par-triangle d)
par-triangle (ξ-latom d@ξ-Setω) = ξ-latom (par-triangle d)
par-triangle (ξ-latom d@ξ-Unit) = ξ-latom (par-triangle d)
par-triangle (ξ-latom d@ξ-tt) = ξ-latom (par-triangle d)
par-triangle (ξ-latom d@(ξ-Setn _)) = ξ-latom (par-triangle d)
par-triangle (ξ-latom d@ξ-Level) = ξ-latom (par-triangle d)
par-triangle ξ-False = ξ-False
par-triangle (ξ-absurd a b) = ξ-absurd (par-triangle a) (par-triangle b)
par-triangle (ξ-· d@ξ-False r) = ξ-· (par-triangle d) (par-triangle r)
par-triangle (ξ-proj₁ d@ξ-False) = ξ-proj₁ (par-triangle d)
par-triangle (ξ-proj₂ d@ξ-False) = ξ-proj₂ (par-triangle d)
par-triangle (ξ-subst t d@ξ-False e) = ξ-subst (par-triangle t) (par-triangle d) (par-triangle e)
par-triangle (ξ-latom d@ξ-False) = ξ-latom (par-triangle d)
par-triangle (ξ-natrec P z s d@ξ-False) = ξ-natrec (par-triangle P) (par-triangle z) (par-triangle s) (par-triangle d)
par-triangle (ξ-· d@(ξ-absurd _ _) r) = ξ-· (par-triangle d) (par-triangle r)
par-triangle (ξ-proj₁ d@(ξ-absurd _ _)) = ξ-proj₁ (par-triangle d)
par-triangle (ξ-proj₂ d@(ξ-absurd _ _)) = ξ-proj₂ (par-triangle d)
par-triangle (ξ-subst t d@(ξ-absurd _ _) e) = ξ-subst (par-triangle t) (par-triangle d) (par-triangle e)
par-triangle (ξ-latom d@(ξ-absurd _ _)) = ξ-latom (par-triangle d)
par-triangle (ξ-natrec P z s d@(ξ-absurd _ _)) = ξ-natrec (par-triangle P) (par-triangle z) (par-triangle s) (par-triangle d)
par-triangle ξ-ℕ = ξ-ℕ
par-triangle ξ-zero = ξ-zero
par-triangle (ξ-suc x) = ξ-suc (par-triangle x)
par-triangle (β-natrec-zero z) = par-triangle z
par-triangle (β-natrec-suc P z s k) =
  ξ-· (ξ-· (par-triangle s) (par-triangle k))
      (ξ-natrec (par-triangle P) (par-triangle z) (par-triangle s) (par-triangle k))
par-triangle (ξ-natrec P z s ξ-zero) = β-natrec-zero (par-triangle z)
par-triangle (ξ-natrec P z s (ξ-suc k)) =
  β-natrec-suc (par-triangle P) (par-triangle z) (par-triangle s) (par-triangle k)
par-triangle (ξ-natrec P z s d@ξ-`) = ξ-natrec (par-triangle P) (par-triangle z) (par-triangle s) (par-triangle d)
par-triangle (ξ-natrec P z s d@(β-proj₁ _)) = ξ-natrec (par-triangle P) (par-triangle z) (par-triangle s) (par-triangle d)
par-triangle (ξ-natrec P z s d@(β-proj₂ _)) = ξ-natrec (par-triangle P) (par-triangle z) (par-triangle s) (par-triangle d)
par-triangle (ξ-natrec P z s d@(ξ-proj₁ _)) = ξ-natrec (par-triangle P) (par-triangle z) (par-triangle s) (par-triangle d)
par-triangle (ξ-natrec P z s d@(ξ-proj₂ _)) = ξ-natrec (par-triangle P) (par-triangle z) (par-triangle s) (par-triangle d)
par-triangle (ξ-natrec P z s d@(β-λ _ _)) = ξ-natrec (par-triangle P) (par-triangle z) (par-triangle s) (par-triangle d)
par-triangle (ξ-natrec P z s d@(ξ-λ _ _)) = ξ-natrec (par-triangle P) (par-triangle z) (par-triangle s) (par-triangle d)
par-triangle (ξ-natrec P z s d@(ξ-∀ _ _)) = ξ-natrec (par-triangle P) (par-triangle z) (par-triangle s) (par-triangle d)
par-triangle (ξ-natrec P z s d@(ξ-∃ _ _)) = ξ-natrec (par-triangle P) (par-triangle z) (par-triangle s) (par-triangle d)
par-triangle (ξ-natrec P z s d@(ξ-· _ _)) = ξ-natrec (par-triangle P) (par-triangle z) (par-triangle s) (par-triangle d)
par-triangle (ξ-natrec P z s d@(ξ-≡ _ _)) = ξ-natrec (par-triangle P) (par-triangle z) (par-triangle s) (par-triangle d)
par-triangle (ξ-natrec P z s d@(ξ-, _ _)) = ξ-natrec (par-triangle P) (par-triangle z) (par-triangle s) (par-triangle d)
par-triangle (ξ-natrec P z s d@(ξ-subst _ _ _)) = ξ-natrec (par-triangle P) (par-triangle z) (par-triangle s) (par-triangle d)
par-triangle (ξ-natrec P z s d@(β-subst _)) = ξ-natrec (par-triangle P) (par-triangle z) (par-triangle s) (par-triangle d)
par-triangle (ξ-natrec P z s d@ξ-refl) = ξ-natrec (par-triangle P) (par-triangle z) (par-triangle s) (par-triangle d)
par-triangle (ξ-natrec P z s d@ξ-Setω) = ξ-natrec (par-triangle P) (par-triangle z) (par-triangle s) (par-triangle d)
par-triangle (ξ-natrec P z s d@(ξ-Setn _)) = ξ-natrec (par-triangle P) (par-triangle z) (par-triangle s) (par-triangle d)
par-triangle (ξ-natrec P z s d@ξ-Level) = ξ-natrec (par-triangle P) (par-triangle z) (par-triangle s) (par-triangle d)
par-triangle (ξ-natrec P z s d@(ξ-lvl _)) = ξ-natrec (par-triangle P) (par-triangle z) (par-triangle s) (par-triangle d)
par-triangle (ξ-natrec P z s d@ξ-tt) = ξ-natrec (par-triangle P) (par-triangle z) (par-triangle s) (par-triangle d)
par-triangle (ξ-natrec P z s d@ξ-Unit) = ξ-natrec (par-triangle P) (par-triangle z) (par-triangle s) (par-triangle d)
par-triangle (ξ-natrec P z s d@ξ-ℕ) = ξ-natrec (par-triangle P) (par-triangle z) (par-triangle s) (par-triangle d)
par-triangle (ξ-natrec P z s d@(ξ-natrec _ _ _ _)) = ξ-natrec (par-triangle P) (par-triangle z) (par-triangle s) (par-triangle d)
par-triangle (ξ-natrec P z s d@(β-natrec-zero _)) = ξ-natrec (par-triangle P) (par-triangle z) (par-triangle s) (par-triangle d)
par-triangle (ξ-natrec P z s d@(β-natrec-suc _ _ _ _)) = ξ-natrec (par-triangle P) (par-triangle z) (par-triangle s) (par-triangle d)
par-triangle (ξ-· d@ξ-ℕ r) = ξ-· (par-triangle d) (par-triangle r)
par-triangle (ξ-proj₁ d@ξ-ℕ) = ξ-proj₁ (par-triangle d)
par-triangle (ξ-proj₂ d@ξ-ℕ) = ξ-proj₂ (par-triangle d)
par-triangle (ξ-subst t d@ξ-ℕ e) = ξ-subst (par-triangle t) (par-triangle d) (par-triangle e)
par-triangle (ξ-latom d@ξ-ℕ) = ξ-latom (par-triangle d)
par-triangle (ξ-· d@ξ-zero r) = ξ-· (par-triangle d) (par-triangle r)
par-triangle (ξ-proj₁ d@ξ-zero) = ξ-proj₁ (par-triangle d)
par-triangle (ξ-proj₂ d@ξ-zero) = ξ-proj₂ (par-triangle d)
par-triangle (ξ-subst t d@ξ-zero e) = ξ-subst (par-triangle t) (par-triangle d) (par-triangle e)
par-triangle (ξ-latom d@ξ-zero) = ξ-latom (par-triangle d)
par-triangle (ξ-· d@(ξ-suc _) r) = ξ-· (par-triangle d) (par-triangle r)
par-triangle (ξ-proj₁ d@(ξ-suc _)) = ξ-proj₁ (par-triangle d)
par-triangle (ξ-proj₂ d@(ξ-suc _)) = ξ-proj₂ (par-triangle d)
par-triangle (ξ-subst t d@(ξ-suc _) e) = ξ-subst (par-triangle t) (par-triangle d) (par-triangle e)
par-triangle (ξ-latom d@(ξ-suc _)) = ξ-latom (par-triangle d)
par-triangle (ξ-· d@(ξ-natrec _ _ _ _) r) = ξ-· (par-triangle d) (par-triangle r)
par-triangle (ξ-proj₁ d@(ξ-natrec _ _ _ _)) = ξ-proj₁ (par-triangle d)
par-triangle (ξ-proj₂ d@(ξ-natrec _ _ _ _)) = ξ-proj₂ (par-triangle d)
par-triangle (ξ-subst t d@(ξ-natrec _ _ _ _) e) = ξ-subst (par-triangle t) (par-triangle d) (par-triangle e)
par-triangle (ξ-latom d@(ξ-natrec _ _ _ _)) = ξ-latom (par-triangle d)
par-triangle (ξ-· d@(β-natrec-zero _) r) = ξ-· (par-triangle d) (par-triangle r)
par-triangle (ξ-proj₁ d@(β-natrec-zero _)) = ξ-proj₁ (par-triangle d)
par-triangle (ξ-proj₂ d@(β-natrec-zero _)) = ξ-proj₂ (par-triangle d)
par-triangle (ξ-subst t d@(β-natrec-zero _) e) = ξ-subst (par-triangle t) (par-triangle d) (par-triangle e)
par-triangle (ξ-latom d@(β-natrec-zero _)) = ξ-latom (par-triangle d)
par-triangle (ξ-· d@(β-natrec-suc _ _ _ _) r) = ξ-· (par-triangle d) (par-triangle r)
par-triangle (ξ-proj₁ d@(β-natrec-suc _ _ _ _)) = ξ-proj₁ (par-triangle d)
par-triangle (ξ-proj₂ d@(β-natrec-suc _ _ _ _)) = ξ-proj₂ (par-triangle d)
par-triangle (ξ-subst t d@(β-natrec-suc _ _ _ _) e) = ξ-subst (par-triangle t) (par-triangle d) (par-triangle e)
par-triangle (ξ-latom d@(β-natrec-suc _ _ _ _)) = ξ-latom (par-triangle d)

1→* : ∀ {s m} {e e' : Tm s m} → e ↪ₚ e' → (e ↪ₚ* e')
1→* e↪ₚe' = ↪ₚ*-step e↪ₚe' ↪ₚ*-refl 

strip' : ∀ {s n} {e e₁ e₂ : Tm s n}
  → e ↪ₚ e₁
  → e ↪ₚ e₂
  → ∃[ e' ] (e₁ ↪ₚ e') × (e₂ ↪ₚ e')
strip' e↪ₚe₁ e↪ₚe₂ = ⟨ _ , ⟨ par-triangle e↪ₚe₁ , par-triangle e↪ₚe₂ ⟩ ⟩

strip : ∀ {s n} {e e₁ e₂ : Tm s n}
  → e ↪ₚ e₁
  → e ↪ₚ* e₂
  → ∃[ e' ] (e₁ ↪ₚ* e') × (e₂ ↪ₚ e')
strip e↪ₚe₁ ↪ₚ*-refl = ⟨ _ , ⟨ ↪ₚ*-refl , e↪ₚe₁ ⟩ ⟩
strip e↪ₚe₁ (↪ₚ*-step e↪ₚe₃ e₃↪ₚ*e₂) with strip' e↪ₚe₁ e↪ₚe₃
... | ⟨ e* , ⟨ e₁↪ₚe* , e₃↪ₚe* ⟩ ⟩ with strip e₃↪ₚe* e₃↪ₚ*e₂
...   | ⟨ e' , ⟨ e*↪ₚ*e' , e₂↪ₚe' ⟩ ⟩ = ⟨ e' , ⟨ ↪ₚ*-step e₁↪ₚe* e*↪ₚ*e' , e₂↪ₚe' ⟩ ⟩

-- Confluence for parallel reduction.

confluenceₚ : ∀ {s n} {e e₁ e₂ : Tm s n}
  → e ↪ₚ* e₁
  → e ↪ₚ* e₂
  → ∃[ e' ] (e₁ ↪ₚ* e') × (e₂ ↪ₚ* e')
confluenceₚ ↪ₚ*-refl e↪ₚ*e₂ = ⟨ _ , ⟨ e↪ₚ*e₂ , ↪ₚ*-refl ⟩ ⟩
confluenceₚ (↪ₚ*-step e↪ₚx x↪ₚ*e₁) e↪ₚ*e₂ with strip e↪ₚx e↪ₚ*e₂
... | ⟨ e* , ⟨ x↪ₚ*e* , e₂↪ₚe* ⟩ ⟩ with confluenceₚ x↪ₚ*e₁ x↪ₚ*e*
... | ⟨ e' , ⟨ e₁↪ₚ*e' , e*↪ₚ*e' ⟩ ⟩ = ⟨ e' , ⟨ e₁↪ₚ*e' , ↪ₚ*-step e₂↪ₚe* e*↪ₚ*e' ⟩ ⟩

-- Confluence for our regular reduction. This is what we actually want.

confluence : ∀ {s n} {e e₁ e₂ : Tm s n}
  → e ↪* e₁
  → e ↪* e₂
  → ∃[ e' ]
      e₁ ↪* e' ×
      e₂ ↪* e'
confluence e↪*e₁ e↪*e₂ with confluenceₚ (↪*→↪ₚ* e↪*e₁) (↪*→↪ₚ* e↪*e₂) 
... | ⟨ e' , ⟨ e₁↪ₚ*e' , e₂↪ₚ*e' ⟩ ⟩ = ⟨ e' , ⟨ (↪ₚ*→↪* e₁↪ₚ*e') ,  (↪ₚ*→↪* e₂↪ₚ*e') ⟩ ⟩
