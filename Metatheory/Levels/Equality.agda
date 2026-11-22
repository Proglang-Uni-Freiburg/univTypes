module univTypes.Metatheory.Levels.Equality where

open import Data.Nat using (ℕ; suc)
open import Data.Product using (_×_) renaming (_,_ to ⟨_,_⟩)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Data.Fin using (Fin; zero; suc)
open import univTypes.Specification

-- On terms, level equality is a pure congruence: the level equations only
-- relate level expressions. So ~-equal terms have the same outermost
-- constructor, with ~-equal arguments. _≋_ makes this one layer explicit.

infix 4 _≋_

data _≋_ : ∀ {s n} → Tm s n → Tm s n → Set where
  ≋-`     : ∀ {n} {x : Fin n} → ` x ≋ ` x
  ≋-λ     : ∀ {n} {A A' : Term n} {e e' : Term (suc n)} → A ~ A' → e ~ e' → `λ[x⦂ A ] e ≋ `λ[x⦂ A' ] e'
  ≋-·     : ∀ {n} {e₁ e₁' e₂ e₂' : Term n} → e₁ ~ e₁' → e₂ ~ e₂' → e₁ · e₂ ≋ e₁' · e₂'
  ≋-∀     : ∀ {n} {t₁ t₁' : Term n} {t₂ t₂'} → t₁ ~ t₁' → t₂ ~ t₂' → ∀[x⦂ t₁ ] t₂ ≋ ∀[x⦂ t₁' ] t₂'
  ≋-Setω  : ∀ {n} {l : ℕ} → `Setω_ {n} l ≋ `Setω l
  ≋-Setn  : ∀ {n} {l l' : Lvl n} → l ~ l' → `Setn l ≋ `Setn l'
  ≋-Level : ∀ {n} → `Level {n} ≋ `Level
  ≋-lvl   : ∀ {n} {l l' : Lvl n} → l ~ l' → `lvl l ≋ `lvl l'
  ≋-∃     : ∀ {n} {t₁ t₁' : Term n} {t₂ t₂'} → t₁ ~ t₁' → t₂ ~ t₂' → ∃[x⦂ t₁ ] t₂ ≋ ∃[x⦂ t₁' ] t₂'
  ≋-,     : ∀ {n} {e₁ e₁' e₂ e₂' : Term n} → e₁ ~ e₁' → e₂ ~ e₂' → (e₁ `, e₂) ≋ (e₁' `, e₂')
  ≋-proj₁ : ∀ {n} {e e' : Term n} → e ~ e' → `proj₁ e ≋ `proj₁ e'
  ≋-proj₂ : ∀ {n} {e e' : Term n} → e ~ e' → `proj₂ e ≋ `proj₂ e'
  ≋-≡     : ∀ {n} {e₁ e₁' e₂ e₂' : Term n} → e₁ ~ e₁' → e₂ ~ e₂' → (e₁ `≡ e₂) ≋ (e₁' `≡ e₂')
  ≋-`refl : ∀ {n} → `refl {n} ≋ `refl
  ≋-subst : ∀ {n} {t t' : Term (suc n)} {e₁ e₁' e₂ e₂' : Term n}
    → t ~ t' → e₁ ~ e₁' → e₂ ~ e₂' → `subst t e₁ e₂ ≋ `subst t' e₁' e₂'
  ≋-`Unit : ∀ {n} → `Unit {n} ≋ `Unit
  ≋-`tt : ∀ {n} → `tt {n} ≋ `tt
  ≋-False  : ∀ {n} → `False {n} ≋ `False
  ≋-absurd : ∀ {n} {P P' e e' : Term n} → P ~ P' → e ~ e' → `absurd P e ≋ `absurd P' e'
  ≋-ℕ    : ∀ {n} → `ℕ {n} ≋ `ℕ
  ≋-zero : ∀ {n} → `zero {n} ≋ `zero
  ≋-suc  : ∀ {n} {k k' : Term n} → k ~ k' → `suc k ≋ `suc k'
  ≋-natrec : ∀ {n} {P P' z z' s s' t t' : Term n}
    → P ~ P' → z ~ z' → s ~ s' → t ~ t' → `natrec P z s t ≋ `natrec P' z' s' t'
  -- level expressions are not decomposed
  ≋-level : ∀ {n} {l l' : Lvl n} → l ~ l' → l ≋ l'

≋-reflexive : ∀ {s n} (e : Tm s n) → e ≋ e
≋-reflexive (` x)            = ≋-`
≋-reflexive (`λ[x⦂ A ] e)    = ≋-λ ~-refl ~-refl
≋-reflexive (e₁ · e₂)        = ≋-· ~-refl ~-refl
≋-reflexive (∀[x⦂ t₁ ] t₂)   = ≋-∀ ~-refl ~-refl
≋-reflexive (`Setω l)        = ≋-Setω
≋-reflexive (`Setn l)        = ≋-Setn ~-refl
≋-reflexive `Level           = ≋-Level
≋-reflexive (`lvl l)         = ≋-lvl ~-refl
≋-reflexive (`latom e)       = ≋-level ~-refl
≋-reflexive `lzero           = ≋-level ~-refl
≋-reflexive (`lsuc l)        = ≋-level ~-refl
≋-reflexive (l₁ `⊔ l₂)       = ≋-level ~-refl
≋-reflexive (∃[x⦂ t₁ ] t₂)   = ≋-∃ ~-refl ~-refl
≋-reflexive (e₁ `, e₂)       = ≋-, ~-refl ~-refl
≋-reflexive (`proj₁ e)       = ≋-proj₁ ~-refl
≋-reflexive (`proj₂ e)       = ≋-proj₂ ~-refl
≋-reflexive (e₁ `≡ e₂)       = ≋-≡ ~-refl ~-refl
≋-reflexive `refl            = ≋-`refl
≋-reflexive `tt              = ≋-`tt
≋-reflexive `Unit            = ≋-`Unit
≋-reflexive `False           = ≋-False
≋-reflexive (`absurd P e)    = ≋-absurd ~-refl ~-refl
≋-reflexive `ℕ               = ≋-ℕ
≋-reflexive `zero            = ≋-zero
≋-reflexive (`suc k)         = ≋-suc ~-refl
≋-reflexive (`natrec P z s t) = ≋-natrec ~-refl ~-refl ~-refl ~-refl
≋-reflexive (`subst t e₁ e₂) = ≋-subst ~-refl ~-refl ~-refl

≋-sym : ∀ {s n} {e e' : Tm s n} → e ≋ e' → e' ≋ e
≋-sym ≋-`             = ≋-`
≋-sym (≋-λ q p)       = ≋-λ (~-sym q) (~-sym p)
≋-sym (≋-· p q)       = ≋-· (~-sym p) (~-sym q)
≋-sym (≋-∀ p q)       = ≋-∀ (~-sym p) (~-sym q)
≋-sym ≋-Setω          = ≋-Setω
≋-sym (≋-Setn p)      = ≋-Setn (~-sym p)
≋-sym ≋-Level         = ≋-Level
≋-sym (≋-lvl p)       = ≋-lvl (~-sym p)
≋-sym (≋-∃ p q)       = ≋-∃ (~-sym p) (~-sym q)
≋-sym (≋-, p q)       = ≋-, (~-sym p) (~-sym q)
≋-sym (≋-proj₁ p)     = ≋-proj₁ (~-sym p)
≋-sym (≋-proj₂ p)     = ≋-proj₂ (~-sym p)
≋-sym (≋-≡ p q)       = ≋-≡ (~-sym p) (~-sym q)
≋-sym ≋-`refl         = ≋-`refl
≋-sym (≋-subst p q r) = ≋-subst (~-sym p) (~-sym q) (~-sym r)
≋-sym (≋-level p)     = ≋-level (~-sym p)
≋-sym ≋-`tt           = ≋-`tt
≋-sym ≋-`Unit         = ≋-`Unit
≋-sym ≋-False         = ≋-False
≋-sym (≋-absurd p q)  = ≋-absurd (~-sym p) (~-sym q)
≋-sym ≋-ℕ             = ≋-ℕ
≋-sym ≋-zero          = ≋-zero
≋-sym (≋-suc p)       = ≋-suc (~-sym p)
≋-sym (≋-natrec p q r u) = ≋-natrec (~-sym p) (~-sym q) (~-sym r) (~-sym u)

≋-trans : ∀ {s n} {e₁ e₂ e₃ : Tm s n} → e₁ ≋ e₂ → e₂ ≋ e₃ → e₁ ≋ e₃
≋-trans ≋-`               ≋-`                  = ≋-`
≋-trans (≋-λ q p)         (≋-λ q' p')          = ≋-λ (~-trans q q') (~-trans p p')
≋-trans (≋-· p q)         (≋-· p' q')          = ≋-· (~-trans p p') (~-trans q q')
≋-trans (≋-∀ p q)         (≋-∀ p' q')          = ≋-∀ (~-trans p p') (~-trans q q')
≋-trans ≋-Setω            ≋-Setω               = ≋-Setω
≋-trans (≋-Setn p)        (≋-Setn p')          = ≋-Setn (~-trans p p')
≋-trans ≋-Level           ≋-Level              = ≋-Level
≋-trans (≋-lvl p)         (≋-lvl p')           = ≋-lvl (~-trans p p')
≋-trans (≋-∃ p q)         (≋-∃ p' q')          = ≋-∃ (~-trans p p') (~-trans q q')
≋-trans (≋-, p q)         (≋-, p' q')          = ≋-, (~-trans p p') (~-trans q q')
≋-trans (≋-proj₁ p)       (≋-proj₁ p')         = ≋-proj₁ (~-trans p p')
≋-trans (≋-proj₂ p)       (≋-proj₂ p')         = ≋-proj₂ (~-trans p p')
≋-trans (≋-≡ p q)         (≋-≡ p' q')          = ≋-≡ (~-trans p p') (~-trans q q')
≋-trans ≋-`refl           ≋-`refl              = ≋-`refl
≋-trans (≋-subst p q r)   (≋-subst p' q' r')   = ≋-subst (~-trans p p') (~-trans q q') (~-trans r r')
≋-trans (≋-level p)       (≋-level p')         = ≋-level (~-trans p p')
≋-trans ≋-`tt             ≋-`tt                = ≋-`tt
≋-trans ≋-`Unit           ≋-`Unit              = ≋-`Unit
≋-trans ≋-False           ≋-False              = ≋-False
≋-trans (≋-absurd p q)    (≋-absurd p' q')     = ≋-absurd (~-trans p p') (~-trans q q')
≋-trans ≋-ℕ               ≋-ℕ                  = ≋-ℕ
≋-trans ≋-zero            ≋-zero               = ≋-zero
≋-trans (≋-suc p)         (≋-suc p')           = ≋-suc (~-trans p p')
≋-trans (≋-natrec p q r u) (≋-natrec p' q' r' u') =
  ≋-natrec (~-trans p p') (~-trans q q') (~-trans r r') (~-trans u u')

~→≋ : ∀ {s n} {e e' : Tm s n} → e ~ e' → e ≋ e'
~→≋ {e = e} ~-refl  = ≋-reflexive e
~→≋ (~-sym p)       = ≋-sym (~→≋ p)
~→≋ (~-trans p q)   = ≋-trans (~→≋ p) (~→≋ q)
~→≋ ⊔-assoc         = ≋-level ⊔-assoc
~→≋ ⊔-comm          = ≋-level ⊔-comm
~→≋ ⊔-idem          = ≋-level ⊔-idem
~→≋ ⊔-lzero         = ≋-level ⊔-lzero
~→≋ lsuc-⊔          = ≋-level lsuc-⊔
~→≋ ⊔-lsuc          = ≋-level ⊔-lsuc
~→≋ (~-λ q p)       = ≋-λ q p
~→≋ (~-· p q)       = ≋-· p q
~→≋ (~-∀ p q)       = ≋-∀ p q
~→≋ (~-Setn p)      = ≋-Setn p
~→≋ (~-lvl p)       = ≋-lvl p
~→≋ (~-latom p)     = ≋-level (~-latom p)
~→≋ (~-lsuc p)      = ≋-level (~-lsuc p)
~→≋ (~-⊔ p q)       = ≋-level (~-⊔ p q)
~→≋ (~-∃ p q)       = ≋-∃ p q
~→≋ (~-, p q)       = ≋-, p q
~→≋ (~-proj₁ p)     = ≋-proj₁ p
~→≋ (~-proj₂ p)     = ≋-proj₂ p
~→≋ (~-≡ p q)       = ≋-≡ p q
~→≋ (~-subst p q r) = ≋-subst p q r
~→≋ (~-suc p)       = ≋-suc p
~→≋ (~-natrec p q r u) = ≋-natrec p q r u
~→≋ (~-absurd p q)  = ≋-absurd p q

-- Injectivity. Different term constructors are never ~-equal: ~→≋ of such
-- an equation is an absurd pattern.

~-λ-inj : ∀ {n} {A A' : Term n} {e e' : Term (suc n)} → `λ[x⦂ A ] e ~ `λ[x⦂ A' ] e' → e ~ e'
~-λ-inj p with ~→≋ p
... | ≋-λ _ q = q

~-·-inj : ∀ {n} {e₁ e₁' e₂ e₂' : Term n} → e₁ · e₂ ~ e₁' · e₂' → e₁ ~ e₁' × e₂ ~ e₂'
~-·-inj p with ~→≋ p
... | ≋-· q r = ⟨ q , r ⟩

~-∀-inj : ∀ {n} {t₁ t₁' : Term n} {t₂ t₂'} → ∀[x⦂ t₁ ] t₂ ~ ∀[x⦂ t₁' ] t₂' → t₁ ~ t₁' × t₂ ~ t₂'
~-∀-inj p with ~→≋ p
... | ≋-∀ q r = ⟨ q , r ⟩

~-Setω-inj : ∀ {n} {l l' : ℕ} → `Setω_ {n} l ~ `Setω l' → l ≡ l'
~-Setω-inj p with ~→≋ p
... | ≋-Setω = refl

~-Setn-inj : ∀ {n} {l l' : Lvl n} → `Setn l ~ `Setn l' → l ~ l'
~-Setn-inj p with ~→≋ p
... | ≋-Setn q = q

~-lvl-inj : ∀ {n} {l l' : Lvl n} → `lvl l ~ `lvl l' → l ~ l'
~-lvl-inj p with ~→≋ p
... | ≋-lvl q = q

~-∃-inj : ∀ {n} {t₁ t₁' : Term n} {t₂ t₂'} → ∃[x⦂ t₁ ] t₂ ~ ∃[x⦂ t₁' ] t₂' → t₁ ~ t₁' × t₂ ~ t₂'
~-∃-inj p with ~→≋ p
... | ≋-∃ q r = ⟨ q , r ⟩

~-,-inj : ∀ {n} {e₁ e₁' e₂ e₂' : Term n} → (e₁ `, e₂) ~ (e₁' `, e₂') → e₁ ~ e₁' × e₂ ~ e₂'
~-,-inj p with ~→≋ p
... | ≋-, q r = ⟨ q , r ⟩

~-proj₁-inj : ∀ {n} {e e' : Term n} → `proj₁ e ~ `proj₁ e' → e ~ e'
~-proj₁-inj p with ~→≋ p
... | ≋-proj₁ q = q

~-proj₂-inj : ∀ {n} {e e' : Term n} → `proj₂ e ~ `proj₂ e' → e ~ e'
~-proj₂-inj p with ~→≋ p
... | ≋-proj₂ q = q

~-≡-inj : ∀ {n} {e₁ e₁' e₂ e₂' : Term n} → (e₁ `≡ e₂) ~ (e₁' `≡ e₂') → e₁ ~ e₁' × e₂ ~ e₂'
~-≡-inj p with ~→≋ p
... | ≋-≡ q r = ⟨ q , r ⟩

~-subst-inj : ∀ {n} {t t' : Term (suc n)} {e₁ e₁' e₂ e₂' : Term n}
  → `subst t e₁ e₂ ~ `subst t' e₁' e₂' → t ~ t' × e₁ ~ e₁' × e₂ ~ e₂'
~-subst-inj p with ~→≋ p
... | ≋-subst q r r' = ⟨ q , ⟨ r , r' ⟩ ⟩

~-suc-inj : ∀ {n} {k k' : Term n} → `suc k ~ `suc k' → k ~ k'
~-suc-inj p with ~→≋ p
... | ≋-suc q = q

~-natrec-inj : ∀ {n} {P P' z z' s s' t t' : Term n}
  → `natrec P z s t ~ `natrec P' z' s' t' → P ~ P' × z ~ z' × s ~ s' × t ~ t'
~-natrec-inj p with ~→≋ p
... | ≋-natrec a b c d = ⟨ a , ⟨ b , ⟨ c , d ⟩ ⟩ ⟩

-- Level equality is stable under renaming and substitution: the equations
-- are schematic in their level variables.

~-ren : ∀ {s m n} {e e' : Tm s m} (ρ : Ren m n) → e ~ e' → ren ρ e ~ ren ρ e'
~-ren ρ ~-refl          = ~-refl
~-ren ρ (~-sym p)       = ~-sym (~-ren ρ p)
~-ren ρ (~-trans p q)   = ~-trans (~-ren ρ p) (~-ren ρ q)
~-ren ρ ⊔-assoc         = ⊔-assoc
~-ren ρ ⊔-comm          = ⊔-comm
~-ren ρ ⊔-idem          = ⊔-idem
~-ren ρ ⊔-lzero         = ⊔-lzero
~-ren ρ lsuc-⊔          = lsuc-⊔
~-ren ρ ⊔-lsuc          = ⊔-lsuc
~-ren ρ (~-λ q p)       = ~-λ (~-ren ρ q) (~-ren (extᵣ ρ) p)
~-ren ρ (~-· p q)       = ~-· (~-ren ρ p) (~-ren ρ q)
~-ren ρ (~-∀ p q)       = ~-∀ (~-ren ρ p) (~-ren (extᵣ ρ) q)
~-ren ρ (~-Setn p)      = ~-Setn (~-ren ρ p)
~-ren ρ (~-lvl p)       = ~-lvl (~-ren ρ p)
~-ren ρ (~-latom p)     = ~-latom (~-ren ρ p)
~-ren ρ (~-lsuc p)      = ~-lsuc (~-ren ρ p)
~-ren ρ (~-⊔ p q)       = ~-⊔ (~-ren ρ p) (~-ren ρ q)
~-ren ρ (~-∃ p q)       = ~-∃ (~-ren ρ p) (~-ren (extᵣ ρ) q)
~-ren ρ (~-, p q)       = ~-, (~-ren ρ p) (~-ren ρ q)
~-ren ρ (~-proj₁ p)     = ~-proj₁ (~-ren ρ p)
~-ren ρ (~-proj₂ p)     = ~-proj₂ (~-ren ρ p)
~-ren ρ (~-≡ p q)       = ~-≡ (~-ren ρ p) (~-ren ρ q)
~-ren ρ (~-subst p q r) = ~-subst (~-ren (extᵣ ρ) p) (~-ren ρ q) (~-ren ρ r)
~-ren ρ (~-suc p)       = ~-suc (~-ren ρ p)
~-ren ρ (~-natrec p q r u) = ~-natrec (~-ren ρ p) (~-ren ρ q) (~-ren ρ r) (~-ren ρ u)
~-ren ρ (~-absurd p q) = ~-absurd (~-ren ρ p) (~-ren ρ q)

~-sub : ∀ {s m n} {e e' : Tm s m} (σ : Sub m n) → e ~ e' → sub σ e ~ sub σ e'
~-sub σ ~-refl          = ~-refl
~-sub σ (~-sym p)       = ~-sym (~-sub σ p)
~-sub σ (~-trans p q)   = ~-trans (~-sub σ p) (~-sub σ q)
~-sub σ ⊔-assoc         = ⊔-assoc
~-sub σ ⊔-comm          = ⊔-comm
~-sub σ ⊔-idem          = ⊔-idem
~-sub σ ⊔-lzero         = ⊔-lzero
~-sub σ lsuc-⊔          = lsuc-⊔
~-sub σ ⊔-lsuc          = ⊔-lsuc
~-sub σ (~-λ q p)       = ~-λ (~-sub σ q) (~-sub (extₛ σ) p)
~-sub σ (~-· p q)       = ~-· (~-sub σ p) (~-sub σ q)
~-sub σ (~-∀ p q)       = ~-∀ (~-sub σ p) (~-sub (extₛ σ) q)
~-sub σ (~-Setn p)      = ~-Setn (~-sub σ p)
~-sub σ (~-lvl p)       = ~-lvl (~-sub σ p)
~-sub σ (~-latom p)     = ~-latom (~-sub σ p)
~-sub σ (~-lsuc p)      = ~-lsuc (~-sub σ p)
~-sub σ (~-⊔ p q)       = ~-⊔ (~-sub σ p) (~-sub σ q)
~-sub σ (~-∃ p q)       = ~-∃ (~-sub σ p) (~-sub (extₛ σ) q)
~-sub σ (~-, p q)       = ~-, (~-sub σ p) (~-sub σ q)
~-sub σ (~-proj₁ p)     = ~-proj₁ (~-sub σ p)
~-sub σ (~-proj₂ p)     = ~-proj₂ (~-sub σ p)
~-sub σ (~-≡ p q)       = ~-≡ (~-sub σ p) (~-sub σ q)
~-sub σ (~-subst p q r) = ~-subst (~-sub (extₛ σ) p) (~-sub σ q) (~-sub σ r)
~-sub σ (~-suc p)       = ~-suc (~-sub σ p)
~-sub σ (~-natrec p q r u) = ~-natrec (~-sub σ p) (~-sub σ q) (~-sub σ r) (~-sub σ u)
~-sub σ (~-absurd p q) = ~-absurd (~-sub σ p) (~-sub σ q)

-- Substituting ~-equal terms

infix 4 _~σ_
_~σ_ : ∀ {m n} → Sub m n → Sub m n → Set
σ ~σ σ' = ∀ x → σ x ~ σ' x

~σ-ext : ∀ {m n} {σ σ' : Sub m n} → σ ~σ σ' → extₛ σ ~σ extₛ σ'
~σ-ext p zero    = ~-refl
~σ-ext p (suc x) = ~-ren wk (p x)

~σ-sub : ∀ {s m n} {σ σ' : Sub m n} → σ ~σ σ' → (e : Tm s m) → sub σ e ~ sub σ' e
~σ-sub p (` x)            = p x
~σ-sub p (`λ[x⦂ A ] e)    = ~-λ (~σ-sub p A) (~σ-sub (~σ-ext p) e)
~σ-sub p (e₁ · e₂)        = ~-· (~σ-sub p e₁) (~σ-sub p e₂)
~σ-sub p (∀[x⦂ t₁ ] t₂)   = ~-∀ (~σ-sub p t₁) (~σ-sub (~σ-ext p) t₂)
~σ-sub p (`Setω l)        = ~-refl
~σ-sub p (`Setn l)        = ~-Setn (~σ-sub p l)
~σ-sub p `Level           = ~-refl
~σ-sub p (`lvl l)         = ~-lvl (~σ-sub p l)
~σ-sub p (`latom e)       = ~-latom (~σ-sub p e)
~σ-sub p `lzero           = ~-refl
~σ-sub p (`lsuc l)        = ~-lsuc (~σ-sub p l)
~σ-sub p (l₁ `⊔ l₂)       = ~-⊔ (~σ-sub p l₁) (~σ-sub p l₂)
~σ-sub p (∃[x⦂ t₁ ] t₂)   = ~-∃ (~σ-sub p t₁) (~σ-sub (~σ-ext p) t₂)
~σ-sub p (e₁ `, e₂)       = ~-, (~σ-sub p e₁) (~σ-sub p e₂)
~σ-sub p (`proj₁ e)       = ~-proj₁ (~σ-sub p e)
~σ-sub p (`proj₂ e)       = ~-proj₂ (~σ-sub p e)
~σ-sub p (e₁ `≡ e₂)       = ~-≡ (~σ-sub p e₁) (~σ-sub p e₂)
~σ-sub p `refl            = ~-refl
~σ-sub p (`subst t e₁ e₂) = ~-subst (~σ-sub (~σ-ext p) t) (~σ-sub p e₁) (~σ-sub p e₂)
~σ-sub p `tt              = ~-refl
~σ-sub p `Unit            = ~-refl
~σ-sub p `False           = ~-refl
~σ-sub p (`absurd P e)    = ~-absurd (~σ-sub p P) (~σ-sub p e)
~σ-sub p `ℕ               = ~-refl
~σ-sub p `zero            = ~-refl
~σ-sub p (`suc k)         = ~-suc (~σ-sub p k)
~σ-sub p (`natrec P z s t) = ~-natrec (~σ-sub p P) (~σ-sub p z) (~σ-sub p s) (~σ-sub p t)

~-[] : ∀ {s n} {e₁ e₁' : Tm s (suc n)} {e₂ e₂' : Term n}
  → e₁ ~ e₁' → e₂ ~ e₂' → e₁ [ e₂ ] ~ e₁' [ e₂' ]
~-[] {e₁' = e₁'} p q = ~-trans (~-sub (0↦ _) p) (~σ-sub 0↦~ e₁')
  where
    0↦~ : (0↦ _) ~σ (0↦ _)
    0↦~ zero    = q
    0↦~ (suc x) = ~-refl
