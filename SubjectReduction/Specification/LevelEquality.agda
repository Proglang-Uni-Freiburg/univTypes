module univTypes.SubjectReduction.Specification.LevelEquality where

open import Data.Nat using (suc)

open import univTypes.SubjectReduction.Specification.Syntax

infix 4 _~_

-- Level equality, lifted to whole terms: the congruence closure of the
-- equations of a join-semilattice with least element `lzero and an
-- inflationary endomorphism `lsuc that distributes over `⊔.
--
-- This is the specification; the level normaliser has to be proven sound
-- and complete with respect to it.

data _~_ : ∀ {n} → Term n → Term n → Set where

  -- Equivalence

  ~-refl : ∀ {n} {e : Term n}
    → e ~ e

  ~-sym : ∀ {n} {e₁ e₂ : Term n}
    → e₁ ~ e₂
    → e₂ ~ e₁

  ~-trans : ∀ {n} {e₁ e₂ e₃ : Term n}
    → e₁ ~ e₂
    → e₂ ~ e₃
    → e₁ ~ e₃

  -- Level equations

  ⊔-assoc : ∀ {n} {l₁ l₂ l₃ : Term n}
    → (l₁ `⊔ l₂) `⊔ l₃ ~ l₁ `⊔ (l₂ `⊔ l₃)

  ⊔-comm : ∀ {n} {l₁ l₂ : Term n}
    → l₁ `⊔ l₂ ~ l₂ `⊔ l₁

  ⊔-idem : ∀ {n} {l : Term n}
    → l `⊔ l ~ l

  ⊔-lzero : ∀ {n} {l : Term n}
    → l `⊔ `lzero ~ l

  lsuc-⊔ : ∀ {n} {l₁ l₂ : Term n}
    → `lsuc (l₁ `⊔ l₂) ~ `lsuc l₁ `⊔ `lsuc l₂

  ⊔-lsuc : ∀ {n} {l : Term n}
    → l `⊔ `lsuc l ~ `lsuc l

  -- Congruence (variables, `Level, `lzero and `refl are covered by ~-refl)

  ~-λ : ∀ {n} {e e' : Term (suc n)}
    → e ~ e'
    → `λ e ~ `λ e'

  ~-· : ∀ {n} {e₁ e₁' e₂ e₂' : Term n}
    → e₁ ~ e₁'
    → e₂ ~ e₂'
    → e₁ · e₂ ~ e₁' · e₂'

  ~-∀ : ∀ {n} {t₁ t₁' : Term n} {t₂ t₂' : Term (suc n)}
    → t₁ ~ t₁'
    → t₂ ~ t₂'
    → ∀[x⦂ t₁ ] t₂ ~ ∀[x⦂ t₁' ] t₂'

  ~-Setω : ∀ {n} {l l' : Term n}
    → l ~ l'
    → `Setω l ~ `Setω l'

  ~-Setn : ∀ {n} {l l' : Term n}
    → l ~ l'
    → `Setn l ~ `Setn l'

  ~-lsuc : ∀ {n} {l l' : Term n}
    → l ~ l'
    → `lsuc l ~ `lsuc l'

  ~-⊔ : ∀ {n} {l₁ l₁' l₂ l₂' : Term n}
    → l₁ ~ l₁'
    → l₂ ~ l₂'
    → l₁ `⊔ l₂ ~ l₁' `⊔ l₂'

  ~-∃ : ∀ {n} {t₁ t₁' : Term n} {t₂ t₂' : Term (suc n)}
    → t₁ ~ t₁'
    → t₂ ~ t₂'
    → ∃[x⦂ t₁ ] t₂ ~ ∃[x⦂ t₁' ] t₂'

  ~-, : ∀ {n} {e₁ e₁' e₂ e₂' : Term n}
    → e₁ ~ e₁'
    → e₂ ~ e₂'
    → (e₁ `, e₂) ~ (e₁' `, e₂')

  ~-proj₁ : ∀ {n} {e e' : Term n}
    → e ~ e'
    → `proj₁ e ~ `proj₁ e'

  ~-proj₂ : ∀ {n} {e e' : Term n}
    → e ~ e'
    → `proj₂ e ~ `proj₂ e'

  ~-≡ : ∀ {n} {e₁ e₁' e₂ e₂' : Term n}
    → e₁ ~ e₁'
    → e₂ ~ e₂'
    → (e₁ `≡ e₂) ~ (e₁' `≡ e₂')

  ~-subst : ∀ {n} {t t' : Term (suc n)} {e₁ e₁' e₂ e₂' : Term n}
    → t ~ t'
    → e₁ ~ e₁'
    → e₂ ~ e₂'
    → `subst t e₁ e₂ ~ `subst t' e₁' e₂'
