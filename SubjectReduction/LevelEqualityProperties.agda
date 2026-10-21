module univTypes.SubjectReduction.LevelEqualityProperties where

open import Data.Nat using (suc)
open import Data.Product using (_×_) renaming (_,_ to ⟨_,_⟩)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (Dec; yes; no)

open import univTypes.SubjectReduction.Specification
open import univTypes.SubjectReduction.LevelNormalForm using (nf)
open import univTypes.SubjectReduction.LevelNormalForm.Order using (_≟_)
open import univTypes.SubjectReduction.LevelNormalForm.Completeness using (complete) public
open import univTypes.SubjectReduction.LevelNormalForm.Soundness using (sound) public

-- Level equality is decided by the normaliser:
--   sound    : e ~ nf e
--   complete : e ~ e' → nf e ≡ nf e'
-- Consequences: decidability, and injectivity of all term constructors other
-- than `lsuc and `⊔. Different such constructors are never ~-equal: for
-- e ~ e' with e = ∀[x⦂ A ] B and e' = `Setn l, say, `complete` gives
-- ∀[x⦂ nf A ] nf B ≡ `Setn (nf l), which is absurd.

nf-≡→~ : ∀ {n} {e e' : Term n} → nf e ≡ nf e' → e ~ e'
nf-≡→~ {e = e} {e'} p = ~-trans (sound e) (~-trans (≡→~ p) (~-sym (sound e')))
  where
  ≡→~ : ∀ {n} {e e' : Term n} → e ≡ e' → e ~ e'
  ≡→~ refl = ~-refl

infix 4 _~?_
_~?_ : ∀ {n} (e e' : Term n) → Dec (e ~ e')
e ~? e' with nf e ≟ nf e'
... | yes p = yes (nf-≡→~ p)
... | no ¬p = no λ q → ¬p (complete q)

-- Injectivity ------------------------------------------------------------------------

private
  module ≡ where
    λ-inj : ∀ {n} {a b : Term (suc n)} → `λ a ≡ `λ b → a ≡ b
    λ-inj refl = refl

    ·-inj : ∀ {n} {a₁ a₂ b₁ b₂ : Term n} → a₁ · a₂ ≡ b₁ · b₂ → a₁ ≡ b₁ × a₂ ≡ b₂
    ·-inj refl = ⟨ refl , refl ⟩

    ∀-inj : ∀ {n} {a₁ b₁ : Term n} {a₂ b₂} → ∀[x⦂ a₁ ] a₂ ≡ ∀[x⦂ b₁ ] b₂ → a₁ ≡ b₁ × a₂ ≡ b₂
    ∀-inj refl = ⟨ refl , refl ⟩

    Setω-inj : ∀ {n} {a b : Term n} → `Setω a ≡ `Setω b → a ≡ b
    Setω-inj refl = refl

    Setn-inj : ∀ {n} {a b : Term n} → `Setn a ≡ `Setn b → a ≡ b
    Setn-inj refl = refl

    ∃-inj : ∀ {n} {a₁ b₁ : Term n} {a₂ b₂} → ∃[x⦂ a₁ ] a₂ ≡ ∃[x⦂ b₁ ] b₂ → a₁ ≡ b₁ × a₂ ≡ b₂
    ∃-inj refl = ⟨ refl , refl ⟩

    ,-inj : ∀ {n} {a₁ a₂ b₁ b₂ : Term n} → (a₁ `, a₂) ≡ (b₁ `, b₂) → a₁ ≡ b₁ × a₂ ≡ b₂
    ,-inj refl = ⟨ refl , refl ⟩

    proj₁-inj : ∀ {n} {a b : Term n} → `proj₁ a ≡ `proj₁ b → a ≡ b
    proj₁-inj refl = refl

    proj₂-inj : ∀ {n} {a b : Term n} → `proj₂ a ≡ `proj₂ b → a ≡ b
    proj₂-inj refl = refl

    ≡-inj : ∀ {n} {a₁ a₂ b₁ b₂ : Term n} → (a₁ `≡ a₂) ≡ (b₁ `≡ b₂) → a₁ ≡ b₁ × a₂ ≡ b₂
    ≡-inj refl = ⟨ refl , refl ⟩

    subst-inj : ∀ {n} {a b : Term (suc n)} {a₁ a₂ b₁ b₂ : Term n}
      → `subst a a₁ a₂ ≡ `subst b b₁ b₂ → a ≡ b × a₁ ≡ b₁ × a₂ ≡ b₂
    subst-inj refl = ⟨ refl , ⟨ refl , refl ⟩ ⟩

  both : ∀ {n m} {a b : Term n} {c d : Term m} → nf a ≡ nf b × nf c ≡ nf d → a ~ b × c ~ d
  both ⟨ p , q ⟩ = ⟨ nf-≡→~ p , nf-≡→~ q ⟩

~-λ-inj : ∀ {n} {e e' : Term (suc n)} → `λ e ~ `λ e' → e ~ e'
~-λ-inj p = nf-≡→~ (≡.λ-inj (complete p))

~-·-inj : ∀ {n} {e₁ e₁' e₂ e₂' : Term n} → e₁ · e₂ ~ e₁' · e₂' → e₁ ~ e₁' × e₂ ~ e₂'
~-·-inj p = both (≡.·-inj (complete p))

~-∀-inj : ∀ {n} {t₁ t₁' : Term n} {t₂ t₂'} → ∀[x⦂ t₁ ] t₂ ~ ∀[x⦂ t₁' ] t₂' → t₁ ~ t₁' × t₂ ~ t₂'
~-∀-inj p = both (≡.∀-inj (complete p))

~-Setω-inj : ∀ {n} {l l' : Term n} → `Setω l ~ `Setω l' → l ~ l'
~-Setω-inj p = nf-≡→~ (≡.Setω-inj (complete p))

~-Setn-inj : ∀ {n} {l l' : Term n} → `Setn l ~ `Setn l' → l ~ l'
~-Setn-inj p = nf-≡→~ (≡.Setn-inj (complete p))

~-∃-inj : ∀ {n} {t₁ t₁' : Term n} {t₂ t₂'} → ∃[x⦂ t₁ ] t₂ ~ ∃[x⦂ t₁' ] t₂' → t₁ ~ t₁' × t₂ ~ t₂'
~-∃-inj p = both (≡.∃-inj (complete p))

~-,-inj : ∀ {n} {e₁ e₁' e₂ e₂' : Term n} → (e₁ `, e₂) ~ (e₁' `, e₂') → e₁ ~ e₁' × e₂ ~ e₂'
~-,-inj p = both (≡.,-inj (complete p))

~-proj₁-inj : ∀ {n} {e e' : Term n} → `proj₁ e ~ `proj₁ e' → e ~ e'
~-proj₁-inj p = nf-≡→~ (≡.proj₁-inj (complete p))

~-proj₂-inj : ∀ {n} {e e' : Term n} → `proj₂ e ~ `proj₂ e' → e ~ e'
~-proj₂-inj p = nf-≡→~ (≡.proj₂-inj (complete p))

~-≡-inj : ∀ {n} {e₁ e₁' e₂ e₂' : Term n} → (e₁ `≡ e₂) ~ (e₁' `≡ e₂') → e₁ ~ e₁' × e₂ ~ e₂'
~-≡-inj p = both (≡.≡-inj (complete p))

~-subst-inj : ∀ {n} {t t' : Term (suc n)} {e₁ e₁' e₂ e₂' : Term n}
  → `subst t e₁ e₂ ~ `subst t' e₁' e₂' → t ~ t' × e₁ ~ e₁' × e₂ ~ e₂'
~-subst-inj p with ≡.subst-inj (complete p)
... | ⟨ q , r ⟩ = ⟨ nf-≡→~ q , both r ⟩
