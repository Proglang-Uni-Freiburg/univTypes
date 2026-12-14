module univTypes.Algorithmic.Sorts where

open import Data.Nat using (ℕ; zero; suc)
open import Data.Fin using (Fin; zero; suc)
open import Data.Product using (Σ; _×_; ∃-syntax) renaming (_,_ to ⟨_,_⟩)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import univTypes.Specification
open import univTypes.Metatheory.Typing.Substitution using (⊢ren; ⊢renₗ; ⊢wk; ⊢sub; ⊢subₗ; ⊢sub₁)
open import univTypes.Normalisation.Statement using (⊢_; ⊢∅; ⊢,)

-- Sorts of types, as the checker tracks them: a type lives in some Set l
-- (small) or in some Setω k (large). Generation lemmas read the sorts of
-- the parts of a type former off its typing derivation.

data TySort {n} (Γ : Context n) (T : Term n) : Set where
  small : (l : Lvl n) → Γ ⊢ T ⦂ `Setn l → TySort Γ T
  large : (k : ℕ) → Γ ⊢ T ⦂ `Setω k → TySort Γ T

-- Every sort lifts to some Setω.
toω : ∀ {n} {Γ : Context n} {T : Term n} → TySort Γ T → Σ ℕ λ k → Γ ⊢ T ⦂ `Setω k
toω (small l d) = ⟨ 0 , ⊢-Set<Setω d ⟩
toω (large k d) = ⟨ k , d ⟩

-- Weakening and substitution.
wkSort : ∀ {n} {Γ : Context n} {A T : Term n} → TySort Γ T → TySort (Γ , A) (ren wk T)
wkSort {Γ = Γ} {A} (small l d) = small (ren wk l) (⊢ren (⊢wk {Γ = Γ} {t = A}) d)
wkSort {Γ = Γ} {A} (large k d) = large k (⊢ren (⊢wk {Γ = Γ} {t = A}) d)

subSort : ∀ {n} {Γ : Context n} {A a : Term n} {B : Term (suc n)}
  → TySort (Γ , A) B → Γ ⊢ a ⦂ A → TySort Γ (B [ a ])
subSort (small l d) ⊢a = small (l [ _ ]) (⊢sub (⊢sub₁ ⊢a) d)
subSort (large k d) ⊢a = large k (⊢sub (⊢sub₁ ⊢a) d)

-- Contexts whose entries have sorts; they are well formed.
data ⊢ᵃ_ : ∀ {n} → Context n → Set where
  ∅ᵃ  : ⊢ᵃ ∅
  _,ᵃ_ : ∀ {n} {Γ : Context n} {A : Term n} → ⊢ᵃ Γ → TySort Γ A → ⊢ᵃ (Γ , A)

forget : ∀ {n} {Γ : Context n} → ⊢ᵃ Γ → ⊢ Γ
forget ∅ᵃ          = ⊢∅
forget (wf ,ᵃ sA) with toω sA
... | ⟨ k , d ⟩ = ⊢, (forget wf) d

lookupSort : ∀ {n} {Γ : Context n} → ⊢ᵃ Γ → (x : Fin n) → TySort Γ (lookup Γ x)
lookupSort (wf ,ᵃ sA) zero    = wkSort sA
lookupSort (wf ,ᵃ sA) (suc x) = wkSort (lookupSort wf x)

-- Generation lemmas -------------------------------------------------------------------------

invert-Setn : ∀ {n} {Γ : Context n} {l : Lvl n} {U : Term n} → Γ ⊢ `Setn l ⦂ U → Γ ⊢ₗ l
invert-Setn (⊢-Setn dl)     = dl
invert-Setn (⊢-≈ _ d)       = invert-Setn d
invert-Setn (⊢-Set<Setω d)  = invert-Setn d

invert-∀ : ∀ {n} {Γ : Context n} {A : Term n} {B : Term (suc n)} {U : Term n}
  → Γ ⊢ ∀[x⦂ A ] B ⦂ U → TySort Γ A × TySort (Γ , A) B
invert-∀ (⊢-∀ d₁ d₂ _)    = ⟨ small _ d₁ , small _ d₂ ⟩
invert-∀ (⊢-∀ω d₁ d₂)     = ⟨ large _ d₁ , large _ d₂ ⟩
invert-∀ (⊢-∀-dep d₁ d₂)  = ⟨ large _ d₁ , small _ d₂ ⟩
invert-∀ (⊢-≈ _ d)        = invert-∀ d
invert-∀ (⊢-Set<Setω d)   = invert-∀ d

invert-∃ : ∀ {n} {Γ : Context n} {A : Term n} {B : Term (suc n)} {U : Term n}
  → Γ ⊢ ∃[x⦂ A ] B ⦂ U → TySort Γ A × TySort (Γ , A) B
invert-∃ (⊢-∃ d₁ d₂ _)    = ⟨ small _ d₁ , small _ d₂ ⟩
invert-∃ (⊢-∃ω d₁ d₂)     = ⟨ large _ d₁ , large _ d₂ ⟩
invert-∃ (⊢-∃-dep d₁ d₂)  = ⟨ large _ d₁ , small _ d₂ ⟩
invert-∃ (⊢-≈ _ d)        = invert-∃ d
invert-∃ (⊢-Set<Setω d)   = invert-∃ d

invert-≡ : ∀ {n} {Γ : Context n} {a b U : Term n}
  → Γ ⊢ a `≡ b ⦂ U → Σ (Term n) λ t → Σ (Lvl n) λ l → Γ ⊢ t ⦂ `Setn l × Γ ⊢ a ⦂ t × Γ ⊢ b ⦂ t
invert-≡ (⊢-≡ dt d₁ d₂)  = ⟨ _ , ⟨ _ , ⟨ dt , ⟨ d₁ , d₂ ⟩ ⟩ ⟩ ⟩
invert-≡ (⊢-≈ _ d)       = invert-≡ d
invert-≡ (⊢-Set<Setω d)  = invert-≡ d
