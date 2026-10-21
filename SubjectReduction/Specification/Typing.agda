module univTypes.SubjectReduction.Specification.Typing where

open import Data.Nat using (ℕ; zero; suc)
open import Relation.Binary.PropositionalEquality using (_≡_)

open import univTypes.Util.Fin using (Fin; zero; suc)
open import univTypes.SubjectReduction.Specification.Syntax
open import univTypes.SubjectReduction.Specification.Substitution
open import univTypes.SubjectReduction.Specification.Conversion

infix  4 _⊢_⦂_
infixl 5 _,_

data Context : ℕ → Set where
  ∅   : Context zero
  _,_ : ∀ {n} → Context n → Term n → Context (suc n)

lookup : ∀ {n} → Context n → Fin n → Term n
lookup (Γ , e) zero    = ren wk e
lookup (Γ , e) (suc x) = ren wk (lookup Γ x)

data _⊢_⦂_ : ∀ {n} → Context n → Term n → Term n → Set where

  ⊢-` : ∀ {n t} {Γ : Context n} (x : Fin n)
    → lookup Γ x ≡ t
      --------------
    → Γ ⊢ ` x ⦂ t

  -- Every type is in some Setω l (small types via ⊢-Set≤Setω).
  ⊢-λ : ∀ {n} {Γ : Context n} {e : Term (suc n)} {t₁ l : Term n} {t₂ : Term (suc n)}
    → Γ ⊢ t₁ ⦂ `Setω l
    → Γ , t₁ ⊢ e ⦂ t₂
      -----------------------
    → Γ ⊢ `λ e ⦂ ∀[x⦂ t₁ ] t₂

  ⊢-· : ∀ {n} {Γ : Context n} {e₁ e₂ : Term n} {t₁ : Term n} {t₂ : Term (suc n)}
    → Γ ⊢ e₁ ⦂ ∀[x⦂ t₁ ] t₂
    → Γ ⊢ e₂ ⦂ t₁ 
      -----------------------
    → Γ ⊢ e₁ · e₂ ⦂ t₂ [ e₂ ]

  -- The codomain level is a weakened outer level, so it cannot mention x.
  ⊢-∀ : ∀ {n} {Γ : Context n} {t₁ l₁ l₂ : Term n} {t₂ : Term (suc n)}
    → Γ ⊢ t₁ ⦂ `Setn l₁
    → Γ , t₁ ⊢ t₂ ⦂ `Setn (ren wk l₂)
      ------------------------------------
    → Γ ⊢ ∀[x⦂ t₁ ] t₂ ⦂ `Setn (l₁ `⊔ l₂)

  ⊢-∀ω : ∀ {n} {Γ : Context n} {t₁ l₁ l₂ : Term n} {t₂ : Term (suc n)}
    → Γ ⊢ t₁ ⦂ `Setω l₁
    → Γ , t₁ ⊢ t₂ ⦂ `Setω (ren wk l₂)
      ------------------------------------
    → Γ ⊢ ∀[x⦂ t₁ ] t₂ ⦂ `Setω (l₁ `⊔ l₂)

  -- The codomain level may mention x (e.g. ∀ l → Set l). Overlaps with
  -- ⊢-∀ when it does not, which is harmless because of ⊢-Set≤Setω.
  ⊢-∀-dep : ∀ {n} {Γ : Context n} {t₁ l₁ : Term n} {t₂ l₂ : Term (suc n)}
    → Γ ⊢ t₁ ⦂ `Setω l₁
    → Γ , t₁ ⊢ t₂ ⦂ `Setn l₂
      ------------------------------
    → Γ ⊢ ∀[x⦂ t₁ ] t₂ ⦂ `Setω l₁

  ⊢-≈ : ∀ {n} {Γ : Context n} {e : Term n} {t t' : Term n}
    → t ≈ t'
    → Γ ⊢ e ⦂ t
    ------------
    → Γ ⊢ e ⦂ t'

  -- ∃ mirrors ∀: ⊢-∃, ⊢-∃ω and ⊢-∃-dep.
  ⊢-∃ : ∀ {n} {Γ : Context n} {t₁ l₁ l₂ : Term n} {t₂ : Term (suc n)}
    → Γ ⊢ t₁ ⦂ `Setn l₁
    → Γ , t₁ ⊢ t₂ ⦂ `Setn (ren wk l₂)
      ------------------------------------
    → Γ ⊢ ∃[x⦂ t₁ ] t₂ ⦂ `Setn (l₁ `⊔ l₂)

  ⊢-∃ω : ∀ {n} {Γ : Context n} {t₁ l₁ l₂ : Term n} {t₂ : Term (suc n)}
    → Γ ⊢ t₁ ⦂ `Setω l₁
    → Γ , t₁ ⊢ t₂ ⦂ `Setω (ren wk l₂)
      ------------------------------------
    → Γ ⊢ ∃[x⦂ t₁ ] t₂ ⦂ `Setω (l₁ `⊔ l₂)

  ⊢-∃-dep : ∀ {n} {Γ : Context n} {t₁ l₁ : Term n} {t₂ l₂ : Term (suc n)}
    → Γ ⊢ t₁ ⦂ `Setω l₁
    → Γ , t₁ ⊢ t₂ ⦂ `Setn l₂
      ------------------------------
    → Γ ⊢ ∃[x⦂ t₁ ] t₂ ⦂ `Setω l₁

  ⊢-, : ∀ {n} {Γ : Context n} {e₁ e₂ : Term n} {t₁ : Term n} {t₂ : Term (suc n)}
    → Γ ⊢ e₁ ⦂ t₁
    → Γ ⊢ e₂ ⦂ t₂ [ e₁ ]
      -----------------------
    → Γ ⊢ (e₁ `, e₂) ⦂ ∃[x⦂ t₁ ] t₂

  ⊢-proj₁ : ∀ {n} {Γ : Context n} {e : Term n} {t₁ : Term n} {t₂ : Term (suc n)}
    → Γ ⊢ e ⦂ ∃[x⦂ t₁ ] t₂
    → Γ ⊢ `proj₁ e ⦂ t₁

  ⊢-proj₂ : ∀ {n} {Γ : Context n} {e : Term n} {t₁ : Term n} {t₂ : Term (suc n)}
    → Γ ⊢ e ⦂ ∃[x⦂ t₁ ] t₂
    → Γ ⊢ `proj₂ e ⦂ t₂ [ `proj₁ e ]

  ⊢-≡ : ∀ {n} {Γ : Context n} {e₁ e₂ t l : Term n}
    → Γ ⊢ t ⦂ `Setn l
    → Γ ⊢ e₁ ⦂ t
    → Γ ⊢ e₂ ⦂ t
      ----------------------------
    → Γ ⊢ (e₁ `≡ e₂) ⦂ `Setn l

  ⊢-refl : ∀ {n} {Γ : Context n} {e t : Term n}
    → Γ ⊢ e ⦂ t
      ------------------
    → Γ ⊢ `refl ⦂ e `≡ e

  ⊢-subst : ∀ {n} {Γ : Context n} {e₁ e₂ u₁ u₂ l : Term n} {t' : Term n} {t : Term (suc n)}
    → Γ , t' ⊢ t ⦂ `Setn (ren wk l)
    → Γ ⊢ u₁ ⦂ t'
    → Γ ⊢ u₂ ⦂ t'
    → Γ ⊢ e₁ ⦂ (u₁ `≡ u₂)
    → Γ ⊢ e₂ ⦂ t [ u₁ ]
      ------------------------------
    → Γ ⊢ `subst t e₁ e₂ ⦂ t [ u₂ ]


-- Extension
  ⊢-Setn : ∀ {n} {Γ : Context n} {l}
    → Γ ⊢ l ⦂ `Level
    → Γ ⊢ `Setn l ⦂ (`Setn (`lsuc l))

  ⊢-Setω : ∀ {n} {Γ : Context n} {l}
    → Γ ⊢ l ⦂ `Level
    → Γ ⊢ `Setω l ⦂ (`Setω (`lsuc l))

  ⊢-lzero : ∀ {n} {Γ : Context n}
    → Γ ⊢ `lzero  ⦂ `Level

  ⊢-lsuc : ∀ {n} {Γ : Context n} {l}
    → Γ ⊢ l  ⦂ `Level
    → Γ ⊢ `lsuc l  ⦂ `Level

  ⊢-⊔ : ∀ {n} {Γ : Context n} {l₁ l₂}
    → Γ ⊢ l₁  ⦂ `Level
    → Γ ⊢ l₂  ⦂ `Level
    → Γ ⊢ (l₁ `⊔ l₂)  ⦂ `Level

  ⊢-Level : ∀ {n} {Γ : Context n}
    → Γ ⊢ `Level ⦂ `Set

-- Cumulativity
  ⊢-Set≤Setω : ∀ {n} {Γ : Context n} {A l : Term n}
    → Γ ⊢ A ⦂ `Setn l
      -------------------
    → Γ ⊢ A ⦂ `Setω `lzero

  ⊢-Setω≤ : ∀ {n} {Γ : Context n} {A l : Term n}
    → Γ ⊢ A ⦂ `Setω l
      ----------------------
    → Γ ⊢ A ⦂ `Setω (`lsuc l)
