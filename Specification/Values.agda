module univTypes.Specification.Values where

open import Data.Nat using (suc)

open import Data.Fin using (Fin)
open import univTypes.Specification.Syntax

mutual
  data Value : ∀ {s n} → Tm s n → Set where
    val-λ : ∀ {n} {A : Term n} {e : Term (suc n)}
      → Value A
      → Value e
        ------------
      → Value (`λ[x⦂ A ] e)
    val-∀ : ∀ {n} {e₁ : Term n} {e₂ : Term (suc n)}
      → Value e₁
      → Value e₂
        --------------------
      → Value (∀[x⦂ e₁ ] e₂)
    val-Setω : ∀ {n l}
      → Value {n = n} (`Setω l)
    val-Setn : ∀ {n l}
      → Value l
      → Value {n = n} (`Setn l)

    val-Level : ∀ {n}
      → Value {n = n} `Level

    val-lvl : ∀ {n} {l : Lvl n}
      → Value l
      → Value (`lvl l)

    -- `latom e is a value if e is stuck; `latom (`lvl l) reduces to l.
    val-latom : ∀ {n} {e : Term n}
      → Neutral e
      → Value (`latom e)

    val-lzero : ∀ {n}
      → Value {n = n} (`lzero)

    val-lsuc : ∀ {n l}
      → Value l
      → Value {n = n} (`lsuc l)

    -- _⊔_ does not reduce; level equality is handled by conversion.
    val-⊔ : ∀ {n} {l₁ l₂ : Lvl n}
      → Value l₁
      → Value l₂
        -----------------
      → Value (l₁ `⊔ l₂)

    val-neu : ∀ {n} {e : Term n}
      → Neutral e
        ---------
      → Value e
    val-∃ : ∀ {n} {e₁ : Term n} {e₂ : Term (suc n)}
      → Value e₁
      → Value e₂
        --------------------
      → Value (∃[x⦂ e₁ ] e₂)
    val-, : ∀ {n} {e₁ e₂ : Term n}
      → Value e₁
      → Value e₂
        ---------
      → Value (e₁ `, e₂)
    val-≡ : ∀ {n} {e₁ : Term n} {e₂ : Term n}
      → Value e₁
      → Value e₂
        --------------------
      → Value (e₁ `≡ e₂)
    val-refl : ∀ {n}
      → Value {n = n} `refl

    val-tt : ∀ {n}
      → Value {n = n} `tt

    val-Unit : ∀ {n}
      → Value {n = n} `Unit

    val-False : ∀ {n}
      → Value {n = n} `False

    val-zero : ∀ {n}
      → Value {n = n} `zero

    val-suc : ∀ {n} {k : Term n}
      → Value {n = n} k
      → Value {n = n} (`suc k)

    val-ℕ : ∀ {n}
      → Value {n = n} `ℕ

  data Neutral : ∀ {n} → Term n → Set where
    neu-` : ∀ {n} {x : Fin n}
      → Neutral (` x)
    neu-· : ∀ {n} {e₁ e₂ : Term n}
      → Neutral e₁
      → Value e₂
        -----------------
      → Neutral (e₁ · e₂)
    neu-proj₁ : ∀ {n} {e : Term n}
      → Neutral e
        -----------------
      → Neutral (`proj₁ e)
    neu-proj₂ : ∀ {n} {e : Term n}
      → Neutral e
        -----------------
      → Neutral (`proj₂ e)
    neu-subst : ∀ {n} {t : Term (suc n)} {e₁ e₂ : Term n}
      → Value t
      → Neutral e₁
      → Value e₂
        ------------------------
      → Neutral (`subst t e₁ e₂)

    neu-natrec : ∀ {n} {P z s t : Term n}
      → Value P → Value z → Value s → Neutral t
      → Neutral (`natrec P z s t)

    neu-absurd : ∀ {n} {P e : Term n}
      → Value P → Neutral e
      → Neutral (`absurd P e)
