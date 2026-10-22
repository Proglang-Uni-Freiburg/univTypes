module univTypes.Tests.LevelEquality where

-- Examples for level equality _~_ and conversion _≈_ modulo level equality.

open import Relation.Binary.PropositionalEquality using (refl)
open import univTypes.Util.Fin using (zero)
open import univTypes.SubjectReduction.Specification

~→≈ : ∀ {s n} {e e' : Tm s n} → e ~ e' → e ≈ e'
~→≈ p = mk-≈ _ (↪~*-step (↪~-~ p) ↪~*-refl) ↪~*-refl

-- lzero ⊔ lzero ≈ lzero   (was impossible with the old conversion)
⊔-zero : ∀ {n} → (`lzero `⊔ `lzero) ≈ `lzero {n}
⊔-zero = ~→≈ ⊔-idem

-- derived law: l ⊔ lsuc (lsuc l) ~ lsuc (lsuc l)
⊔-lsuc² : ∀ {n} {l : Lvl n} → l `⊔ `lsuc (`lsuc l) ~ `lsuc (`lsuc l)
⊔-lsuc² {l = l} =
  ~-trans (~-⊔ ~-refl (~-sym ⊔-lsuc))          -- l ⊔ (lsuc l ⊔ lsuc lsuc l)
  (~-trans (~-sym ⊔-assoc)                       -- (l ⊔ lsuc l) ⊔ lsuc lsuc l
  (~-trans (~-⊔ ⊔-lsuc ~-refl)                   -- lsuc l ⊔ lsuc lsuc l
  ⊔-lsuc))

-- the type of ∀ (A : Set) → A can be stated without the ⊔
poly-type : ∅ ⊢ ∀[x⦂ `Set ] (` zero) ⦂ `Setn (`lsuc `lzero)
poly-type = ⊢-≈ (~→≈ (~-Setn ⊔-lzero))
                (⊢-∀ (⊢-Setn ⊢-lzero) (⊢-` zero refl))

-- conversion combines reduction and level equality, in any order
mixed : ∀ {n} → `latom (`proj₁ (`lvl (`lsuc `lzero `⊔ `lzero) `, `Level)) ≈ `lsuc (`lzero {n})
mixed = mk-≈ _ (↪~*-step (↪~-↪ (ξ-latom β-proj₁))
               (↪~*-step (↪~-↪ β-latom)
               (↪~*-step (↪~-~ ⊔-lzero) ↪~*-refl)))
               ↪~*-refl

-- a level variable, used as a level
level-var : ∀ {n} → `Setn (`latom (` zero) `⊔ `latom (` zero)) ≈ `Setn (`latom (` zero {n}))
level-var = ~→≈ (~-Setn ⊔-idem)
