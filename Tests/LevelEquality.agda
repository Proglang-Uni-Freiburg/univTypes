module univTypes.Tests.LevelEquality where

-- Examples for level equality _~_ and conversion _≈_ modulo level equality.

open import Relation.Binary.PropositionalEquality using (refl)
open import univTypes.Util.Fin using (zero)
open import univTypes.SubjectReduction.Specification

-- lzero ⊔ lzero ≈ lzero   (was impossible with the old conversion)
⊔-zero : ∀ {n} → (`lzero `⊔ `lzero) ≈ `lzero {n}
⊔-zero = mk-≈ ↪*-refl ↪*-refl ⊔-idem

-- derived law: l ⊔ lsuc (lsuc l) ~ lsuc (lsuc l)
⊔-lsuc² : ∀ {n} {l : Term n} → l `⊔ `lsuc (`lsuc l) ~ `lsuc (`lsuc l)
⊔-lsuc² {l = l} =
  ~-trans (~-⊔ ~-refl (~-sym ⊔-lsuc))          -- l ⊔ (lsuc l ⊔ lsuc lsuc l)
  (~-trans (~-sym ⊔-assoc)                       -- (l ⊔ lsuc l) ⊔ lsuc lsuc l
  (~-trans (~-⊔ ⊔-lsuc ~-refl)                   -- lsuc l ⊔ lsuc lsuc l
  ⊔-lsuc))

-- the type of ∀ (A : Set) → A can be stated without the ⊔
poly-type : ∅ ⊢ ∀[x⦂ `Set ] (` zero) ⦂ `Setn (`lsuc `lzero)
poly-type = ⊢-≈ (mk-≈ ↪*-refl ↪*-refl (~-Setn ⊔-lzero))
                (⊢-∀ (⊢-Setn ⊢-lzero) (⊢-` zero refl))

-- conversion combines reduction and level equality
mixed : ∀ {n} → `proj₁ (`lsuc `lzero `⊔ `lzero `, `Level) ≈ `lsuc (`lzero {n})
mixed = mk-≈ (↪*-step β-proj₁ ↪*-refl) ↪*-refl ⊔-lzero
