module univTypes.Model.ConsistencyZF where

open import Data.Fin using (zero)
open import Relation.Nullary using (¬_)

open import univTypes.Specification
open import univTypes.Model.ZF using (ZF)
open import univTypes.Model.FromZF using (fromZF)
import univTypes.Model.Consistency as C

-- Consistency relative to ZF set theory: classical ZF with a chain of
-- Grothendieck universes along the strata (ω·2 inaccessible cardinals),
-- stated as an interface in the style of con-leche (Model/ZF). Every
-- operation the model uses is constructed from these axioms
-- (Model/FromZF).

no-False : ZF → ∀ {e : Term 0} → ¬ (∅ ⊢ e ⦂ `False)
no-False Z = C.no-False (fromZF Z)

no-0≡1 : ZF → ∀ {e : Term 0} → ¬ (∅ ⊢ e ⦂ `zero `≡ `suc `zero)
no-0≡1 Z = C.no-0≡1 (fromZF Z)

no-∀A→A : ZF → ∀ {f : Term 0} → ¬ (∅ ⊢ f ⦂ ∀[x⦂ `Set ] ` zero)
no-∀A→A Z = C.no-∀A→A (fromZF Z)
