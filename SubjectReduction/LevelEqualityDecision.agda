module univTypes.SubjectReduction.LevelEqualityDecision where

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

nf-≡→~ : ∀ {s n} {e e' : Tm s n} → nf e ≡ nf e' → e ~ e'
nf-≡→~ {e = e} {e'} p = ~-trans (sound e) (~-trans (≡→~ p) (~-sym (sound e')))
  where
  ≡→~ : ∀ {s n} {e e' : Tm s n} → e ≡ e' → e ~ e'
  ≡→~ refl = ~-refl

infix 4 _~?_
_~?_ : ∀ {s n} (e e' : Tm s n) → Dec (e ~ e')
e ~? e' with nf e ≟ nf e'
... | yes p = yes (nf-≡→~ p)
... | no ¬p = no λ q → ¬p (complete q)
