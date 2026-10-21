module univTypes.SubjectReduction.Specification.Conversion where

open import univTypes.SubjectReduction.Specification.Syntax
open import univTypes.SubjectReduction.Specification.Reduction

-- Two terms are convertible iff they reduce to a common term.

infix 4 _≈_
record _≈_ {n} (e₁ e₂ : Term n) : Set where
  constructor mk-≈
  field
    e-common     : Term n
    e₁↪*e-common : e₁ ↪* e-common
    e₂↪*e-common : e₂ ↪* e-common

open _≈_ public
