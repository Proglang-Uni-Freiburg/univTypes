module univTypes.SubjectReduction.Specification.Conversion where

open import univTypes.SubjectReduction.Specification.Syntax
open import univTypes.SubjectReduction.Specification.Reduction
open import univTypes.SubjectReduction.Specification.LevelEquality

-- Two terms are convertible iff they reduce to terms that are equal up to
-- level equality.

infix 4 _≈_
record _≈_ {n} (e₁ e₂ : Term n) : Set where
  constructor mk-≈
  field
    {u₁ u₂} : Term n
    e₁↪*u₁  : e₁ ↪* u₁
    e₂↪*u₂  : e₂ ↪* u₂
    u₁~u₂   : u₁ ~ u₂

open _≈_ public
