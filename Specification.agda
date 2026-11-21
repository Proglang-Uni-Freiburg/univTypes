module univTypes.Specification where

-- Re-exports the whole specification. The parts live in Specification/:
--   Axioms        postulates (functional extensionality only)
--   Syntax        terms
--   Substitution  renaming, substitution, single substitution _[_]
--   Values        normal forms (values) and neutral terms
--   Reduction     one-step reduction, its reflexive-transitive closure
--   LevelEquality level equality _~_ (congruence closure of the level laws)
--   Conversion    convertibility _≈_ (reduction, then _~_)
--   Typing        contexts and the typing relation

open import univTypes.Util.Equality public

open import univTypes.Specification.Axioms public
open import univTypes.Specification.Syntax public
open import univTypes.Specification.Substitution public
open import univTypes.Specification.Values public
open import univTypes.Specification.Reduction public
open import univTypes.Specification.LevelEquality public
open import univTypes.Specification.Conversion public
open import univTypes.Specification.Typing public
