module univTypes.SubjectReduction.Specification where

-- Re-exports the whole specification. The parts live in Specification/:
--   Axioms        postulates (functional extensionality only)
--   Syntax        terms
--   Substitution  renaming, substitution, single substitution _[_]
--   Values        values and neutral terms
--   Reduction     one-step reduction, its reflexive-transitive closure
--   Conversion    convertibility _≈_
--   Typing        contexts and the typing relation

open import univTypes.Util.Equality public

open import univTypes.SubjectReduction.Specification.Axioms public
open import univTypes.SubjectReduction.Specification.Syntax public
open import univTypes.SubjectReduction.Specification.Substitution public
open import univTypes.SubjectReduction.Specification.Values public
open import univTypes.SubjectReduction.Specification.Reduction public
open import univTypes.SubjectReduction.Specification.Conversion public
open import univTypes.SubjectReduction.Specification.Typing public
