module univTypes.Theorems where

-- The main results, in one place. The definitions are in Specification/,
-- the proofs in Metatheory/ and Decidability/.

-- Confluence of reduction, and of reduction modulo level equality.
open import univTypes.Metatheory.Confluence.Parallel public using (confluence)
open import univTypes.Metatheory.Confluence.Modulo public using (confluence-modulo)

-- Decidability of level equality.
open import univTypes.Metatheory.Levels.Decision public using (_~?_)

-- Subject reduction, progress, and values are normal forms.
open import univTypes.Metatheory.Typing.SubjectReduction public
  using (subject-reduction; subject-reductionₗ)
open import univTypes.Metatheory.Typing.Progress public
  using (progress; progressₗ; value-normal)

-- Normalisation and decidability of conversion for well-typed terms.
open import univTypes.Decidability.Fundamental public
  using (normalisation; normalisationₗ; decidable-≈; decidable-≈ₗ)

-- Strong normalisation: every reduction sequence is finite.
open import univTypes.Decidability.SN.Strong public
  using (strong-normalisation; strong-normalisationₗ)

-- Canonicity: closed terms reduce to introduction forms, closed natural
-- numbers to numerals.
open import univTypes.Decidability.Canonicity public
  using (canonicity; canonicity-ℕ; ⌜_⌝)
