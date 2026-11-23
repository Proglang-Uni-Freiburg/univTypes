module univTypes.Everything where

-- Imports every module of the project, so that typechecking this file
-- typechecks everything. CI checks that this list is complete.

import univTypes.Algorithmic.Checker
import univTypes.Algorithmic.Conversion
import univTypes.Algorithmic.Sorts
import univTypes.Algorithmic.Strengthening
import univTypes.Decidability.Canonicity
import univTypes.Decidability.Decision
import univTypes.Decidability.Fundamental
import univTypes.Decidability.LogRel.Core
import univTypes.Decidability.LogRel.LevelValue
import univTypes.Decidability.LogRel.Lift
import univTypes.Decidability.LogRel.Universes
import univTypes.Decidability.NormalForms
import univTypes.Decidability.SN.Inductive
import univTypes.Decidability.SN.Properties
import univTypes.Decidability.SN.Strong
import univTypes.Decidability.Statement
import univTypes.Examples.Issue
import univTypes.Metatheory.Confluence.Conversion
import univTypes.Metatheory.Confluence.Modulo
import univTypes.Metatheory.Confluence.Parallel
import univTypes.Metatheory.Levels.Decision
import univTypes.Metatheory.Levels.Equality
import univTypes.Metatheory.Levels.NormalForm
import univTypes.Metatheory.Levels.NormalForm.Completeness
import univTypes.Metatheory.Levels.NormalForm.Merge
import univTypes.Metatheory.Levels.NormalForm.Order
import univTypes.Metatheory.Levels.NormalForm.Soundness
import univTypes.Metatheory.Substitution
import univTypes.Metatheory.Typing.Inversion
import univTypes.Metatheory.Typing.Progress
import univTypes.Metatheory.Typing.SubjectReduction
import univTypes.Metatheory.Typing.Substitution
import univTypes.Model.Consistency
import univTypes.Model.Conversion
import univTypes.Model.Interpretation
import univTypes.Model.SetTheory
import univTypes.Model.Soundness
import univTypes.Specification
import univTypes.Specification.Axioms
import univTypes.Specification.Conversion
import univTypes.Specification.LevelEquality
import univTypes.Specification.Reduction
import univTypes.Specification.Substitution
import univTypes.Specification.Syntax
import univTypes.Specification.Typing
import univTypes.Specification.Values
import univTypes.Tests.Algorithmic
import univTypes.Tests.LevelEquality
import univTypes.Tests.LevelNormalForm
import univTypes.Tests.Nat
import univTypes.Tests.Typing
import univTypes.Theorems
import univTypes.Util.Equality
