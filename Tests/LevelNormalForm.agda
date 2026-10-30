module univTypes.Tests.LevelNormalForm where

-- Tests for the level normaliser nf, by computation: both sides of each level
-- equation get the same normal form, and normal forms have the canonical shape.

open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Data.Fin using (zero; suc)
open import univTypes.SubjectReduction.Specification hiding (_,_)
open import univTypes.SubjectReduction.LevelNormalForm

-- three level variables (term variables used as levels)
x y z : Lvl 3
x = `latom (` zero)
y = `latom (` suc zero)
z = `latom (` suc (suc zero))

-- The six equations, with variables and with compound levels
assoc : nf ((x `⊔ y) `⊔ z) ≡ nf (x `⊔ (y `⊔ z))
assoc = refl
comm : nf (x `⊔ `lsuc y) ≡ nf (`lsuc y `⊔ x)
comm = refl
idem : nf ((x `⊔ y) `⊔ (x `⊔ y)) ≡ nf (x `⊔ y)
idem = refl
unit : nf (`lsuc x `⊔ `lzero) ≡ nf (`lsuc x)
unit = refl
distr : nf (`lsuc (x `⊔ y)) ≡ nf (`lsuc x `⊔ `lsuc y)
distr = refl
absorb : nf (x `⊔ `lsuc x) ≡ nf (`lsuc x)
absorb = refl

-- Canonical shapes
c1 : nf (`lzero {3} `⊔ `lzero) ≡ `lzero
c1 = refl
c2 : nf (y `⊔ x) ≡ x `⊔ y                                    -- sorted
c2 = refl
c3 : nf (x `⊔ `lsuc `lzero) ≡ x `⊔ `lsuc `lzero                -- constant 1 > offset 0: kept
c3 = refl
c4 : nf (`lsuc x `⊔ `lsuc `lzero) ≡ `lsuc x                    -- constant 1 ≤ offset 1: dropped
c4 = refl
c5 : nf (`lsuc (`lsuc x) `⊔ (x `⊔ `lsuc y)) ≡ `lsuc (`lsuc x) `⊔ `lsuc y
c5 = refl
c6 : nf (`lsuc (`lzero {3}) `⊔ `lsuc (`lsuc `lzero)) ≡ `lsuc (`lsuc `lzero)
c6 = refl

-- Atoms: the terms under `latom are normalised inside, and compared after that
a1 : nf (`latom (`λ `lvl (`latom (` zero) `⊔ `latom (` zero))) `⊔ `lzero {3})
     ≡ `latom (`λ `lvl (`latom (` zero)))
a1 = refl
a2 : nf (`latom (` zero · `lvl (y `⊔ y)) `⊔ `latom (` zero · `lvl y)) ≡ `latom (` zero · `lvl y)
a2 = refl
a3 : nf (`latom (`lvl x) `⊔ x) ≡ x `⊔ `latom (`lvl x)          -- a redex is an atom of its own
a3 = refl

-- Levels under other constructors
s1 : nf (∀[x⦂ `Setn (x `⊔ x) ] `Setn (`latom (` zero) `⊔ `lzero) `≡ `Setω 1)
     ≡ ∀[x⦂ `Setn x ] `Setn (`latom (` zero)) `≡ `Setω 1
s1 = refl

-- Idempotence on a compound example
idem-nf : let t = `lsuc (x `⊔ `lsuc y) `⊔ (`lsuc (`lsuc `lzero) `⊔ `latom (` zero · `lvl z))
          in nf (nf t) ≡ nf t
idem-nf = refl

-- The decision procedure for level equality computes
open import Data.Bool using (true; false)
open import Relation.Nullary using (does)
open import univTypes.SubjectReduction.LevelEqualityDecision using (_~?_)

d1 : does ((x `⊔ `lsuc y) ~? (`lsuc y `⊔ (x `⊔ x))) ≡ true
d1 = refl
d2 : does (`Setn (`lsuc (x `⊔ y)) ~? `Setn (`lsuc x `⊔ `lsuc y `⊔ `lzero)) ≡ true
d2 = refl
d3 : does (x ~? y) ≡ false
d3 = refl
d4 : does (`lsuc x ~? x `⊔ `lsuc `lzero) ≡ false                 -- x + 1 ≠ max(x, 1)
d4 = refl
