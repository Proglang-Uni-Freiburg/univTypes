module univTypes.Tests.Algorithmic where

-- Computational tests for the parts of the algorithm that run inside Agda.
-- Weak head reduction and conversion consume SN derivations from the
-- fundamental theorem. The equalities those derivations transport along go
-- through fun-ext, but are erased (primEraseEquality), so they compute on
-- closed terms (see Examples/Issue for infer-closed run end to end).

open import Data.Fin using (zero; suc)
open import Data.Maybe using (just; nothing) renaming (map to mapᴹ)
open import Data.Product using (proj₁) renaming (_,_ to ⟨_,_⟩)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import univTypes.Specification
open import univTypes.Algorithmic.Strengthening using (unwk)
open import univTypes.Algorithmic.Checker using (infer-closed)

-- Strengthening: a level mentioning only an outer variable is a weakening …
outer : mapᴹ proj₁ (unwk {n = 1} (`latom (` suc zero) `⊔ `lzero)) ≡ just (`latom (` zero) `⊔ `lzero)
outer = refl

-- … one mentioning the bound variable is not, even inside a redex (the
-- check is syntactic).
bound : mapᴹ proj₁ (unwk {n = 1} (`latom (` zero))) ≡ nothing
bound = refl

in-redex : mapᴹ proj₁ (unwk {n = 1} (`latom ((`λ[x⦂ `Unit ] `lvl `lzero) · ` zero))) ≡ nothing
in-redex = refl

-- Inference without weak head reduction.
nat-type : mapᴹ proj₁ (infer-closed `ℕ) ≡ just `Set
nat-type = refl

zero-type : mapᴹ proj₁ (infer-closed `zero) ≡ just `ℕ
zero-type = refl

-- Pairs and refl are only checked, never inferred.
pair-not-inferred : mapᴹ proj₁ (infer-closed (`zero `, `zero)) ≡ nothing
pair-not-inferred = refl
