module univTypes.Tests.CheckerGaps where

-- Where the bidirectional checker (Algorithmic.Checker) gives Setω, or a
-- large sort, although the declarative system has a small type.
--
-- Not a gap: myObfuscatedTerm from Examples.Issue. Its only type is Setω 0
-- declaratively as well: the λ's body ∀ t → Set (ℓ t) depends on t through
-- a neutral level, and typing is not closed under β-expansion of the subject.
--
-- The gaps all start in Former.form (Checker), in the case where the domain
-- and the codomain are both small:
--   (A) unwk L₂ fails although L₂ is equal to a level without the bound
--       variable: the variable occurs only inside a redex (unwk is syntactic;
--       level equality never drops an atom, so a redex is the only way);
--   (B) unwk L₂ succeeds but wfLevel fails: an atom that is neither a
--       variable nor lvl l (an application, proj₁, natrec, …).
-- A spurious Setω then spreads (C) and leads to rejections (D). Separately,
-- some sorts are recorded as large internally, which only matters for ≡ (E, F).

open import Data.Fin using (zero; suc)
open import Data.Maybe using (Maybe; just; nothing) renaming (map to mapᴹ)
open import Data.Product using (proj₁)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import univTypes.Specification
open import univTypes.Algorithmic.Checker using (infer-closed)

ty : Term 0 → Maybe (Term 0)
ty e = mapᴹ proj₁ (infer-closed e)

-- A constant level function, used to hide a variable inside a redex.
K : ∀ {n} → Term n
K = `λ[x⦂ `Unit ] `lvl `lzero

-- ∀ (x : ⊤) → Set (K x)
hidden : ∀ {n} → Term n
hidden = ∀[x⦂ `Unit ] `Setn `latom (K · ` zero)

-- (A) The bound variable occurs only in a redex ---------------------------------------------

--  ∀[x⦂ `Unit ] `Setn `latom (`λ[x⦂ `Unit ] `lvl `lzero · ` zero)
--  ∀ x : Unit . Set ((λ x. l0) (x))
A-checker : ty (hidden {0}) ≡ just (`Setω 0)
A-checker = refl

-- Declaratively hidden is small: reduce K x to lvl lzero, then latom away.
hidden-conv : ∀ {n} {x : Term n}
  → `Setn `lsuc (`latom (K · x)) ≈ `Setn `lsuc `lzero
hidden-conv = mk-≈ _
  (↪~*-step (↪~-↪ (ξ-Setn (ξ-lsuc (ξ-latom β-λ))))
  (↪~*-step (↪~-↪ (ξ-Setn (ξ-lsuc β-latom)))
   ↪~*-refl))
  ↪~*-refl

A-declarative : ∅ ⊢ hidden {0} ⦂ `Setn (`lzero `⊔ `lsuc `lzero)
A-declarative =
  ⊢-∀ ⊢-Unit
      (⊢-≈ hidden-conv (⊢-Setn (⊢-latom (⊢-· (⊢-λ (⊢-Set<Setω ⊢-Unit) (⊢-lvl ⊢-lzero)) (⊢-` zero refl)))))
      (⊢-lsuc ⊢-lzero)

-- (B) The codomain level does not mention the bound variable, but has an
-- atom wfLevel does not accept ------------------------------------------------------------

-- λ (ℓ : ⊤ → Level) → ∀ (x : ⊤) → Set (ℓ tt); declaratively the body is in
-- Set (lzero ⊔ latom (ℓ tt)).
B-checker : ty (`λ[x⦂ ∀[x⦂ `Unit ] `Level ] ∀[x⦂ `Unit ] `Setn `latom (` suc zero · `tt))
          ≡ just (∀[x⦂ ∀[x⦂ `Unit ] `Level ] `Setω 0)
B-checker = refl

-- (C) Propagation: a binder over a spuriously large codomain is large --------------------

C-checker : ty (∀[x⦂ `Unit ] hidden) ≡ just (`Setω 0)
C-checker = refl

-- (D) Rejection: hidden cannot be passed where Set₁ is expected ----------------------------

D-checker : ty ((`λ[x⦂ `Setn `lsuc `lzero ] `tt) · hidden) ≡ nothing
D-checker = refl

-- Control: the same with a plainly small argument.
D-control : ty ((`λ[x⦂ `Setn `lsuc `lzero ] `tt) · (∀[x⦂ `Unit ] `Setn `lzero)) ≡ just `Unit
D-control = refl

-- (E) Large sort for a domain read back by invert-∃ -----------------------------------------

-- The ∃ is built with ⊢-∃-dep, which lifts Level with ⊢-Set<Setω, so proj₁ p
-- has type Level with a large sort and ≡ refuses it.
Pkg : ∀ {n} → Term n
Pkg = ∃[x⦂ `Level ] `Setn `latom (` zero)

E-checker : ty (`λ[x⦂ Pkg ] (`proj₁ (` zero) `≡ `proj₁ (` zero))) ≡ nothing
E-checker = refl

-- Controls: proj₁ p itself is inferred, and ≡ on a Level variable works.
E-control : ty (`λ[x⦂ Pkg ] `proj₁ (` zero)) ≡ just (∀[x⦂ Pkg ] `Level)
E-control = refl

E-control₂ : ty (`λ[x⦂ `Level ] (` zero `≡ ` zero)) ≡ just (∀[x⦂ `Level ] `Setn `lzero)
E-control₂ = refl

-- (F) Large sort for natrec with a small motive --------------------------------------------

-- The result sort is large 0 because Setn (ren wk l) [ t ] is Setn l only
-- propositionally, so ≡ refuses it.
P : ∀ {n} → Term n
P = `λ[x⦂ `ℕ ] `ℕ

rec : Term 0
rec = `natrec P `zero (`λ[x⦂ `ℕ ] `λ[x⦂ P · ` zero ] ` zero) `zero

F-checker : ty (rec `≡ `zero) ≡ nothing
F-checker = refl

-- Control: natrec itself is inferred.
F-control : ty rec ≡ just (P · `zero)
F-control = refl
