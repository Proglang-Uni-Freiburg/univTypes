# TODO

Design decisions are in `README.md`; this file tracks the work.

## Level equality by normalisation (chosen approach)

Steps in dependency order. `~` is level equality lifted to whole terms;
`≈` is conversion.

- [ ] **Equational theory.** Define `_~_ : Term n → Term n → Set` as the
      congruence closure of the level equations from the README (refl, sym,
      trans, one congruence rule per term constructor, plus the six
      axioms). This is the specification; everything else is checked
      against it.
- [ ] **Level normal forms.** Define the normal form `max(c, xᵢ + nᵢ)` and a
      function `nf` that normalises every level subterm of a term (atoms are
      normalised recursively, since they can contain levels themselves).
      Agda representation to decide: sorted list of (atom, offset) pairs,
      or a semantic definition (`⟦ l ⟧ ρ : ℕ` for an assignment `ρ` of
      atoms) which is easier to reason about.
- [ ] **Soundness and completeness of `nf`.** `u₁ ~ u₂ ⇔ nf u₁ ≡ nf u₂`.
      Gives decidability of `~` for free. Reference for the algebra:
      Bezem & Coquand, *Loop-checking and the uniform word problem for
      join-semilattices with an inflationary endomorphism* (TCS 2022).
- [ ] **Injectivity through `~`.** E.g. `∀[x⦂ A ] B ~ ∀[x⦂ A' ] B'` implies
      `A ~ A'` and `B ~ B'`; also that `~` never relates different type
      formers. Not provable by naive induction on `~` (transitivity can pass
      through `⊔`-terms, e.g. `t ⊔ lzero ~ t`), so prove it via `nf`.
- [ ] **Commutation.** If `u ~ u'` and `u ↪ₚ v` then `u' ↪ₚ v'` with
      `v ~ v'`. Use parallel reduction: idempotence `l ⊔ l ~ l` duplicates
      subterms, so both copies have to be reduced in one step.
- [ ] **Confluence modulo `~`.** From the existing confluence of `↪ₚ` plus
      commutation: if `u₁ ~ u₂`, `u₁ ↪* v₁` and `u₂ ↪* v₂` then `v₁` and `v₂`
      reduce to `~`-equal terms.
- [ ] **New conversion.** Redefine `_≈_` in `Specification/Conversion.agda`
      as `e₁ ↪* u₁`, `e₂ ↪* u₂`, `u₁ ~ u₂`. Re-prove transitivity (needs
      confluence modulo `~`) and the lemmas in `ConversionProperties.agda`.
- [ ] **Repair downstream proofs.** `Inversion.agda`,
      `SubstitutionPreservesTyping.agda` (needs: `~` is stable under
      renaming and substitution), `SubjectReduction.agda`.

## Universe hierarchy (typing)

- [x] Cumulativity: lifting rules `⊢-Set≤Setω` and `⊢-Setω≤`.
- [x] `⊢-∀` split into `⊢-∀`, `⊢-∀ω` and `⊢-∀-dep` (result level determined
      by the premises; level-dependent codomains only in `Set`, so
      `∀ (l : Level) → Setω l` is rejected). Checked with example
      derivations, e.g. `∀ (l : Level) → Set l : Setω lzero`.
- [ ] **Repair proofs for the new rules** (currently fail, starting with a
      missing case in `ConversionProperties.agda`):
  - `≈-Γ-⊢` in `ConversionProperties.agda` and `⊢ren` / `⊢sub` in
    `SubstitutionPreservesTyping.agda`: cases for `⊢-∀ω`, `⊢-∀-dep`,
    `⊢-Set≤Setω`, `⊢-Setω≤`. For `⊢-∀` / `⊢-∀ω` under renaming and
    substitution this needs `ren (extᵣ ρ) (ren wk l) ≡ ren wk (ren ρ l)`
    and `sub (extₛ σ) (ren wk l) ≡ ren wk (sub σ l)` (check
    `Composition.agda` for existing lemmas).
  - `Inversion.agda`, `SubjectReduction.agda`: inversion lemmas must step
    through the two lifting rules as they do through `⊢-≈`.
- [ ] `⊢-Setn` and `⊢-Setω` have no premise `Γ ⊢ l ⦂ Level`, so e.g.
      `` `Setn (`λ e) `` is typeable. Add the premise.
- [ ] `⊢-λ` asks for `Γ ⊢ t₁ ⦂ T₁` with arbitrary `T₁`, so the domain does
      not have to be a type. Require a sort (`Set l` or `Setω l`).
- [ ] `⊢-∃`, `⊢-≡` and `⊢-subst` are fixed to `Set` (= `Set lzero`).
      Generalise to `Set l` (and possibly `Setω l`) like `⊢-∀`.

## Values

- [ ] `val-Setω` has no premise, but `ξ-Setω` lets the level reduce, so
      `` `Setω l `` can be a value and reducible at once. Add a `Value l`
      premise, as in `val-Setn`.
- [ ] Rename `val-l` to `val-lzero`.
- [ ] `_⊔_` terms are never values: `` `lzero `⊔ `lzero `` is well typed,
      irreducible and not a value. With level equality in conversion `⊔`
      still does not reduce, so add `⊔` to `Value` (e.g.
      `Value l₁ → Value l₂ → Value (l₁ `⊔ l₂)`).
- [ ] `Value` requires values under binders (`val-λ`), so it describes
      normal forms rather than call-by-value values. `Value`/`Neutral` are
      not used anywhere yet; they are only needed for a progress theorem.
