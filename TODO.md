# TODO

Design decisions are in `README.md`; this file tracks the work.

## Level equality by normalisation (chosen approach)

Steps in dependency order. `~` is level equality lifted to whole terms;
`≈` is conversion.

- [x] **Equational theory.** Define `_~_ : Term n → Term n → Set` as the
      congruence closure of the level equations from the README (refl, sym,
      trans, one congruence rule per term constructor, plus the six
      axioms). This is the specification; everything else is checked
      against it.
- [x] **Level normal forms (definition).** `nf` in
      `SubjectReduction/LevelNormalForm.agda` (syntactic normal form, atoms
      sorted by `compare`; see README). Tested by computation on all six
      equations and on canonical shapes.
- [ ] **Properties of `compare`.** `compare a b ≡ equal` iff `a ≡ b`;
      `compare` is a strict total order (antisymmetric, transitive). Needed
      so that `merge` produces sorted lists without duplicates; also gives
      decidable equality on `Term`.
- [ ] **Soundness of `nf`.** `u ~ nf u` (every term is level-equal to its
      normal form). Needs derived laws such as
      `lsucᵏ lzero ⊔ lsucᵏ a ~ lsucᵏ a` for dropping the constant.
- [ ] **Completeness of `nf`.** `u ~ u' → nf u ≡ nf u'`: each of the six
      equations and each congruence rule preserves `nf`. Needs `nf`
      idempotent and invariants of `merge` (sorted, no duplicates,
      associative, commutative, idempotent on sorted lists).
- [ ] **Decidability.** `Dec (u ~ u')` from soundness, completeness and
      decidable equality on `Term`. Reference for the algebra:
      Bezem & Coquand, *Loop-checking and the uniform word problem for
      join-semilattices with an inflationary endomorphism* (TCS 2022).
- [ ] **Injectivity through `~`.** E.g. `∀[x⦂ A ] B ~ ∀[x⦂ A' ] B'` implies
      `A ~ A'` and `B ~ B'`; also that `~` never relates different type
      formers. Not provable by naive induction on `~` (transitivity can pass
      through `⊔`-terms, e.g. `t ⊔ lzero ~ t`), so prove it via `nf`:
      `nf (∀[x⦂ A ] B) = ∀[x⦂ nf A ] nf B`, so completeness plus
      constructor injectivity gives `nf A ≡ nf A'`, and soundness turns
      that back into `A ~ A'`.
- [ ] **Commutation.** If `u ~ u'` and `u ↪ₚ v` then `u' ↪ₚ v'` with
      `v ~ v'`. Use parallel reduction: idempotence `l ⊔ l ~ l` duplicates
      subterms, so both copies have to be reduced in one step.
- [ ] **Confluence modulo `~`.** From the existing confluence of `↪ₚ` plus
      commutation: if `u₁ ~ u₂`, `u₁ ↪* v₁` and `u₂ ↪* v₂` then `v₁` and `v₂`
      reduce to `~`-equal terms.
- [x] **New conversion (definition).** `_≈_` in
      `Specification/Conversion.agda` is now `e₁ ↪* u₁`, `e₂ ↪* u₂`,
      `u₁ ~ u₂` (`_~_` lives in `Specification/LevelEquality.agda`).
- [ ] **New conversion (proofs).** Re-prove transitivity of `≈` (needs
      confluence modulo `~`) and the lemmas in `ConversionProperties.agda`,
      which still use the old record with a single common reduct.
- [ ] **Repair downstream proofs.** `Inversion.agda`,
      `SubstitutionPreservesTyping.agda` (needs: `~` is stable under
      renaming and substitution), `SubjectReduction.agda`.

## Universe hierarchy (typing)

- [x] Cumulativity: lifting rules `⊢-Set≤Setω` and `⊢-Setω≤`.
- [x] `⊢-∀` split into `⊢-∀`, `⊢-∀ω` and `⊢-∀-dep` (result level determined
      by the premises; level-dependent codomains only in `Set`, so
      `∀ (l : Level) → Setω l` is rejected). Checked with example
      derivations, e.g. `∀ (l : Level) → Set l : Setω lzero`.
- [x] `⊢-Setn` and `⊢-Setω` require `Γ ⊢ l ⦂ Level`.
- [x] `⊢-λ` requires the domain to be a type: `Γ ⊢ t₁ ⦂ Setω l` (small
      domains reach `Setω lzero` via `⊢-Set≤Setω`).
- [x] `⊢-∃` mirrors `⊢-∀`: `⊢-∃`, `⊢-∃ω`, `⊢-∃-dep`.
- [x] `⊢-≡` requires `Γ ⊢ t ⦂ Set l` and lives in `Set l`; the motive of
      `⊢-subst` is in `Set (ren wk l)`.
- [ ] **Repair proofs for the new rules** (currently fail, starting with a
      missing case in `ConversionProperties.agda`):
  - `≈-Γ-⊢` in `ConversionProperties.agda` and `⊢ren` / `⊢sub` in
    `SubstitutionPreservesTyping.agda`: cases for `⊢-∀ω`, `⊢-∀-dep`,
    `⊢-∃ω`, `⊢-∃-dep`, `⊢-Set≤Setω`, `⊢-Setω≤`, and the new premises of
    `⊢-λ`, `⊢-∃`, `⊢-≡`, `⊢-subst`, `⊢-Setn`, `⊢-Setω`. Rules with a
    weakened level (`⊢-∀`, `⊢-∀ω`, `⊢-∃`, `⊢-∃ω`, `⊢-subst`) need
    `ren (extᵣ ρ) (ren wk l) ≡ ren wk (ren ρ l)` and
    `sub (extₛ σ) (ren wk l) ≡ ren wk (sub σ l)` (check `Composition.agda`
    for existing lemmas).
  - `Inversion.agda`, `SubjectReduction.agda`: inversion lemmas must step
    through the two lifting rules as they do through `⊢-≈`, and
    `invert-⊢λ` now returns a `Setω l` typing for the domain.

## Values

- [x] `val-Setω` requires `Value l`, as `val-Setn` does.
- [x] `val-l` renamed to `val-lzero`.
- [x] `val-⊔`: `_⊔_` of values is a value (`⊔` does not reduce; level
      equality is handled by conversion).
- [ ] `Value` requires values under binders (`val-λ`), so it describes
      normal forms rather than call-by-value values. `Value`/`Neutral` are
      not used anywhere yet; they are only needed for a progress theorem.
