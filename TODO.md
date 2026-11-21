# TODO

Design decisions are in `README.md`; this file tracks the work.

## Level equality (chosen approach)

`~` is level equality lifted to whole terms; `≈` is conversion.

- [x] **Separate level syntax.** `Tm` indexed by a sort (`Term`, `Lvl`),
      coercions `` `lvl `` / `` `latom `` with `` `latom (`lvl l) ↪ l ``,
      level well-formedness `_⊢ₗ_` (see README). Ordinary terms no longer
      carry level equations.
- [x] **Equational theory.** `_~_` as the congruence closure of the level
      equations (`Specification/LevelEquality.agda`).
- [x] **Structure of `~` on terms.** `~→≋`: one layer of matching
      constructors; injectivity of every term constructor; different
      constructors are never `~`-equal (`LevelEqualityProperties.agda`).
- [x] **Stability.** `~` is stable under renaming and substitution
      (`~-ren`, `~-sub`, `~σ-sub`, `~-[]`).
- [x] **Commutation with complete development.** `u ~ u' → u⁺ ~ u'⁺`
      (`ConfluenceModulo.agda`).
- [x] **Church–Rosser modulo `~`.** `_↪~*_` is confluent, via the triangle
      property of `~ ; ↪ₚ ; ~` (`ConfluenceModulo.agda`).
- [x] **Conversion.** `≈` is a common reduct under `_↪~*_`; equivalence,
      congruence, renaming, substitution (`ConversionProperties.agda`).
- [x] **Downstream proofs.** `Inversion.agda`,
      `SubstitutionPreservesTyping.agda`, `SubjectReduction.agda` (subject
      reduction holds for the full system).
- [x] **Level normal forms.** `nf`, `compare` and its order laws,
      soundness and completeness, ported to the separate level syntax
      (`LevelNormalForm.agda`, `LevelNormalForm/`).
- [x] **Decidability.** `_~?_ : Dec (u ~ u')` in
      `LevelEqualityDecision.agda`, tested by computation. Reference for
      the algebra: Bezem & Coquand, *Loop-checking and the uniform word
      problem for join-semilattices with an inflationary endomorphism*
      (TCS 2022).
- [x] **Injectivity of `lsuc`**: `~-lsuc-inj : lsuc l ~ lsuc l' → l ~ l'`
      via the normaliser (`LevelEqualityDecision.agda`).
- [ ] **η for the coercions** (optional, only if an example needs it):
      `` `lvl (`latom e) `` and `e` are not convertible (only
      `` `latom (`lvl l) ↪ l `` holds). This matters when level-typed terms
      are compared as terms, e.g. `F (lvl (latom x ⊔ lzero))` vs `F x` for
      `F : Level → Set`, or in `≡`.
      - As a reduction rule `` `lvl (`latom e) ↪ e ``: left-linear, its
        only overlap with `β-latom` is trivial, and subject reduction
        needs only `T ≈ Level` from inverting `⊢-lvl` (plus `Level≉Setn`).
      - Cost: `~` hides η-redexes (`` `lvl (`latom e `⊔ `latom e) ~
        `lvl (`latom e) ↪ e ``), so `~-⁺` fails. `⁺` would have to contract
        `` `lvl l `` whenever `nf l ≡ `latom e`, making `ConfluenceModulo`
        depend on the normaliser's soundness and completeness.
      - As an equation in `~` instead: breaks `~→≋` (different heads become
        `~`-equal), so not recommended.

## Universe hierarchy (typing)

- [x] Cumulativity: lifting rules `⊢-Set≤Setω` and `⊢-Setω≤`.
- [x] `⊢-∀` split into `⊢-∀`, `⊢-∀ω` and `⊢-∀-dep` (result level determined
      by the premises; level-dependent codomains only in `Set`, so
      `∀ (l : Level) → Setω l` is rejected). Checked with example
      derivations, e.g. `∀ (l : Level) → Set l : Setω lzero`.
- [x] `⊢-Setn` and `⊢-Setω` require the level to be well formed
      (`Γ ⊢ₗ l`).
- [x] `⊢-λ` requires the domain to be a type: `Γ ⊢ t₁ ⦂ Setω l` (small
      domains reach `Setω lzero` via `⊢-Set≤Setω`).
- [x] `⊢-∃` mirrors `⊢-∀`: `⊢-∃`, `⊢-∃ω`, `⊢-∃-dep`.
- [x] `⊢-≡` requires `Γ ⊢ t ⦂ Set l` and lives in `Set l`; the motive of
      `⊢-subst` is in `Set (ren wk l)`.
- [x] `⊢-,` requires its codomain to be a type, `Γ , t₁ ⊢ t₂ ⦂ Setω l`, as
      in Agda. Without it, `(λz. Unit , tt) : ∃[x⦂ ∀ (z : Level) → Setω 0 ]
      (x · x)` is derivable, although `x · x` is not a type, so no
      reducible type is convertible to the pair's type (see the
      decidability section).
- [x] Unit type: `` `Unit : Set `` (`⊢-Unit`) with `` `tt : `Unit `` (`⊢-tt`);
      both are values, inert under reduction and `~`, and covered by
      confluence, the level normaliser, subject reduction and progress.
- [x] Proofs for the new rules: `≈-Γ-⊢`, `⊢ren` / `⊢sub` (weakened levels
      realigned with `wk-extᵣ-fusion` / `wk-extₛ-fusion`), inversion
      through the lifting rules (universes are never convertible to `∀`,
      `∃` or `≡`), subject reduction.

## Values

- [x] `val-Setω` requires `Value l`, as `val-Setn` does.
- [x] `val-l` renamed to `val-lzero`.
- [x] `val-⊔`: `_⊔_` of values is a value (`⊔` does not reduce; level
      equality is handled by conversion).
- [x] `val-lvl`, `val-latom` (`` `latom e `` is a value if `e` is neutral).
- [x] `Value` describes normal forms (values under binders), matching the
      full reduction relation; `Neutral` the stuck terms.
- [x] **Progress** for open terms: `progress : Γ ⊢ e ⦂ t → Value e ⊎
      ∃[ e' ] e ↪ e'` (with `progressₗ` for levels), and
      `value-normal : Value e → ¬ (e ↪ e')` (`Progress.agda`).

## Decidability of conversion

Goal: `Decidable-≈` / `Decidable-≈ₗ` for well-typed terms in well-formed
contexts (`Decidability/Statement.agda`). Route: strong normalisation via a
unary logical relation adapted from Abel, Öhman, Vezzosi (POPL 2018), then
normalise and compare normal forms with `_~?_`.

Constraints: existing definitions and theorems stay unchanged; everything
new lives in `Decidability/`. `⊢-≈` keeps its form, so the fundamental
theorem is stated *up to conversion* (validity fails: `Γ ⊢ e ⦂ t` does not
make `t` a type, e.g. `(λy. Set) · Ω ≈ Set`).

The universe / level extension is the focus of the work and comes last.
Until then the relation is parameterised over the interpretation of
universes (a module parameter, not a postulate), so every step typechecks.

### Statements and the decision procedure

- [x] **Well-formed contexts** `⊢ Γ` (`⊢ ∅`; `⊢ Γ → Γ ⊢ A ⦂ Setω m →
      ⊢ Γ , A`) as a new judgement; add `⊢ Γ` to `Normalisation`,
      `Decidable-≈` and `Decidable-≈ₗ`. State SN for terms and levels
      (`Statement.agda`).
- [x] **Normal forms are rigid**: `~` preserves `Value`/`Neutral`;
      `Value v → v ↪~* u → v ~ u` (with `value-normal`;
      `NormalForms.agda`).
- [x] **Convertible normal forms are `~`-equal** (`≈-Value`: the
      common reduct is reached by `~` steps only).
- [x] **Decision from normalisation**: `Normalisation → Decidable-≈`
      (and for levels), independent of how normalisation is proven
      (`Decision.agda`).
- [x] **Normaliser from SN**: recurse on the SN proof, using `progress`
      for the next step and `subject-reduction` to keep typing.

### Strong normalisation (core)

- [x] **Inductive SN** (`Decidability/SN.agda`): `SNe` (neutral), `SN`
      (introduction forms, weak head expansion `_⇒_` with SN side
      conditions), closed under `~` by an explicit clause. Accessibility
      modulo `~` (the earlier `SN~` plan) is false for levels: with
      `a ↪ a'`, `latom a' ⊔ latom a ~ latom a' ⊔ (latom a ⊔ latom a) ↪
      latom a' ⊔ (latom a' ⊔ latom a) ~ latom a' ⊔ latom a` is a cycle.
- [x] **Normal forms from SN**: `nf : SN e → ∃[ v ] e ↪~* v × Value v`;
      with `Normalisation~→Decidable-≈` this gives `SNᵢ→Decidable-≈`
      (`Decision.agda`). The goal is now `SNᵢ` / `SNᵢₗ`: every well-typed
      term (level) has an SN derivation.
- [x] **Closure lemmas** for `SN` (`SNProperties.agda`): weak head
      expansion along `⇒*`, renaming. Inversion and anti-substitution are
      not needed: members of `∀`/`∃` carry their SN proof explicitly.
- [x] **Reducible types and their members** (`LogRel.agda`):
      induction-recursion, whnf via `_⇒*_`, cases neutral, `Level`,
      `Unit`, `≡`, `∀`, `∃` (Kripke over renamings) and universes via a
      `Kit` (with `KitLaws`), instantiated in the universe stage.
- [x] **Conversion irrelevance** `conv`: convertible reducible types have
      the same members (shapes via `≈-head` and `Spine≉head`; confluence
      replaces AÖV's determinism of whnf). Covers irrelevance.
- [x] **CR1–CR3**: members are SN (`∋→SN`), SN neutrals are members
      (`SNe→∋`), closure under weak head expansion (`⇒-∋`, `⇒*-∋`);
      reducible types are SN (`⊩→SN`).
- [ ] **Renaming** of reducible types and members (Kripke monotonicity).
- [ ] **Validity lemmas** per rule (application, λ, pairs, projections,
      `refl`, `subst`, `latom`, `lvl`, type formers), taking reducibility
      of the types involved as hypotheses.
- [ ] **Closure of reducibility under reduction** (CR2 for types):
      `⊩ A → A ↪~* A' → ⊩ A'` with the same members. Needed to reduce a
      type convertible to `∀`/`∃` to that shape (application,
      projections). Requires SN closed under `↪` and `~`, and weak head
      reduction commuting with `↪`.
- [ ] **Uniform type witnesses**: the fundamental theorem produces, from
      the derivation alone, a type `T ≈ t` with `⊩ (sub σ T)` for *every*
      reducible `σ`. Needed for `λ`: the codomain family of a reducible `∀`
      is one term, chosen before the substitution.
- [ ] **Reducible substitutions** and the **fundamental theorem** up to
      conversion, `fundamental`/`fundamentalₗ`. The theorem ranges over
      all strata, so it is assembled after the kit is instantiated; the
      core rules go through the validity lemmas above.

### Universes and levels (last; focus of the work)

- [ ] **Strata**: `fin k < … < ω+ m < …` (order type ω·2, well-founded),
      matching `Setn l` and `Setω m` (`m : ℕ`).
- [ ] **Semantic levels**: `⟦_⟧` on normal level expressions (neutral
      atoms ↦ 0); invariant under `~` (the equations hold in
      `(ℕ, max, suc, 0)`) and under `↪~*` (via confluence).
- [ ] **Universe cases** of the relation: `Setn l` at `fin ⟦l⟧`,
      `Setω m` at `ω+ m`; tie the knot by recursion on strata, then
      discharge the module parameter.
- [ ] **Cumulativity** of the relation (`α ≤ β`, same interpretation).
- [ ] **Remaining cases** of the fundamental theorem: `⊢-Setn`,
      `⊢-Setω`, `⊢-∀`/`⊢-∃` (weakened levels), `⊢-∀ω`/`⊢-∃ω`,
      `⊢-∀-dep`/`⊢-∃-dep` (open codomain level, finite stratum below
      `ω+ l₁`), `⊢-Set<Setω`, `⊢-lvl`, `⊢-latom`.
- [ ] **Conclude** SN, `Normalisation`, `Decidable-≈`, `Decidable-≈ₗ`.
