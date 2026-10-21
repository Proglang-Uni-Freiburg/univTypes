# UniverseLevelTypes

Master Project

## Motivation

Agda's universe levels are first-class: `Level` is a type, and the sort of a
type can depend on a term of type `Level`. This interacts badly with
reduction. Agda issue [#5810](https://github.com/agda/agda/issues/5810)
("Loss of subject reduction with Setω", open since 2022) shows that a term
can change its type when it is normalised:

```agda
open import Agda.Primitive
open import Agda.Builtin.Unit

bad : Setω
bad = (λ (ℓ : ⊤ → Level) → ∀ t → Set (ℓ t)) (λ _ → lzero)
```

Agda accepts `bad : Setω`, but `bad` β-reduces to `(t : ⊤) → Set`, which
Agda types as `Set₁`. Asking Agda for the normal form and using it with the
original type fails with `Set₁ != Setω`. Subject reduction (if `Γ ⊢ t : A`
and `t ⟶ t'`, then `Γ ⊢ t' : A`) therefore does not hold.

The cause is that the sort of a function type `(x : A) → B` depends on
whether the level of `B` mentions `x`. If it does, the type lives in `Setω`;
if it does not, it lives in `Set (a ⊔ b)`. This is decided by a free-variable
check, and that check is not stable under substitution or reduction. In the
example above, `ℓ t` mentions `t` before substituting `λ _ → lzero` for `ℓ`,
and `lzero` does not afterwards.

The same root problem shows up elsewhere, e.g. in
[#8106](https://github.com/agda/agda/issues/8106), where `--level-universe`
changes what `Level → Set` reduces to across module boundaries. The
discussion on #5810 suggests separating level-dependent function types
(always in `Setω`) from ordinary function types with non-dependent sorts.

This project formalises a type theory with universe levels in Agda and
proves subject reduction for it (see `SubjectReduction/`), aiming at a
treatment of level-dependent sorts for which the property holds.

## Layout and checking

- `SubjectReduction/Specification/`: the specification (syntax,
  substitution, values, reduction, level equality, conversion, typing);
  `SubjectReduction/Specification.agda` re-exports all of it.
- `SubjectReduction/`: the proofs, and the level normaliser
  (`LevelNormalForm.agda`, its correctness proofs in `LevelNormalForm/`,
  and the consequences in `LevelEqualityProperties.agda`).
- `Tests/`: example derivations and computational tests. A test passes if
  its file typechecks.

Modules are named `univTypes.…`, so the library root is the directory
*containing* this repository (with an `.agda-lib` there that includes `.`
and depends on `standard-library`). Check a file with e.g.
`agda Tests/LevelNormalForm.agda`.

## Design: universe hierarchy

Two towers of universes, both indexed by level terms `l : Level`:

```
Set l      : Set (lsuc l)
Setω l     : Setω (lsuc l)
Set l      ≤ Setω lzero        (for every l)
Setω l     ≤ Setω (lsuc l)
```

- There are infinitely many `Setω`s, each contained in the next, so every
  `Setω l` has a type and the hierarchy never ends at a top sort.
- `Setω lzero` is a supertype of every `Set l`. This is what allows
  level-polymorphic types such as `∀ (l : Level) → Set l` to live in
  `Setω lzero`.
- Unlike Agda, where `Setω`, `Setω₁`, … are indexed by meta-level
  numbers, `Setω` here takes an object-level `Level` term. `Setω x` for a
  level variable `x` is therefore allowed and must be handled by the
  metatheory.

Cumulativity is given by two lifting rules (no general subtyping):

```agda
⊢-Set≤Setω : Γ ⊢ A ⦂ Set l  → Γ ⊢ A ⦂ Setω lzero
⊢-Setω≤    : Γ ⊢ A ⦂ Setω l → Γ ⊢ A ⦂ Setω (lsuc l)
```

So `Setω l₁ ≤ Setω l₂` holds only when `l₂` is `l₁` with `lsuc` applied
some number of times, not for arbitrary `l₁ ≤ l₂` such as
`Setω x ≤ Setω (x ⊔ y)`.

Function types get one of three rules:

```agda
⊢-∀     : Γ ⊢ A ⦂ Set l₁  → Γ , A ⊢ B ⦂ Set (ren wk l₂)
        → Γ ⊢ ∀[x⦂ A ] B ⦂ Set (l₁ ⊔ l₂)
⊢-∀ω    : Γ ⊢ A ⦂ Setω l₁ → Γ , A ⊢ B ⦂ Setω (ren wk l₂)
        → Γ ⊢ ∀[x⦂ A ] B ⦂ Setω (l₁ ⊔ l₂)
⊢-∀-dep : Γ ⊢ A ⦂ Setω l₁ → Γ , A ⊢ B ⦂ Set l₂          -- l₂ may mention x
        → Γ ⊢ ∀[x⦂ A ] B ⦂ Setω l₁
```

- In `⊢-∀` and `⊢-∀ω` the codomain level is a weakened outer level
  (`ren wk l₂`), so it cannot mention `x`. No free-variable check is
  involved: the rule only matches when the level has that form.
- `⊢-∀-dep` handles level-dependent codomains such as
  `∀ (l : Level) → Set l : Setω lzero` (domain `Level : Set` lifted to
  `Setω lzero`). It overlaps with `⊢-∀` when the codomain level does not
  mention `x`, which is harmless because of `⊢-Set≤Setω`.
- This avoids the problem of #5810: there, the sort of a function type is
  computed from the term, so it changes when a dependency disappears under
  reduction. Here typing is a relation. Reduction and substitution can only
  remove a dependency on `x`, never create one, and a type that drops from
  `Setω` to `Set` is still accepted via `Set l ≤ Setω lzero`.
- A level-dependent codomain in `Setω` (`∀ (l : Level) → Setω l`) is
  rejected: it has no upper bound in the hierarchy.

`∃` follows the same three rules (`⊢-∃`, `⊢-∃ω`, `⊢-∃-dep`), so e.g.
`Σ (l : Level) (Set l) : Setω lzero`. The other rules fit in as follows:

- `⊢-λ` requires `Γ ⊢ A ⦂ Setω l` for its domain. Every type has such a
  typing (small types via `⊢-Set≤Setω`), so this only rules out domains
  that are not types.
- `Set l` and `Setω l` require `Γ ⊢ l ⦂ Level`.
- Equality is small, as in Agda: `e₁ ≡ e₂ : Set l` for `t : Set l`, and
  the motive of `subst` is in `Set (ren wk l)`.

An alternative formulation with an explicit `Bad` predicate is described in
`IDEAS.md`.

## Design: level equality

Levels are ordinary terms built from `lzero`, `lsuc` and `_⊔_`. Their
equality is not decided by reduction but by **normalisation inside
conversion**, as in Agda:

- Level terms are equal modulo the equations of a join-semilattice with
  `lzero` as least element and `lsuc` as an inflationary endomorphism that
  distributes over `_⊔_`:

  ```
  (l₁ ⊔ l₂) ⊔ l₃ = l₁ ⊔ (l₂ ⊔ l₃)        l₁ ⊔ l₂ = l₂ ⊔ l₁
  l ⊔ l = l                              l ⊔ lzero = l
  lsuc (l₁ ⊔ l₂) = lsuc l₁ ⊔ lsuc l₂      l ⊔ lsuc l = lsuc l
  ```

  Any level subterm that is not built from `lzero`, `lsuc`, `_⊔_` (a
  variable or a neutral term such as `f · x`) is an *atom*.
- Every level has a normal form `max(c, x₁ + n₁, …, xₖ + nₖ)`: a constant and
  at most one offset per atom. Two levels are equal iff their normal forms
  are equal, which makes level equality decidable.
- Conversion becomes "reduce both sides, then compare up to level
  equality": `e₁ ≈ e₂` iff `e₁ ↪* u₁`, `e₂ ↪* u₂` and `u₁ ~ u₂`.
- An order on levels is derivable if needed later (e.g. for a more general
  cumulativity `Setω l₁ ≤ Setω l₂`): `l₁ ≤ l₂` iff `l₁ ⊔ l₂ ~ l₂`.

This is complete for the level equations Agda accepts (unlike adding
oriented reduction rules for `⊔`), and keeps `_↪_` itself free of
non-left-linear rules. The price is that conversion is no longer plain
"common reduct", so the confluence argument must be lifted to confluence
modulo `~` (see `TODO.md`).

### Level normal form

`SubjectReduction/LevelNormalForm.agda` defines `nf : Term n → Term n`,
which normalises every level expression inside a term. A level expression
is a tree of `lzero`, `lsuc` and `_⊔_` over *atoms* (all other terms); it
denotes `max(c, a₁ + k₁, …, aₘ + kₘ)` and is brought into a canonical shape:

1. atoms are normalised first, so `~`-equal atoms become identical terms;
2. each atom appears once, with its largest offset
   (`x ⊔ lsuc x` becomes `lsuc x`);
3. atoms are sorted by a fixed total order on terms (`compare`:
   variables by index first, then head constructor, then the arguments
   from left to right);
4. the constant `c` is dropped if some offset `kᵢ ≥ c`, since
   `aᵢ + kᵢ ≥ kᵢ` (`lsuc x ⊔ lsuc lzero` becomes `lsuc x`);
5. the result is read back as a right-nested join
   `lsucᵏ¹ a₁ ⊔ (… ⊔ (lsucᵏᵐ aₘ ⊔ lsucᶜ lzero))`, with `lsucᶜ lzero`
   present only if it was not dropped; a lone atom with offset 0 is just
   the atom.

All other constructors are normalised componentwise, so e.g.
`nf (∀[x⦂ A ] B) = ∀[x⦂ nf A ] nf B`. The theorem is
`u ~ u' ⇔ nf u ≡ nf u'`, proven in two halves:

- **Soundness**, `sound : u ~ nf u` (`LevelNormalForm/Soundness.agda`).
  A normal form `(c, [(a₁,k₁), …])` denotes the term
  `a₁+k₁ ⊔ (… ⊔ c)`; `flatten l` denotes a term `~`-equal to `l`,
  `shift` and `join` denote `lsuc` and `⊔`, and `readback` produces a term
  `~`-equal to the denotation (dropping `c` uses
  `c ≤ k → lsucᶜ lzero ⊔ lsucᵏ a ~ lsucᵏ a`).
- **Completeness**, `complete : u ~ u' → nf u ≡ nf u'`
  (`LevelNormalForm/Completeness.agda`), one case per equation and
  congruence. The level normal forms built by `flatten` are *well formed*:
  sorted, every offset at most the constant `c` (an atom starts at
  `c = 0`, offset 0; `shift` raises both, `join` takes maxima), and every
  atom is an atom in normal form. On well-formed normal forms
  `flatten (readback L) ≡ L`, so `flatten l` is determined by `nf l`;
  this is what the congruences for `lsuc` and `⊔` need. It also gives
  idempotence `nf (nf u) ≡ nf u`.

The order on terms is defined by encoding terms as trees
(`encode : Term n → Tree`, injective since it has a left inverse) and
comparing trees lexicographically, so the order laws (`LevelNormalForm/Order.agda`)
are proven once for trees instead of for every pair of constructors.
`merge` is commutative and idempotent on all lists; associativity holds on
sorted lists and is proven through lookup: two sorted lists with the same
lookup function are equal (`LevelNormalForm/Merge.agda`).

`LevelEqualityProperties.agda` draws the consequences: `_~?_` decides `~`,
and every constructor except `lsuc` and `⊔` is injective up to `~`
(`~-∀-inj`, `~-Setn-inj`, …). Different such constructors are never
`~`-equal: `complete` turns `∀[x⦂ A ] B ~ Setn l` into an equation between
different constructors, which is absurd.

Alternatives considered: oriented reduction rules for `⊔` (simple but
incomplete; idempotence as a rule is non-left-linear and breaks confluence
with untyped β), a separate level syntax with semantic equality (as in
Agda's `LevelUniv`; larger refactor), and meta-level `ℕ` indices (no
universe polymorphism).
