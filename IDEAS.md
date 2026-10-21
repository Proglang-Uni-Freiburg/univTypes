# Other ideas

Alternatives that were considered but not chosen. Decisions are in
`README.md`, open work in `TODO.md`.

## `Bad` predicate for level-dependent ∀

Alternative to the weakened-level formulation of `⊢-∀` (see README,
"Design: universe hierarchy").

`Bad l₂` means "the codomain level `l₂` mentions the bound variable `x`",
defined inductively over terms. A `∀`-type is small if its codomain level is
not `Bad`, and lives in `Setω` otherwise:

```agda
data Bad : Term (suc n) → Set   -- l mentions ` zero

⊢-∀  : Γ ⊢ A ⦂ Set l₁
     → Γ , A ⊢ B ⦂ Set l₂
     → ¬ Bad l₂
     → Γ ⊢ ∀[x⦂ A ] B ⦂ Set (l₁ ⊔ strengthen l₂)

⊢-∀ᵇ : Γ ⊢ A ⦂ Setω l₁
     → Γ , A ⊢ B ⦂ Set l₂
     → Bad l₂
     → Γ ⊢ ∀[x⦂ A ] B ⦂ Setω l₁
```

Compared to the chosen formulation it needs a `strengthen` function (moving
`l₂` out of the extended context, defined only when `¬ Bad l₂`) and carries
`Bad` / `¬ Bad` proofs through every lemma. Both are safe for subject
reduction for the same reason: reduction and substitution can only remove a
dependency on `x`, never create one, and a type that drops from `Setω` to
`Set` is still accepted through `Set l ≤ Setω lzero`.
