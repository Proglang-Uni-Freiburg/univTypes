module univTypes.Tests.Typing where

-- Example derivations for the typing rules (universe hierarchy, cumulativity,
-- level-dependent ∀/∃, ≡) and for Value. Checked by typechecking this file.

open import Relation.Binary.PropositionalEquality using (refl)
open import Data.Fin using (zero; suc)
open import univTypes.Specification

⊢Set : ∀ {n} {Γ : Context n} → Γ ⊢ `Set ⦂ `Setn (`lsuc `lzero)
⊢Set = ⊢-Setn ⊢-lzero

-- ∀ (l : Level) → Set l  :  Setω₀
level-poly : ∅ ⊢ ∀[x⦂ `Level ] `Setn (`latom (` zero)) ⦂ `Setω 0
level-poly = ⊢-∀-dep (⊢-Set<Setω ⊢-Level) (⊢-Setn (⊢-latom (⊢-` zero refl)))

-- ∀ (A : Set) → A  :  Set (lsuc lzero ⊔ lzero)
poly-type : ∅ ⊢ ∀[x⦂ `Set ] (` zero) ⦂ `Setn (`lsuc `lzero `⊔ `lzero)
poly-type = ⊢-∀ ⊢Set (⊢-` zero refl) ⊢-lzero

-- Setω₀  :  Setω₁
setω₀-in-setω₁ : ∅ ⊢ `Setω 0 ⦂ `Setω 1
setω₀-in-setω₁ = ⊢-Setω

-- ∀ (A : Setω₀) → A  :  Setω₁     (Setω levels are natural numbers: 1 ⊔ 0 = 1)
large : ∅ ⊢ ∀[x⦂ `Setω 0 ] (` zero) ⦂ `Setω 1
large = ⊢-∀ω ⊢-Setω (⊢-` zero refl)

-- Σ (A : Setω₀) A  :  Setω₁
large-sigma : ∅ ⊢ ∃[x⦂ `Setω 0 ] (` zero) ⦂ `Setω 1
large-sigma = ⊢-∃ω ⊢-Setω (⊢-` zero refl)

-- λ A. λ x. x  :  ∀ (A : Set) → A → A     (⊢-λ with domains lifted to Setω)
poly-id : ∅ ⊢ `λ[x⦂ `Set ] `λ[x⦂ ` zero ] (` zero) ⦂ ∀[x⦂ `Set ] ∀[x⦂ ` zero ] (` suc zero)
poly-id = ⊢-λ (⊢-Set<Setω ⊢Set)
            (⊢-λ (⊢-Set<Setω {l = `lzero} (⊢-` zero refl)) (⊢-` zero refl))

-- Σ (l : Level) (Set l)  :  Setω₀     (level-dependent ∃)
level-sigma : ∅ ⊢ ∃[x⦂ `Level ] `Setn (`latom (` zero)) ⦂ `Setω 0
level-sigma = ⊢-∃-dep (⊢-Set<Setω ⊢-Level) (⊢-Setn (⊢-latom (⊢-` zero refl)))

-- lzero ≡ lzero  :  Set     (Level : Set lzero)
level-eq : ∅ ⊢ `lvl `lzero `≡ `lvl `lzero ⦂ `Set
level-eq = ⊢-≡ ⊢-Level (⊢-lvl ⊢-lzero) (⊢-lvl ⊢-lzero)

-- λ l. Set (lsuc l)  :  ∀ (l : Level) → Set (lsuc (lsuc l))
lift : ∅ ⊢ `λ[x⦂ `Level ] `Setn (`lsuc (`latom (` zero))) ⦂ ∀[x⦂ `Level ] `Setn (`lsuc (`lsuc (`latom (` zero))))
lift = ⊢-λ (⊢-Set<Setω ⊢-Level) (⊢-Setn (⊢-lsuc (⊢-latom (⊢-` zero refl))))

-- Values
⊔-value : Value {n = 0} (`lzero `⊔ `lsuc `lzero)
⊔-value = val-⊔ val-lzero (val-lsuc val-lzero)

setω-value : Value {n = 0} (`Setω 3)
setω-value = val-Setω

atom-value : Value {n = 1} (`latom (` zero) `⊔ `lzero)
atom-value = val-⊔ (val-latom neu-`) val-lzero

-- (lvl lzero , tt)  :  ∃ (l : Level) → Unit; the codomain must be a type.
pair : ∅ ⊢ `lvl `lzero `, `tt ⦂ ∃[x⦂ `Level ] `Unit
pair = ⊢-, (⊢-lvl ⊢-lzero) ⊢-tt (⊢-Set<Setω ⊢-Unit)

-- Progress
open import Data.Product using () renaming (_,_ to ⟨_,_⟩)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import univTypes.Metatheory.Typing.Progress using (progress)

-- (λ l. Set l) · lzero  :  Set (lsuc lzero), and it β-reduces
app : ∅ ⊢ (`λ[x⦂ `Level ] `Setn (`latom (` zero))) · `lvl `lzero ⦂ `Setn (`lsuc (`latom (`lvl `lzero)))
app = ⊢-· (⊢-λ (⊢-Set<Setω ⊢-Level) (⊢-Setn (⊢-latom (⊢-` zero refl)))) (⊢-lvl ⊢-lzero)

app-steps : progress app ≡ inj₂ ⟨ _ , β-λ ⟩
app-steps = refl

-- ∀ (l : Level) → Set l is in normal form
level-poly-normal : progress level-poly ≡ inj₁ (val-∀ val-Level (val-Setn (val-latom neu-`)))
level-poly-normal = refl

-- True has its member; False only appears under absurd (ex falso).
trivial-true : ∅ ⊢ `trivial ⦂ `True
trivial-true = ⊢-tt

-- λ (x : False) → absurd ℕ x  :  False → ℕ
ex-falso : ∅ ⊢ `λ[x⦂ `False ] `absurd `ℕ (` zero) ⦂ ∀[x⦂ `False ] `ℕ
ex-falso = ⊢-λ (⊢-Set<Setω ⊢-False) (⊢-absurd (⊢-Set<Setω ⊢-ℕ) (⊢-` zero refl))

-- Its body is stuck: absurd of a variable is neutral.
ex-falso-normal : progress ex-falso ≡ inj₁ (val-λ val-False (val-neu (neu-absurd val-ℕ neu-`)))
ex-falso-normal = refl
