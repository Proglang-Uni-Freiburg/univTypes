module univTypes.Normalisation.LogRel.LevelValue where

open import Data.Nat using (ℕ; zero; suc; _⊔_)
open import Data.Nat.Properties using (m≤n⇒m⊔n≡n; n≤1+n)
  renaming (⊔-assoc to ⊔ℕ-assoc; ⊔-comm to ⊔ℕ-comm; ⊔-idem to ⊔ℕ-idem; ⊔-identityʳ to ⊔ℕ-identityʳ)
open import Data.Fin using (Fin; zero; suc)
open import Data.Product using (Σ; _×_; ∃-syntax) renaming (_,_ to ⟨_,_⟩)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

open import univTypes.Specification
open import univTypes.Metatheory.Syntax.Substitution using (wk-extᵣ-fusion; fusion-∘ᵣᵣ; _∘ᵣᵣ_)
open import univTypes.Metatheory.Confluence.Conversion using (↪~*-map; ↪-ren; ≈-ren)
open import univTypes.Metatheory.Confluence.Modulo using (confluence-modulo; ↪*→↪~*)
open import univTypes.Metatheory.Levels.Equality using (~-ren)
open import univTypes.Normalisation.NormalForms using (~-Value; Value-↪~*)
open import univTypes.Normalisation.SN.Inductive using (SN; nf)
open import univTypes.Normalisation.SN.Properties using (SN-ren; ren-id')

-- Semantic values of level expressions, for the strata of universes.
--
-- A level denotes the value of its normal form, with every neutral atom
-- counted as 0. This is sound for the logical relation: typing only uses
-- level equations valid for every value of the atoms, and a substitution
-- replaces an atom before it is evaluated.
--
-- The universes use the value after one weakening (_⟦≡⟧⁺_). Then removing a
-- weakening again is a renaming (one that sends the fresh variable anywhere),
-- which exists because the weakened scope is never empty. This is needed for
-- the codomain level of ⊢-∀, which is only known under the binder.

eval : ∀ {n} → Lvl n → ℕ
eval `lzero      = 0
eval (`lsuc l)   = suc (eval l)
eval (l₁ `⊔ l₂)  = eval l₁ ⊔ eval l₂
eval (`latom _)  = 0

eval-~ : ∀ {n} {l l' : Lvl n} → l ~ l' → eval l ≡ eval l'
eval-~ ~-refl          = refl
eval-~ (~-sym p)       = sym (eval-~ p)
eval-~ (~-trans p q)   = trans (eval-~ p) (eval-~ q)
eval-~ (⊔-assoc {l₁ = l₁} {l₂} {l₃}) = ⊔ℕ-assoc (eval l₁) (eval l₂) (eval l₃)
eval-~ (⊔-comm {l₁ = l₁} {l₂}) = ⊔ℕ-comm (eval l₁) (eval l₂)
eval-~ (⊔-idem {l = l}) = ⊔ℕ-idem (eval l)
eval-~ (⊔-lzero {l = l}) = ⊔ℕ-identityʳ (eval l)
eval-~ lsuc-⊔          = refl
eval-~ (⊔-lsuc {l = l}) = m≤n⇒m⊔n≡n (n≤1+n (eval l))
eval-~ (~-latom _)     = refl
eval-~ (~-lsuc p)      = cong suc (eval-~ p)
eval-~ (~-⊔ p q)       = cong₂ _⊔_ (eval-~ p) (eval-~ q)

eval-ren : ∀ {m n} (ρ : Ren m n) (l : Lvl m) → eval (ren ρ l) ≡ eval l
eval-ren ρ `lzero     = refl
eval-ren ρ (`lsuc l)  = cong suc (eval-ren ρ l)
eval-ren ρ (l₁ `⊔ l₂) = cong₂ _⊔_ (eval-ren ρ l₁) (eval-ren ρ l₂)
eval-ren ρ (`latom _) = refl

mutual
  Value-ren : ∀ {s m n} {v : Tm s m} (ρ : Ren m n) → Value v → Value (ren ρ v)
  Value-ren ρ (val-λ a v)   = val-λ (Value-ren ρ a) (Value-ren (extᵣ ρ) v)
  Value-ren ρ (val-∀ a b)   = val-∀ (Value-ren ρ a) (Value-ren (extᵣ ρ) b)
  Value-ren ρ val-Setω      = val-Setω
  Value-ren ρ (val-Setn v)  = val-Setn (Value-ren ρ v)
  Value-ren ρ val-Level     = val-Level
  Value-ren ρ (val-lvl v)   = val-lvl (Value-ren ρ v)
  Value-ren ρ (val-latom n) = val-latom (Neutral-ren ρ n)
  Value-ren ρ val-lzero     = val-lzero
  Value-ren ρ (val-lsuc v)  = val-lsuc (Value-ren ρ v)
  Value-ren ρ (val-⊔ a b)   = val-⊔ (Value-ren ρ a) (Value-ren ρ b)
  Value-ren ρ (val-neu n)   = val-neu (Neutral-ren ρ n)
  Value-ren ρ (val-∃ a b)   = val-∃ (Value-ren ρ a) (Value-ren (extᵣ ρ) b)
  Value-ren ρ (val-, a b)   = val-, (Value-ren ρ a) (Value-ren ρ b)
  Value-ren ρ (val-≡ a b)   = val-≡ (Value-ren ρ a) (Value-ren ρ b)
  Value-ren ρ val-refl      = val-refl
  Value-ren ρ val-tt        = val-tt
  Value-ren ρ val-Unit      = val-Unit
  Value-ren ρ val-ℕ         = val-ℕ
  Value-ren ρ val-zero      = val-zero
  Value-ren ρ (val-suc v)   = val-suc (Value-ren ρ v)
  Value-ren ρ val-False     = val-False

  Neutral-ren : ∀ {m n} {e : Term m} (ρ : Ren m n) → Neutral e → Neutral (ren ρ e)
  Neutral-ren ρ neu-`             = neu-`
  Neutral-ren ρ (neu-· n v)       = neu-· (Neutral-ren ρ n) (Value-ren ρ v)
  Neutral-ren ρ (neu-proj₁ n)     = neu-proj₁ (Neutral-ren ρ n)
  Neutral-ren ρ (neu-proj₂ n)     = neu-proj₂ (Neutral-ren ρ n)
  Neutral-ren ρ (neu-subst v n w) = neu-subst (Value-ren (extᵣ ρ) v) (Neutral-ren ρ n) (Value-ren ρ w)
  Neutral-ren ρ (neu-natrec a b c n) =
    neu-natrec (Value-ren ρ a) (Value-ren ρ b) (Value-ren ρ c) (Neutral-ren ρ n)
  Neutral-ren ρ (neu-absurd a n) = neu-absurd (Value-ren ρ a) (Neutral-ren ρ n)

-- The value of a level ------------------------------------------------------------

infix 4 _⟦≡⟧_ _⟦≡⟧⁺_

_⟦≡⟧_ : ∀ {n} → Lvl n → ℕ → Set
l ⟦≡⟧ j = ∃[ v ] l ↪~* v × Value v × eval v ≡ j

-- Convertible levels reach normal forms of the same value (confluence).
⟦≡⟧-≈ : ∀ {n} {l l' : Lvl n} {j} → l ≈ l' → l ⟦≡⟧ j → l' ⟦≡⟧ j
⟦≡⟧-≈ (mk-≈ w p q) ⟨ v , ⟨ r , ⟨ V , ev ⟩ ⟩ ⟩ with confluence-modulo r p
... | ⟨ z , ⟨ vz , wz ⟩ ⟩ =
  let v~z = Value-↪~* V vz
  in ⟨ z , ⟨ ↪~*-trans q wz , ⟨ ~-Value v~z V , trans (sym (eval-~ v~z)) ev ⟩ ⟩ ⟩

⟦≡⟧-unique : ∀ {n} {l : Lvl n} {j j'} → l ⟦≡⟧ j → l ⟦≡⟧ j' → j ≡ j'
⟦≡⟧-unique ⟨ v₁ , ⟨ r₁ , ⟨ V₁ , e₁ ⟩ ⟩ ⟩ ⟨ v₂ , ⟨ r₂ , ⟨ V₂ , e₂ ⟩ ⟩ ⟩ with confluence-modulo r₁ r₂
... | ⟨ z , ⟨ p , q ⟩ ⟩ =
  trans (sym e₁) (trans (eval-~ (Value-↪~* V₁ p)) (trans (sym (eval-~ (Value-↪~* V₂ q))) e₂))

⟦≡⟧-ren : ∀ {m n} {l : Lvl m} {j} (ρ : Ren m n) → l ⟦≡⟧ j → ren ρ l ⟦≡⟧ j
⟦≡⟧-ren ρ ⟨ v , ⟨ r , ⟨ V , ev ⟩ ⟩ ⟩ =
  ⟨ ren ρ v , ⟨ ↪~*-map (ren ρ) (↪-ren ρ) (~-ren ρ) r , ⟨ Value-ren ρ V , trans (eval-ren ρ v) ev ⟩ ⟩ ⟩

-- The value after one weakening ------------------------------------------------------

_⟦≡⟧⁺_ : ∀ {n} → Lvl n → ℕ → Set
l ⟦≡⟧⁺ j = ren wk l ⟦≡⟧ j

⟦≡⟧⁺-≈ : ∀ {n} {l l' : Lvl n} {j} → l ≈ l' → l ⟦≡⟧⁺ j → l' ⟦≡⟧⁺ j
⟦≡⟧⁺-≈ eq x = ⟦≡⟧-≈ (≈-ren wk eq) x

⟦≡⟧⁺-unique : ∀ {n} {l l' : Lvl n} {j j'} → l ≈ l' → l ⟦≡⟧⁺ j → l' ⟦≡⟧⁺ j' → j ≡ j'
⟦≡⟧⁺-unique eq x y = ⟦≡⟧-unique (⟦≡⟧⁺-≈ eq x) y

⟦≡⟧⁺-ren : ∀ {m n} {l : Lvl m} {j} (ρ : Ren m n) → l ⟦≡⟧⁺ j → ren ρ l ⟦≡⟧⁺ j
⟦≡⟧⁺-ren {l = l} {j} ρ x = subst (_⟦≡⟧ j) (sym (wk-extᵣ-fusion ρ l)) (⟦≡⟧-ren (extᵣ ρ) x)

-- Removing a weakening.
⟦≡⟧⁺-str : ∀ {n} {l : Lvl n} {j} → ren wk l ⟦≡⟧⁺ j → l ⟦≡⟧⁺ j
⟦≡⟧⁺-str {l = l} {j} x = subst (_⟦≡⟧ j) eq (⟦≡⟧-ren π x)
  where
  π : ∀ {n} → Ren (suc (suc n)) (suc n)
  π zero    = zero
  π (suc x) = x
  eq : ren π (ren wk (ren wk l)) ≡ ren wk l
  eq = trans (fusion-∘ᵣᵣ π wk (ren wk l)) (ren-id' (π ∘ᵣᵣ wk) (λ _ → refl) (ren wk l))

⟦≡⟧⁺-lzero : ∀ {n} → `lzero {n} ⟦≡⟧⁺ 0
⟦≡⟧⁺-lzero = ⟨ `lzero , ⟨ ↪~*-refl , ⟨ val-lzero , refl ⟩ ⟩ ⟩

⟦≡⟧⁺-lsuc : ∀ {n} {l : Lvl n} {j} → l ⟦≡⟧⁺ j → `lsuc l ⟦≡⟧⁺ suc j
⟦≡⟧⁺-lsuc ⟨ v , ⟨ r , ⟨ V , ev ⟩ ⟩ ⟩ =
  ⟨ `lsuc v , ⟨ ↪~*-map `lsuc ξ-lsuc ~-lsuc r , ⟨ val-lsuc V , cong suc ev ⟩ ⟩ ⟩

⟦≡⟧⁺-⊔ : ∀ {n} {l₁ l₂ : Lvl n} {j₁ j₂} → l₁ ⟦≡⟧⁺ j₁ → l₂ ⟦≡⟧⁺ j₂ → (l₁ `⊔ l₂) ⟦≡⟧⁺ (j₁ ⊔ j₂)
⟦≡⟧⁺-⊔ {l₂ = l₂} ⟨ v₁ , ⟨ r₁ , ⟨ V₁ , e₁ ⟩ ⟩ ⟩ ⟨ v₂ , ⟨ r₂ , ⟨ V₂ , e₂ ⟩ ⟩ ⟩ =
  ⟨ v₁ `⊔ v₂
  , ⟨ ↪~*-trans (↪~*-map (_`⊔ ren wk l₂) ξ-⊔₁ (λ p → ~-⊔ p ~-refl) r₁)
                (↪~*-map (v₁ `⊔_) ξ-⊔₂ (λ p → ~-⊔ ~-refl p) r₂)
    , ⟨ val-⊔ V₁ V₂ , cong₂ _⊔_ e₁ e₂ ⟩ ⟩ ⟩

-- Every SN level has a value.
SN→⟦≡⟧⁺ : ∀ {n} {l : Lvl n} → SN l → Σ ℕ (λ j → l ⟦≡⟧⁺ j)
SN→⟦≡⟧⁺ s with nf (SN-ren wk s)
... | ⟨ v , ⟨ r , V ⟩ ⟩ = ⟨ eval v , ⟨ v , ⟨ ↪*→↪~* r , ⟨ V , refl ⟩ ⟩ ⟩ ⟩
