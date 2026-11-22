module univTypes.Metatheory.Typing.Progress where

open import Data.Empty using (⊥)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; suc)
open import Data.Product renaming (_,_ to ⟨_,_⟩)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym; cong)

open import univTypes.Specification
open import univTypes.Metatheory.Confluence.Conversion using (≈-refl; ≈-sym; ≈-trans)
open import univTypes.Metatheory.Levels.Equality using (~→≋; _≋_)
open _≋_

-- Progress for open terms: a well-typed term is in normal form (Value) or
-- reduces. Since ↪ is full reduction, Value describes normal forms, and
-- Neutral the stuck terms (a variable applied to / projected / substituted
-- along normal forms).

--------------------------------------------------------------------------------

-- Heads of types. Neither reduction nor level equality changes the outermost
-- constructor of a type former, so convertible types with such a
-- constructor have the same head. (Setn and Setω share a head: the
-- cumulativity rules move between them.)

data Head : Set where
  h∀ h∃ h≡ hSet hLevel hUnit : Head
  hℕ : Head
  hFalse : Head

head : ∀ {n} → Term n → Maybe Head
head (∀[x⦂ _ ] _) = just h∀
head (∃[x⦂ _ ] _) = just h∃
head (_ `≡ _)     = just h≡
head (`Setn _)    = just hSet
head (`Setω _)    = just hSet
head `Level       = just hLevel
head `Unit        = just hUnit
head `ℕ           = just hℕ
head `False       = just hFalse
head _            = nothing

↪-head : ∀ {n} {t t' : Term n} {h} → t ↪ t' → head t ≡ just h → head t' ≡ just h
↪-head (ξ-∀₁ _)    p = p
↪-head (ξ-∀₂ _)    p = p
↪-head (ξ-∃₁ _)    p = p
↪-head (ξ-∃₂ _)    p = p
↪-head (ξ-≡₁ _)    p = p
↪-head (ξ-≡₂ _)    p = p
↪-head (ξ-Setn _)  p = p
↪-head β-λ         ()
↪-head (ξ-λ _)     ()
↪-head (ξ-λ₁ _)    ()
↪-head (ξ-·₁ _)    ()
↪-head (ξ-·₂ _)    ()
↪-head β-proj₁     ()
↪-head β-proj₂     ()
↪-head β-subst     ()
↪-head (ξ-proj₁ _) ()
↪-head (ξ-proj₂ _) ()
↪-head (ξ-,₁ _)    ()
↪-head (ξ-,₂ _)    ()
↪-head (ξ-subst₁ _) ()
↪-head (ξ-subst₂ _) ()
↪-head (ξ-subst₃ _) ()
↪-head (ξ-lvl _)   ()
↪-head (ξ-suc _)   ()
↪-head β-natrec-zero ()
↪-head β-natrec-suc ()
↪-head (ξ-natrec₁ _) ()
↪-head (ξ-natrec₂ _) ()
↪-head (ξ-natrec₃ _) ()
↪-head (ξ-natrec₄ _) ()
↪-head (ξ-absurd₁ _) ()
↪-head (ξ-absurd₂ _) ()

~-head : ∀ {n} {t t' : Term n} {h} → t ~ t' → head t ≡ just h → head t' ≡ just h
~-head q p with ~→≋ q
... | ≋-∀ _ _ = p
... | ≋-∃ _ _ = p
... | ≋-≡ _ _ = p
... | ≋-Setn _ = p
... | ≋-Setω = p
... | ≋-Level = p
... | ≋-`Unit = p
... | ≋-ℕ = p
... | ≋-False = p
~-head _ () | ≋-`
~-head _ () | ≋-λ _ _
~-head _ () | ≋-· _ _
~-head _ () | ≋-lvl _
~-head _ () | ≋-, _ _
~-head _ () | ≋-proj₁ _
~-head _ () | ≋-proj₂ _
~-head _ () | ≋-`refl
~-head _ () | ≋-subst _ _ _
~-head _ () | ≋-`tt
~-head _ () | ≋-zero
~-head _ () | ≋-suc _
~-head _ () | ≋-natrec _ _ _ _
~-head _ () | ≋-absurd _ _

↪~*-head : ∀ {n} {t t' : Term n} {h} → t ↪~* t' → head t ≡ just h → head t' ≡ just h
↪~*-head ↪~*-refl                p = p
↪~*-head (↪~*-step (↪~-↪ r) rs) p = ↪~*-head rs (↪-head r p)
↪~*-head (↪~*-step (↪~-~ q) rs) p = ↪~*-head rs (~-head q p)

≈-head : ∀ {n} {t t' : Term n} {h h'} → t ≈ t' → head t ≡ just h → head t' ≡ just h' → h ≡ h'
≈-head (mk-≈ _ p q) ht ht' with trans (sym (↪~*-head p ht)) (↪~*-head q ht')
... | refl = refl

--------------------------------------------------------------------------------

-- Canonical forms. The normal forms that are not neutral are introduction
-- forms; each determines the head of its type.

data Canonical {n} : Head → Term n → Set where
  can-λ     : ∀ {A : Term n} {e : Term (suc n)} → Canonical h∀ (`λ[x⦂ A ] e)
  can-,     : ∀ {e₁ e₂ : Term n} → Canonical h∃ (e₁ `, e₂)
  can-refl  : Canonical h≡ `refl
  can-lvl   : ∀ {l : Lvl n} → Canonical hLevel (`lvl l)
  can-tt    : Canonical hUnit `tt
  can-∀     : ∀ {t₁ : Term n} {t₂} → Canonical hSet (∀[x⦂ t₁ ] t₂)
  can-∃     : ∀ {t₁ : Term n} {t₂} → Canonical hSet (∃[x⦂ t₁ ] t₂)
  can-≡     : ∀ {e₁ e₂ : Term n} → Canonical hSet (e₁ `≡ e₂)
  can-Setn  : ∀ {l : Lvl n} → Canonical hSet (`Setn l)
  can-Setω  : ∀ {l : ℕ} → Canonical hSet (`Setω l)
  can-Level : Canonical hSet `Level
  can-Unit  : Canonical hSet `Unit
  can-ℕ     : Canonical hSet `ℕ
  can-zero  : Canonical hℕ `zero
  can-suc   : ∀ {k : Term n} → Canonical hℕ (`suc k)
  can-False : Canonical hSet `False

-- The type of an introduction form is convertible to a type with the
-- matching head.
typed-canonical : ∀ {n} {Γ : Context n} {e T : Term n} {h}
  → Γ ⊢ e ⦂ T
  → Canonical h e
  → ∃[ T' ] T ≈ T' × head T' ≡ just h
typed-canonical (⊢-λ _ _)       can-λ     = ⟨ _ , ⟨ ≈-refl , refl ⟩ ⟩
typed-canonical (⊢-, _ _ _)     can-,     = ⟨ _ , ⟨ ≈-refl , refl ⟩ ⟩
typed-canonical (⊢-refl _)      can-refl  = ⟨ _ , ⟨ ≈-refl , refl ⟩ ⟩
typed-canonical (⊢-lvl _)       can-lvl   = ⟨ _ , ⟨ ≈-refl , refl ⟩ ⟩
typed-canonical (⊢-∀ _ _ _)     can-∀     = ⟨ _ , ⟨ ≈-refl , refl ⟩ ⟩
typed-canonical (⊢-∀ω _ _)      can-∀     = ⟨ _ , ⟨ ≈-refl , refl ⟩ ⟩
typed-canonical (⊢-∀-dep _ _)   can-∀     = ⟨ _ , ⟨ ≈-refl , refl ⟩ ⟩
typed-canonical (⊢-∃ _ _ _)     can-∃     = ⟨ _ , ⟨ ≈-refl , refl ⟩ ⟩
typed-canonical (⊢-∃ω _ _)      can-∃     = ⟨ _ , ⟨ ≈-refl , refl ⟩ ⟩
typed-canonical (⊢-∃-dep _ _)   can-∃     = ⟨ _ , ⟨ ≈-refl , refl ⟩ ⟩
typed-canonical (⊢-≡ _ _ _)     can-≡     = ⟨ _ , ⟨ ≈-refl , refl ⟩ ⟩
typed-canonical (⊢-Setn _)      can-Setn  = ⟨ _ , ⟨ ≈-refl , refl ⟩ ⟩
typed-canonical ⊢-Setω          can-Setω  = ⟨ _ , ⟨ ≈-refl , refl ⟩ ⟩
typed-canonical ⊢-Level         can-Level = ⟨ _ , ⟨ ≈-refl , refl ⟩ ⟩
typed-canonical ⊢-tt            can-tt    = ⟨ _ , ⟨ ≈-refl , refl ⟩ ⟩
typed-canonical ⊢-Unit          can-Unit  = ⟨ _ , ⟨ ≈-refl , refl ⟩ ⟩
typed-canonical ⊢-ℕ             can-ℕ     = ⟨ _ , ⟨ ≈-refl , refl ⟩ ⟩
typed-canonical ⊢-zero          can-zero  = ⟨ _ , ⟨ ≈-refl , refl ⟩ ⟩
typed-canonical (⊢-suc _)       can-suc   = ⟨ _ , ⟨ ≈-refl , refl ⟩ ⟩
typed-canonical ⊢-False         can-False = ⟨ _ , ⟨ ≈-refl , refl ⟩ ⟩
typed-canonical (⊢-≈ T≈T₁ ⊢e) c with typed-canonical ⊢e c
... | ⟨ T' , ⟨ T≈T' , hT' ⟩ ⟩ = ⟨ T' , ⟨ ≈-trans (≈-sym T≈T₁) T≈T' , hT' ⟩ ⟩
typed-canonical (⊢-Set<Setω ⊢e) c with typed-canonical ⊢e c
... | ⟨ T' , ⟨ Set≈T' , hT' ⟩ ⟩ = ⟨ _ , ⟨ ≈-refl , cong just (≈-head Set≈T' refl hT') ⟩ ⟩

-- An introduction form typed at head h is one for h.
align : ∀ {n} {Γ : Context n} {e T : Term n} {h h'}
  → Γ ⊢ e ⦂ T → head T ≡ just h → Canonical h' e → Canonical h e
align ⊢e hT c with typed-canonical ⊢e c
... | ⟨ _ , ⟨ T≈T' , hT' ⟩ ⟩ with ≈-head T≈T' hT hT'
... | refl = c

canonical : ∀ {n} {Γ : Context n} {e T : Term n} {h}
  → Γ ⊢ e ⦂ T → head T ≡ just h → Value e → Neutral e ⊎ Canonical h e
canonical _  _  (val-neu n)   = inj₁ n
canonical ⊢e hT (val-λ _ _)   = inj₂ (align ⊢e hT can-λ)
canonical ⊢e hT (val-, _ _)   = inj₂ (align ⊢e hT can-,)
canonical ⊢e hT val-refl      = inj₂ (align ⊢e hT can-refl)
canonical ⊢e hT (val-lvl _)   = inj₂ (align ⊢e hT can-lvl)
canonical ⊢e hT (val-∀ _ _)   = inj₂ (align ⊢e hT can-∀)
canonical ⊢e hT (val-∃ _ _)   = inj₂ (align ⊢e hT can-∃)
canonical ⊢e hT (val-≡ _ _)   = inj₂ (align ⊢e hT can-≡)
canonical ⊢e hT (val-Setn _)  = inj₂ (align ⊢e hT can-Setn)
canonical ⊢e hT val-Setω      = inj₂ (align ⊢e hT can-Setω)
canonical ⊢e hT val-Level     = inj₂ (align ⊢e hT can-Level)
canonical ⊢e hT val-tt        = inj₂ (align ⊢e hT can-tt)
canonical ⊢e hT val-Unit      = inj₂ (align ⊢e hT can-Unit)
canonical ⊢e hT val-ℕ         = inj₂ (align ⊢e hT can-ℕ)
canonical ⊢e hT val-zero      = inj₂ (align ⊢e hT can-zero)
canonical ⊢e hT (val-suc _)   = inj₂ (align ⊢e hT can-suc)
canonical ⊢e hT val-False     = inj₂ (align ⊢e hT can-False)

--------------------------------------------------------------------------------

-- Progress.

Progress : ∀ {s n} → Tm s n → Set
Progress e = Value e ⊎ ∃[ e' ] e ↪ e'

mutual
  progress : ∀ {n} {Γ : Context n} {e t : Term n} → Γ ⊢ e ⦂ t → Progress e
  progress (⊢-` x _) = inj₁ (val-neu neu-`)
  progress (⊢-λ ⊢A ⊢e) with progress ⊢A | progress ⊢e
  ... | inj₂ ⟨ _ , r ⟩ | _              = inj₂ ⟨ _ , ξ-λ₁ r ⟩
  ... | inj₁ _         | inj₂ ⟨ _ , r ⟩ = inj₂ ⟨ _ , ξ-λ r ⟩
  ... | inj₁ a         | inj₁ v         = inj₁ (val-λ a v)
  progress (⊢-· ⊢e₁ ⊢e₂) with progress ⊢e₁ | progress ⊢e₂
  ... | inj₂ ⟨ _ , r ⟩ | _              = inj₂ ⟨ _ , ξ-·₁ r ⟩
  ... | inj₁ _         | inj₂ ⟨ _ , r ⟩ = inj₂ ⟨ _ , ξ-·₂ r ⟩
  ... | inj₁ v₁        | inj₁ v₂ with canonical ⊢e₁ refl v₁
  ...   | inj₁ n     = inj₁ (val-neu (neu-· n v₂))
  ...   | inj₂ can-λ = inj₂ ⟨ _ , β-λ ⟩
  progress (⊢-∀ ⊢t₁ ⊢t₂ _)   = progress-∀ (progress ⊢t₁) (progress ⊢t₂)
  progress (⊢-∀ω ⊢t₁ ⊢t₂)    = progress-∀ (progress ⊢t₁) (progress ⊢t₂)
  progress (⊢-∀-dep ⊢t₁ ⊢t₂) = progress-∀ (progress ⊢t₁) (progress ⊢t₂)
  progress (⊢-≈ _ ⊢e) = progress ⊢e
  progress (⊢-∃ ⊢t₁ ⊢t₂ _)   = progress-∃ (progress ⊢t₁) (progress ⊢t₂)
  progress (⊢-∃ω ⊢t₁ ⊢t₂)    = progress-∃ (progress ⊢t₁) (progress ⊢t₂)
  progress (⊢-∃-dep ⊢t₁ ⊢t₂) = progress-∃ (progress ⊢t₁) (progress ⊢t₂)
  progress (⊢-, ⊢e₁ ⊢e₂ _) with progress ⊢e₁ | progress ⊢e₂
  ... | inj₂ ⟨ _ , r ⟩ | _              = inj₂ ⟨ _ , ξ-,₁ r ⟩
  ... | inj₁ _         | inj₂ ⟨ _ , r ⟩ = inj₂ ⟨ _ , ξ-,₂ r ⟩
  ... | inj₁ v₁        | inj₁ v₂        = inj₁ (val-, v₁ v₂)
  progress (⊢-proj₁ ⊢e) with progress ⊢e
  ... | inj₂ ⟨ _ , r ⟩ = inj₂ ⟨ _ , ξ-proj₁ r ⟩
  ... | inj₁ v with canonical ⊢e refl v
  ...   | inj₁ n     = inj₁ (val-neu (neu-proj₁ n))
  ...   | inj₂ can-, = inj₂ ⟨ _ , β-proj₁ ⟩
  progress (⊢-proj₂ ⊢e) with progress ⊢e
  ... | inj₂ ⟨ _ , r ⟩ = inj₂ ⟨ _ , ξ-proj₂ r ⟩
  ... | inj₁ v with canonical ⊢e refl v
  ...   | inj₁ n     = inj₁ (val-neu (neu-proj₂ n))
  ...   | inj₂ can-, = inj₂ ⟨ _ , β-proj₂ ⟩
  progress (⊢-≡ _ ⊢e₁ ⊢e₂) with progress ⊢e₁ | progress ⊢e₂
  ... | inj₂ ⟨ _ , r ⟩ | _              = inj₂ ⟨ _ , ξ-≡₁ r ⟩
  ... | inj₁ _         | inj₂ ⟨ _ , r ⟩ = inj₂ ⟨ _ , ξ-≡₂ r ⟩
  ... | inj₁ v₁        | inj₁ v₂        = inj₁ (val-≡ v₁ v₂)
  progress (⊢-refl _) = inj₁ val-refl
  progress (⊢-subst ⊢t _ _ ⊢e₁ ⊢e₂) with progress ⊢t | progress ⊢e₁ | progress ⊢e₂
  ... | inj₂ ⟨ _ , r ⟩ | _              | _              = inj₂ ⟨ _ , ξ-subst₁ r ⟩
  ... | inj₁ _         | inj₂ ⟨ _ , r ⟩ | _              = inj₂ ⟨ _ , ξ-subst₂ r ⟩
  ... | inj₁ _         | inj₁ _         | inj₂ ⟨ _ , r ⟩ = inj₂ ⟨ _ , ξ-subst₃ r ⟩
  ... | inj₁ vt        | inj₁ v₁        | inj₁ v₂ with canonical ⊢e₁ refl v₁
  ...   | inj₁ n        = inj₁ (val-neu (neu-subst vt n v₂))
  ...   | inj₂ can-refl = inj₂ ⟨ _ , β-subst ⟩
  progress (⊢-Setn ⊢l) with progressₗ ⊢l
  ... | inj₁ v         = inj₁ (val-Setn v)
  ... | inj₂ ⟨ _ , r ⟩ = inj₂ ⟨ _ , ξ-Setn r ⟩
  progress ⊢-Setω = inj₁ val-Setω
  progress (⊢-lvl ⊢l) with progressₗ ⊢l
  ... | inj₁ v         = inj₁ (val-lvl v)
  ... | inj₂ ⟨ _ , r ⟩ = inj₂ ⟨ _ , ξ-lvl r ⟩
  progress ⊢-Level = inj₁ val-Level
  progress (⊢-Set<Setω ⊢e) = progress ⊢e
  progress ⊢-tt = inj₁ val-tt
  progress ⊢-Unit = inj₁ val-Unit
  progress ⊢-ℕ = inj₁ val-ℕ
  progress ⊢-False = inj₁ val-False
  progress (⊢-absurd ⊢P ⊢e) with progress ⊢P | progress ⊢e
  ... | inj₂ ⟨ _ , r ⟩ | _              = inj₂ ⟨ _ , ξ-absurd₁ r ⟩
  ... | inj₁ _         | inj₂ ⟨ _ , r ⟩ = inj₂ ⟨ _ , ξ-absurd₂ r ⟩
  ... | inj₁ vP        | inj₁ ve with canonical ⊢e refl ve
  ...   | inj₁ n  = inj₁ (val-neu (neu-absurd vP n))
  ...   | inj₂ ()
  progress ⊢-zero = inj₁ val-zero
  progress (⊢-suc ⊢k) with progress ⊢k
  ... | inj₁ v         = inj₁ (val-suc v)
  ... | inj₂ ⟨ _ , r ⟩ = inj₂ ⟨ _ , ξ-suc r ⟩
  progress (⊢-natrec ⊢P ⊢z ⊢s ⊢t) =
    progress-natrec ⊢t (progress ⊢P) (progress ⊢z) (progress ⊢s) (progress ⊢t)
  progress (⊢-natrecω ⊢P ⊢z ⊢s ⊢t) =
    progress-natrec ⊢t (progress ⊢P) (progress ⊢z) (progress ⊢s) (progress ⊢t)

  progressₗ : ∀ {n} {Γ : Context n} {l : Lvl n} → Γ ⊢ₗ l → Progress l
  progressₗ (⊢-latom ⊢e) with progress ⊢e
  ... | inj₂ ⟨ _ , r ⟩ = inj₂ ⟨ _ , ξ-latom r ⟩
  ... | inj₁ v with canonical ⊢e refl v
  ...   | inj₁ n       = inj₁ (val-latom n)
  ...   | inj₂ can-lvl = inj₂ ⟨ _ , β-latom ⟩
  progressₗ ⊢-lzero = inj₁ val-lzero
  progressₗ (⊢-lsuc ⊢l) with progressₗ ⊢l
  ... | inj₁ v         = inj₁ (val-lsuc v)
  ... | inj₂ ⟨ _ , r ⟩ = inj₂ ⟨ _ , ξ-lsuc r ⟩
  progressₗ (⊢-⊔ ⊢l₁ ⊢l₂) with progressₗ ⊢l₁ | progressₗ ⊢l₂
  ... | inj₂ ⟨ _ , r ⟩ | _              = inj₂ ⟨ _ , ξ-⊔₁ r ⟩
  ... | inj₁ _         | inj₂ ⟨ _ , r ⟩ = inj₂ ⟨ _ , ξ-⊔₂ r ⟩
  ... | inj₁ v₁        | inj₁ v₂        = inj₁ (val-⊔ v₁ v₂)

  private
    progress-∀ : ∀ {n} {t₁ : Term n} {t₂ : Term (suc n)}
      → Progress t₁ → Progress t₂ → Progress (∀[x⦂ t₁ ] t₂)
    progress-∀ (inj₂ ⟨ _ , r ⟩) _                = inj₂ ⟨ _ , ξ-∀₁ r ⟩
    progress-∀ (inj₁ _)         (inj₂ ⟨ _ , r ⟩) = inj₂ ⟨ _ , ξ-∀₂ r ⟩
    progress-∀ (inj₁ v₁)        (inj₁ v₂)        = inj₁ (val-∀ v₁ v₂)

    progress-∃ : ∀ {n} {t₁ : Term n} {t₂ : Term (suc n)}
      → Progress t₁ → Progress t₂ → Progress (∃[x⦂ t₁ ] t₂)
    progress-∃ (inj₂ ⟨ _ , r ⟩) _                = inj₂ ⟨ _ , ξ-∃₁ r ⟩
    progress-∃ (inj₁ _)         (inj₂ ⟨ _ , r ⟩) = inj₂ ⟨ _ , ξ-∃₂ r ⟩
    progress-∃ (inj₁ v₁)        (inj₁ v₂)        = inj₁ (val-∃ v₁ v₂)

    progress-natrec : ∀ {n} {Γ : Context n} {P z s t : Term n}
      → Γ ⊢ t ⦂ `ℕ → Progress P → Progress z → Progress s → Progress t
      → Progress (`natrec P z s t)
    progress-natrec _ (inj₂ ⟨ _ , r ⟩) _ _ _ = inj₂ ⟨ _ , ξ-natrec₁ r ⟩
    progress-natrec _ (inj₁ _) (inj₂ ⟨ _ , r ⟩) _ _ = inj₂ ⟨ _ , ξ-natrec₂ r ⟩
    progress-natrec _ (inj₁ _) (inj₁ _) (inj₂ ⟨ _ , r ⟩) _ = inj₂ ⟨ _ , ξ-natrec₃ r ⟩
    progress-natrec _ (inj₁ _) (inj₁ _) (inj₁ _) (inj₂ ⟨ _ , r ⟩) = inj₂ ⟨ _ , ξ-natrec₄ r ⟩
    progress-natrec ⊢t (inj₁ vP) (inj₁ vz) (inj₁ vs) (inj₁ vt) with canonical ⊢t refl vt
    ... | inj₁ n        = inj₁ (val-neu (neu-natrec vP vz vs n))
    ... | inj₂ can-zero = inj₂ ⟨ _ , β-natrec-zero ⟩
    ... | inj₂ can-suc  = inj₂ ⟨ _ , β-natrec-suc ⟩

--------------------------------------------------------------------------------

-- Values are normal forms: they do not reduce. With progress, a well-typed
-- term is a Value exactly when it does not reduce.

mutual
  value-normal : ∀ {s n} {e e' : Tm s n} → Value e → e ↪ e' → ⊥
  value-normal (val-λ _ v)    (ξ-λ r)    = value-normal v r
  value-normal (val-λ a _)    (ξ-λ₁ r)   = value-normal a r
  value-normal (val-∀ v _)    (ξ-∀₁ r)   = value-normal v r
  value-normal (val-∀ _ v)    (ξ-∀₂ r)   = value-normal v r
  value-normal (val-Setn v)   (ξ-Setn r) = value-normal v r
  value-normal (val-lvl v)    (ξ-lvl r)  = value-normal v r
  value-normal (val-latom n)  (ξ-latom r) = neutral-normal n r
  value-normal (val-latom ()) β-latom
  value-normal (val-lsuc v)   (ξ-lsuc r) = value-normal v r
  value-normal (val-⊔ v _)    (ξ-⊔₁ r)   = value-normal v r
  value-normal (val-⊔ _ v)    (ξ-⊔₂ r)   = value-normal v r
  value-normal (val-neu n)    r          = neutral-normal n r
  value-normal (val-∃ v _)    (ξ-∃₁ r)   = value-normal v r
  value-normal (val-∃ _ v)    (ξ-∃₂ r)   = value-normal v r
  value-normal (val-, v _)    (ξ-,₁ r)   = value-normal v r
  value-normal (val-, _ v)    (ξ-,₂ r)   = value-normal v r
  value-normal (val-≡ v _)    (ξ-≡₁ r)   = value-normal v r
  value-normal (val-≡ _ v)    (ξ-≡₂ r)   = value-normal v r
  value-normal (val-suc v)    (ξ-suc r)  = value-normal v r

  neutral-normal : ∀ {n} {e e' : Term n} → Neutral e → e ↪ e' → ⊥
  neutral-normal (neu-· () _)        β-λ
  neutral-normal (neu-· n _)         (ξ-·₁ r)     = neutral-normal n r
  neutral-normal (neu-· _ v)         (ξ-·₂ r)     = value-normal v r
  neutral-normal (neu-proj₁ ())      β-proj₁
  neutral-normal (neu-proj₁ n)       (ξ-proj₁ r)  = neutral-normal n r
  neutral-normal (neu-proj₂ ())      β-proj₂
  neutral-normal (neu-proj₂ n)       (ξ-proj₂ r)  = neutral-normal n r
  neutral-normal (neu-subst _ () _)  β-subst
  neutral-normal (neu-subst v _ _)   (ξ-subst₁ r) = value-normal v r
  neutral-normal (neu-subst _ n _)   (ξ-subst₂ r) = neutral-normal n r
  neutral-normal (neu-subst _ _ v)   (ξ-subst₃ r) = value-normal v r
  neutral-normal (neu-natrec _ _ _ ()) β-natrec-zero
  neutral-normal (neu-natrec _ _ _ ()) β-natrec-suc
  neutral-normal (neu-natrec v _ _ _) (ξ-natrec₁ r) = value-normal v r
  neutral-normal (neu-natrec _ v _ _) (ξ-natrec₂ r) = value-normal v r
  neutral-normal (neu-natrec _ _ v _) (ξ-natrec₃ r) = value-normal v r
  neutral-normal (neu-natrec _ _ _ n) (ξ-natrec₄ r) = neutral-normal n r
  neutral-normal (neu-absurd v _) (ξ-absurd₁ r) = value-normal v r
  neutral-normal (neu-absurd _ n) (ξ-absurd₂ r) = neutral-normal n r
