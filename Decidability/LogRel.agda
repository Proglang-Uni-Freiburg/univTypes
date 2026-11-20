module univTypes.Decidability.LogRel where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Maybe using (just)
open import Data.Nat using (suc)
open import Data.Fin using (zero)
open import Data.Product using (Σ; _×_; ∃-syntax; proj₁; proj₂) renaming (_,_ to ⟨_,_⟩)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst)

open import univTypes.SubjectReduction.Specification
open import univTypes.SubjectReduction.ConversionProperties
  using (≈-refl; ≈-sym; ≈-trans; ↪→≈; ≈-ren; ≈-sub; ≈σ-sub₁)
open import univTypes.SubjectReduction.Inversion using (invert-≈-∀; invert-≈-∃; invert-≈-≡)
open import univTypes.SubjectReduction.Progress using (Head; hSet; head; ≈-head)
open import univTypes.Decidability.SN
open import univTypes.Decidability.SNProperties

-- The logical relation (reducibility), unary and untyped, adapted from
-- Abel, Öhman, Vezzosi (POPL 2018).
--
-- A reducible type weak-head reduces (_⇒*_) to a whnf: a neutral type,
-- `Level, `Unit, an equality, a universe, ∀ or ∃. Its members are defined
-- by induction-recursion. ∀ and ∃ quantify over renamings (Kripke), since
-- terms are open.
--
-- Universes are supplied by a kit, so that the core relation does not
-- depend on levels: the kit says which whnfs are universes and which terms
-- are their members (the reducible types of a lower stratum). The kit is
-- instantiated in the universe/level stage, by recursion on strata.

record Kit : Set₁ where
  field
    ⊩U_  : ∀ {n} → Term n → Set
    _∋ᵁ_ : ∀ {n} {U : Term n} → ⊩U U → Term n → Set

-- What the core needs to know about the universes of a kit.
record KitLaws (K : Kit) : Set where
  open Kit K
  field
    ⊩U-head : ∀ {n} {U : Term n} → ⊩U U → head U ≡ just hSet
    ⊩U-SN   : ∀ {n} {U : Term n} → ⊩U U → SN U
    ∋ᵁ-conv : ∀ {n} {U U' e : Term n} (u : ⊩U U) (u' : ⊩U U') → U ≈ U' → u ∋ᵁ e → u' ∋ᵁ e
    ∋ᵁ-SN   : ∀ {n} {U e : Term n} (u : ⊩U U) → u ∋ᵁ e → SN e
    ∋ᵁ-SNe  : ∀ {n} {U e : Term n} (u : ⊩U U) → SNe e → u ∋ᵁ e
    ∋ᵁ-⇒    : ∀ {n} {U e e' : Term n} (u : ⊩U U) → e ⇒ e' → u ∋ᵁ e' → u ∋ᵁ e

module LogRel (K : Kit) where
  open Kit K

  infix 4 ⊩_ _∋_

  data ⊩_ : ∀ {n} → Term n → Set
  _∋_ : ∀ {n} {A : Term n} → ⊩ A → Term n → Set

  data ⊩_ where
    ⊩ne    : ∀ {n} {A N : Term n} → A ⇒* N → SNe N → ⊩ A
    ⊩Level : ∀ {n} {A : Term n} → A ⇒* `Level → ⊩ A
    ⊩Unit  : ∀ {n} {A : Term n} → A ⇒* `Unit → ⊩ A
    ⊩≡     : ∀ {n} {A a b : Term n} → A ⇒* (a `≡ b) → SN a → SN b → ⊩ A
    ⊩U     : ∀ {n} {A U : Term n} → A ⇒* U → ⊩U U → ⊩ A
    ⊩∀     : ∀ {n} {A B : Term n} {C : Term (suc n)} → A ⇒* ∀[x⦂ B ] C
      → (⊩B : ∀ {m} (ρ : Ren n m) → ⊩ ren ρ B)
      → (⊩C : ∀ {m} (ρ : Ren n m) {u : Term m} → ⊩B ρ ∋ u → ⊩ ren (extᵣ ρ) C [ u ])
      → ⊩ A
    ⊩∃     : ∀ {n} {A B : Term n} {C : Term (suc n)} → A ⇒* ∃[x⦂ B ] C
      → (⊩B : ∀ {m} (ρ : Ren n m) → ⊩ ren ρ B)
      → (⊩C : ∀ {m} (ρ : Ren n m) {u : Term m} → ⊩B ρ ∋ u → ⊩ ren (extᵣ ρ) C [ u ])
      → ⊩ A

  ⊩ne _ _          ∋ e = SN e
  ⊩Level _         ∋ e = SN e × SN (`latom e)
  ⊩Unit _          ∋ e = SN e
  ⊩≡ {a = a} {b} _ _ _ ∋ e = SN e × ∃[ w ] e ⇒* w × ((w ≡ `refl × a ≈ b) ⊎ SNe w)
  ⊩U _ u           ∋ e = u ∋ᵁ e
  ⊩∀ _ ⊩B ⊩C       ∋ f = SN f × (∀ {m} ρ {u : Term m} (u∈ : ⊩B ρ ∋ u) → ⊩C ρ u∈ ∋ ren ρ f · u)
  ⊩∃ _ ⊩B ⊩C       ∋ p = SN p × Σ (⊩B idᵣ ∋ `proj₁ p) (λ q → ⊩C idᵣ q ∋ `proj₂ p)

  module Properties (L : KitLaws K) where
    open KitLaws L

    -- Conversion irrelevance --------------------------------------------------------

    private
      whnf≈ : ∀ {n} {A A' W W' : Term n} → A ⇒* W → A' ⇒* W' → A ≈ A' → W ≈ W'
      whnf≈ r r' eq = ≈-trans (≈-sym (⇒*→≈ r)) (≈-trans eq (⇒*→≈ r'))

      clash : ∀ {n} {W W' : Term n} {h h' : Head}
        → W ≈ W' → head W ≡ just h → head W' ≡ just h' → (h ≡ h' → ⊥) → ⊥
      clash eq hW hW' ne = ne (≈-head eq hW hW')

    -- Convertible reducible types have the same members. The whnfs are
    -- convertible; different shapes are excluded by the head lemmas, and
    -- equal shapes have convertible components (confluence takes the place of
    -- determinism of weak head reduction in AÖV).
    conv : ∀ {n} {A A' e : Term n} (p : ⊩ A) (q : ⊩ A') → A ≈ A' → p ∋ e → q ∋ e
    conv (⊩ne r s)     (⊩ne r' s')     eq x = x
    conv (⊩Level r)    (⊩Level r')     eq x = x
    conv (⊩Unit r)     (⊩Unit r')      eq x = x
    conv (⊩≡ r _ _)    (⊩≡ r' _ _)     eq ⟨ s , ⟨ w , ⟨ rs , inj₂ n ⟩ ⟩ ⟩ = ⟨ s , ⟨ w , ⟨ rs , inj₂ n ⟩ ⟩ ⟩
    conv (⊩≡ r _ _)    (⊩≡ r' _ _)     eq ⟨ s , ⟨ w , ⟨ rs , inj₁ ⟨ w≡ , a≈b ⟩ ⟩ ⟩ ⟩
      with invert-≈-≡ (whnf≈ r r' eq)
    ... | ⟨ a≈a' , b≈b' ⟩ =
      ⟨ s , ⟨ w , ⟨ rs , inj₁ ⟨ w≡ , ≈-trans (≈-sym a≈a') (≈-trans a≈b b≈b') ⟩ ⟩ ⟩ ⟩
    conv (⊩U r u)      (⊩U r' u')      eq x = ∋ᵁ-conv u u' (whnf≈ r r' eq) x
    conv (⊩∀ r ⊩B ⊩C)  (⊩∀ r' ⊩B' ⊩C') eq ⟨ s , app ⟩
      with invert-≈-∀ (whnf≈ r r' eq)
    ... | ⟨ B≈B' , C≈C' ⟩ = ⟨ s , app' ⟩
      where
      app' : ∀ {m} ρ {u : Term m} (u∈ : ⊩B' ρ ∋ u) → ⊩C' ρ u∈ ∋ ren ρ _ · u
      app' ρ u∈' =
        let u∈ = conv (⊩B' ρ) (⊩B ρ) (≈-ren ρ (≈-sym B≈B')) u∈'
        in conv (⊩C ρ u∈) (⊩C' ρ u∈') (≈-sub (0↦ _) (≈-ren (extᵣ ρ) C≈C')) (app ρ u∈)
    conv (⊩∃ r ⊩B ⊩C)  (⊩∃ r' ⊩B' ⊩C') eq ⟨ s , ⟨ q₁ , q₂ ⟩ ⟩
      with invert-≈-∃ (whnf≈ r r' eq)
    ... | ⟨ B≈B' , C≈C' ⟩ =
      let q₁' = conv (⊩B idᵣ) (⊩B' idᵣ) (≈-ren idᵣ B≈B') q₁
      in ⟨ s , ⟨ q₁' , conv (⊩C idᵣ q₁) (⊩C' idᵣ q₁') (≈-sub (0↦ _) (≈-ren (extᵣ idᵣ) C≈C')) q₂ ⟩ ⟩
    -- different shapes
    conv (⊩ne r s) (⊩Level r')     eq _ = ⊥-elim (Spine≉head (SNe→Spine s) (whnf≈ r r' eq) refl)
    conv (⊩ne r s) (⊩Unit r')      eq _ = ⊥-elim (Spine≉head (SNe→Spine s) (whnf≈ r r' eq) refl)
    conv (⊩ne r s) (⊩≡ r' _ _)     eq _ = ⊥-elim (Spine≉head (SNe→Spine s) (whnf≈ r r' eq) refl)
    conv (⊩ne r s) (⊩U r' u')      eq _ = ⊥-elim (Spine≉head (SNe→Spine s) (whnf≈ r r' eq) (⊩U-head u'))
    conv (⊩ne r s) (⊩∀ r' _ _)     eq _ = ⊥-elim (Spine≉head (SNe→Spine s) (whnf≈ r r' eq) refl)
    conv (⊩ne r s) (⊩∃ r' _ _)     eq _ = ⊥-elim (Spine≉head (SNe→Spine s) (whnf≈ r r' eq) refl)
    conv (⊩Level r) (⊩ne r' s')    eq _ = ⊥-elim (Spine≉head (SNe→Spine s') (≈-sym (whnf≈ r r' eq)) refl)
    conv (⊩Unit r)  (⊩ne r' s')    eq _ = ⊥-elim (Spine≉head (SNe→Spine s') (≈-sym (whnf≈ r r' eq)) refl)
    conv (⊩≡ r _ _) (⊩ne r' s')    eq _ = ⊥-elim (Spine≉head (SNe→Spine s') (≈-sym (whnf≈ r r' eq)) refl)
    conv (⊩U r u)   (⊩ne r' s')    eq _ = ⊥-elim (Spine≉head (SNe→Spine s') (≈-sym (whnf≈ r r' eq)) (⊩U-head u))
    conv (⊩∀ r _ _) (⊩ne r' s')    eq _ = ⊥-elim (Spine≉head (SNe→Spine s') (≈-sym (whnf≈ r r' eq)) refl)
    conv (⊩∃ r _ _) (⊩ne r' s')    eq _ = ⊥-elim (Spine≉head (SNe→Spine s') (≈-sym (whnf≈ r r' eq)) refl)
    conv (⊩Level r) (⊩Unit r')     eq _ = ⊥-elim (clash (whnf≈ r r' eq) refl refl λ ())
    conv (⊩Level r) (⊩≡ r' _ _)    eq _ = ⊥-elim (clash (whnf≈ r r' eq) refl refl λ ())
    conv (⊩Level r) (⊩U r' u')     eq _ = ⊥-elim (clash (whnf≈ r r' eq) refl (⊩U-head u') λ ())
    conv (⊩Level r) (⊩∀ r' _ _)    eq _ = ⊥-elim (clash (whnf≈ r r' eq) refl refl λ ())
    conv (⊩Level r) (⊩∃ r' _ _)    eq _ = ⊥-elim (clash (whnf≈ r r' eq) refl refl λ ())
    conv (⊩Unit r)  (⊩Level r')    eq _ = ⊥-elim (clash (whnf≈ r r' eq) refl refl λ ())
    conv (⊩Unit r)  (⊩≡ r' _ _)    eq _ = ⊥-elim (clash (whnf≈ r r' eq) refl refl λ ())
    conv (⊩Unit r)  (⊩U r' u')     eq _ = ⊥-elim (clash (whnf≈ r r' eq) refl (⊩U-head u') λ ())
    conv (⊩Unit r)  (⊩∀ r' _ _)    eq _ = ⊥-elim (clash (whnf≈ r r' eq) refl refl λ ())
    conv (⊩Unit r)  (⊩∃ r' _ _)    eq _ = ⊥-elim (clash (whnf≈ r r' eq) refl refl λ ())
    conv (⊩≡ r _ _) (⊩Level r')    eq _ = ⊥-elim (clash (whnf≈ r r' eq) refl refl λ ())
    conv (⊩≡ r _ _) (⊩Unit r')     eq _ = ⊥-elim (clash (whnf≈ r r' eq) refl refl λ ())
    conv (⊩≡ r _ _) (⊩U r' u')     eq _ = ⊥-elim (clash (whnf≈ r r' eq) refl (⊩U-head u') λ ())
    conv (⊩≡ r _ _) (⊩∀ r' _ _)    eq _ = ⊥-elim (clash (whnf≈ r r' eq) refl refl λ ())
    conv (⊩≡ r _ _) (⊩∃ r' _ _)    eq _ = ⊥-elim (clash (whnf≈ r r' eq) refl refl λ ())
    conv (⊩U r u)   (⊩Level r')    eq _ = ⊥-elim (clash (whnf≈ r r' eq) (⊩U-head u) refl λ ())
    conv (⊩U r u)   (⊩Unit r')     eq _ = ⊥-elim (clash (whnf≈ r r' eq) (⊩U-head u) refl λ ())
    conv (⊩U r u)   (⊩≡ r' _ _)    eq _ = ⊥-elim (clash (whnf≈ r r' eq) (⊩U-head u) refl λ ())
    conv (⊩U r u)   (⊩∀ r' _ _)    eq _ = ⊥-elim (clash (whnf≈ r r' eq) (⊩U-head u) refl λ ())
    conv (⊩U r u)   (⊩∃ r' _ _)    eq _ = ⊥-elim (clash (whnf≈ r r' eq) (⊩U-head u) refl λ ())
    conv (⊩∀ r _ _) (⊩Level r')    eq _ = ⊥-elim (clash (whnf≈ r r' eq) refl refl λ ())
    conv (⊩∀ r _ _) (⊩Unit r')     eq _ = ⊥-elim (clash (whnf≈ r r' eq) refl refl λ ())
    conv (⊩∀ r _ _) (⊩≡ r' _ _)    eq _ = ⊥-elim (clash (whnf≈ r r' eq) refl refl λ ())
    conv (⊩∀ r _ _) (⊩U r' u')     eq _ = ⊥-elim (clash (whnf≈ r r' eq) refl (⊩U-head u') λ ())
    conv (⊩∀ r _ _) (⊩∃ r' _ _)    eq _ = ⊥-elim (clash (whnf≈ r r' eq) refl refl λ ())
    conv (⊩∃ r _ _) (⊩Level r')    eq _ = ⊥-elim (clash (whnf≈ r r' eq) refl refl λ ())
    conv (⊩∃ r _ _) (⊩Unit r')     eq _ = ⊥-elim (clash (whnf≈ r r' eq) refl refl λ ())
    conv (⊩∃ r _ _) (⊩≡ r' _ _)    eq _ = ⊥-elim (clash (whnf≈ r r' eq) refl refl λ ())
    conv (⊩∃ r _ _) (⊩U r' u')     eq _ = ⊥-elim (clash (whnf≈ r r' eq) refl (⊩U-head u') λ ())
    conv (⊩∃ r _ _) (⊩∀ r' _ _)    eq _ = ⊥-elim (clash (whnf≈ r r' eq) refl refl λ ())

    -- Candidate properties ------------------------------------------------------------

    -- CR1: members are SN.
    ∋→SN : ∀ {n} {A e : Term n} (p : ⊩ A) → p ∋ e → SN e
    ∋→SN (⊩ne _ _)    s = s
    ∋→SN (⊩Level _)   x = proj₁ x
    ∋→SN (⊩Unit _)    s = s
    ∋→SN (⊩≡ _ _ _)   x = proj₁ x
    ∋→SN (⊩U _ u)     x = ∋ᵁ-SN u x
    ∋→SN (⊩∀ _ _ _)   x = proj₁ x
    ∋→SN (⊩∃ _ _ _)   x = proj₁ x

    -- CR3: SN neutral terms are members.
    SNe→∋ : ∀ {n} {A e : Term n} (p : ⊩ A) → SNe e → p ∋ e
    SNe→∋ (⊩ne _ _)      s = sn-ne s
    SNe→∋ (⊩Level _)     s = ⟨ sn-ne s , sn-latom s ⟩
    SNe→∋ (⊩Unit _)      s = sn-ne s
    SNe→∋ (⊩≡ _ _ _)     s = ⟨ sn-ne s , ⟨ _ , ⟨ ⇒*-refl , inj₂ s ⟩ ⟩ ⟩
    SNe→∋ (⊩U _ u)       s = ∋ᵁ-SNe u s
    SNe→∋ (⊩∀ _ ⊩B ⊩C)  s =
      ⟨ sn-ne s , (λ ρ u∈ → SNe→∋ (⊩C ρ u∈) (ne-· (SNe-ren ρ s) (∋→SN (⊩B ρ) u∈))) ⟩
    SNe→∋ (⊩∃ _ ⊩B ⊩C)  s =
      let q₁ = SNe→∋ (⊩B idᵣ) (ne-proj₁ s)
      in ⟨ sn-ne s , ⟨ q₁ , SNe→∋ (⊩C idᵣ q₁) (ne-proj₂ s) ⟩ ⟩

    -- Closure under weak head expansion.
    ⇒-∋ : ∀ {n} {A e e' : Term n} (p : ⊩ A) → e ⇒ e' → p ∋ e' → p ∋ e
    ⇒-∋ (⊩ne _ _)     r s = sn-⇒ r s
    ⇒-∋ (⊩Level _)    r ⟨ s , s' ⟩ = ⟨ sn-⇒ r s , sn-⇒ (⇒latom-cong r) s' ⟩
    ⇒-∋ (⊩Unit _)     r s = sn-⇒ r s
    ⇒-∋ (⊩≡ _ _ _)    r ⟨ s , ⟨ w , ⟨ rs , c ⟩ ⟩ ⟩ = ⟨ sn-⇒ r s , ⟨ w , ⟨ ⇒*-step r rs , c ⟩ ⟩ ⟩
    ⇒-∋ (⊩U _ u)      r x = ∋ᵁ-⇒ u r x
    ⇒-∋ (⊩∀ _ ⊩B ⊩C) r ⟨ s , app ⟩ =
      ⟨ sn-⇒ r s , (λ ρ u∈ → ⇒-∋ (⊩C ρ u∈) (⇒· (⇒-ren ρ r)) (app ρ u∈)) ⟩
    ⇒-∋ (⊩∃ {C = C} _ ⊩B ⊩C) r ⟨ s , ⟨ q₁' , q₂' ⟩ ⟩ =
      let q₁ = ⇒-∋ (⊩B idᵣ) (⇒proj₁ r) q₁'
          q₂ = ⇒-∋ (⊩C idᵣ q₁') (⇒proj₂ r) q₂'
      in ⟨ sn-⇒ r s
         , ⟨ q₁ , conv (⊩C idᵣ q₁') (⊩C idᵣ q₁)
                       (≈σ-sub₁ {e = ren (extᵣ idᵣ) C} (≈-sym (↪→≈ (ξ-proj₁ (⇒→↪ r))))) q₂ ⟩ ⟩

    ⇒*-∋ : ∀ {n} {A e e' : Term n} (p : ⊩ A) → e ⇒* e' → p ∋ e' → p ∋ e
    ⇒*-∋ p ⇒*-refl        x = x
    ⇒*-∋ p (⇒*-step r rs) x = ⇒-∋ p r (⇒*-∋ p rs x)

    -- Reducible types are SN.
    ⊩→SN : ∀ {n} {A : Term n} → ⊩ A → SN A
    ⊩→SN (⊩ne r s)     = SN-⇒* r (sn-ne s)
    ⊩→SN (⊩Level r)    = SN-⇒* r sn-Level
    ⊩→SN (⊩Unit r)     = SN-⇒* r sn-Unit
    ⊩→SN (⊩≡ r sa sb)  = SN-⇒* r (sn-≡ sa sb)
    ⊩→SN (⊩U r u)      = SN-⇒* r (⊩U-SN u)
    ⊩→SN (⊩∀ {B = B} {C} r ⊩B ⊩C) =
      SN-⇒* r (sn-∀ (subst SN (ren-id B) (⊩→SN (⊩B idᵣ)))
                    (subst SN (ext-wk-0 C) (⊩→SN (⊩C wk (SNe→∋ (⊩B wk) ne-`)))))
    ⊩→SN (⊩∃ {B = B} {C} r ⊩B ⊩C) =
      SN-⇒* r (sn-∃ (subst SN (ren-id B) (⊩→SN (⊩B idᵣ)))
                    (subst SN (ext-wk-0 C) (⊩→SN (⊩C wk (SNe→∋ (⊩B wk) ne-`)))))
