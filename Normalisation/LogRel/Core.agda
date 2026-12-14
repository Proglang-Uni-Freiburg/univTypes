module univTypes.Normalisation.LogRel.Core where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (suc)
open import Data.Fin using (zero; suc)
open import Data.Product using (Σ; _×_; ∃-syntax; proj₁; proj₂) renaming (_,_ to ⟨_,_⟩)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)

open import univTypes.Specification
open import univTypes.Metatheory.Syntax.Substitution using (_∘ᵣᵣ_; fusion-∘ᵣᵣ; ext-dist-∘ᵣᵣ; swap-0↦-extᵣ-fusion)
open import Agda.Builtin.Equality.Erase using (primEraseEquality)
open import univTypes.Metatheory.Confluence.Conversion
  using (≈-refl; ≈-sym; ≈-trans; ↪→≈; ≡→≈; ≈-ren; ≈-sub; ≈σ-sub₁)
open import univTypes.Metatheory.Typing.Inversion using (invert-≈-∀; invert-≈-∃; invert-≈-≡)
open import univTypes.Metatheory.Typing.Progress
  using (Head; h∀; h∃; h≡; hSet; hLevel; hUnit; hℕ; hFalse; head; ≈-head)
open import univTypes.Normalisation.SN.Inductive
open import univTypes.Normalisation.SN.Properties

-- The logical relation (reducibility), unary and untyped, adapted from
-- Abel, Öhman, Vezzosi (POPL 2018).
--
-- A reducible type weak-head reduces (_⇒*_) to a whnf: a neutral type,
-- `Level, `Unit, an equality, a universe, ∀ or ∃. Its members are defined
-- by induction-recursion. ∀ and ∃ quantify over renamings (Kripke), since
-- terms are open.
--
-- The domain and codomain families of ∀ and ∃ are reducible *up to
-- conversion*: for each renaming (and argument) they give a reducible type
-- convertible to the instance. Typing derivations only determine types up
-- to conversion (⊢-≈ accepts any convertible target), so this is what the
-- fundamental theorem can provide. Consequently a reducible type need not be
-- SN; members of universes carry their SN proof separately.
--
-- Universes are supplied by a kit, so that the core relation does not
-- depend on levels: the kit says which whnfs are universes and which terms
-- are their members (the reducible types of a lower stratum). The kit is
-- instantiated by recursion on strata (Normalisation/LogRel/Universes).

-- Natural numbers: members of ℕ weak-head reduce to zero, to suc of a
-- member, or to a neutral term. Defined before (and independently of) the
-- relation.

data Nat {n} : Term n → Set where
  nat-zero : ∀ {e} → e ⇒* `zero → Nat e
  nat-suc  : ∀ {e k} → e ⇒* `suc k → Nat k → Nat e
  nat-ne   : ∀ {e w} → e ⇒* w → SNe w → Nat e

Nat→SN : ∀ {n} {e : Term n} → Nat e → SN e
Nat→SN (nat-zero rs)   = SN-⇒* rs sn-zero
Nat→SN (nat-suc rs nk) = SN-⇒* rs (sn-suc (Nat→SN nk))
Nat→SN (nat-ne rs w)   = SN-⇒* rs (sn-ne w)

Nat-⇒ : ∀ {n} {e e' : Term n} → e ⇒ e' → Nat e' → Nat e
Nat-⇒ r (nat-zero rs)   = nat-zero (⇒*-step r rs)
Nat-⇒ r (nat-suc rs nk) = nat-suc (⇒*-step r rs) nk
Nat-⇒ r (nat-ne rs w)   = nat-ne (⇒*-step r rs) w

Nat-ren : ∀ {m n} {e : Term m} (ρ : Ren m n) → Nat e → Nat (ren ρ e)
Nat-ren ρ (nat-zero rs)   = nat-zero (⇒*-ren ρ rs)
Nat-ren ρ (nat-suc rs nk) = nat-suc (⇒*-ren ρ rs) (Nat-ren ρ nk)
Nat-ren ρ (nat-ne rs w)   = nat-ne (⇒*-ren ρ rs) (SNe-ren ρ w)
-- The empty type: its members weak-head reduce to a neutral term.

Empty : ∀ {n} → Term n → Set
Empty e = ∃[ w ] e ⇒* w × SNe w
record Kit : Set₁ where
  field
    Univ : ∀ {n} → Term n → Set
    _∋ᵁ_ : ∀ {n} {U : Term n} → Univ U → Term n → Set

-- What the core needs to know about the universes of a kit.
record KitLaws (K : Kit) : Set where
  open Kit K
  field
    ⊩U-head : ∀ {n} {U : Term n} → Univ U → head U ≡ just hSet
    ∋ᵁ-conv : ∀ {n} {U U' e : Term n} (u : Univ U) (u' : Univ U') → U ≈ U' → u ∋ᵁ e → u' ∋ᵁ e
    ∋ᵁ-SN   : ∀ {n} {U e : Term n} (u : Univ U) → u ∋ᵁ e → SN e
    ∋ᵁ-SNe  : ∀ {n} {U e : Term n} (u : Univ U) → SNe e → u ∋ᵁ e
    ∋ᵁ-⇒    : ∀ {n} {U e e' : Term n} (u : Univ U) → e ⇒ e' → u ∋ᵁ e' → u ∋ᵁ e
    ren-⊩U  : ∀ {m n} {U : Term m} (ρ : Ren m n) → Univ U → Univ (ren ρ U)
    ren-∋ᵁ  : ∀ {m n} {U e : Term m} (ρ : Ren m n) (u : Univ U) → u ∋ᵁ e → ren-⊩U ρ u ∋ᵁ ren ρ e

module LogRel (K : Kit) where
  open Kit K

  infix 4 ⊩_ _∋_

  data ⊩_ : ∀ {n} → Term n → Set
  _∋_ : ∀ {n} {A : Term n} → ⊩ A → Term n → Set

  data ⊩_ where
    ⊩ne    : ∀ {n} {A N : Term n} → A ⇒* N → SNe N → ⊩ A
    ⊩Level : ∀ {n} {A : Term n} → A ⇒* `Level → ⊩ A
    ⊩Unit  : ∀ {n} {A : Term n} → A ⇒* `Unit → ⊩ A
    ⊩ℕ     : ∀ {n} {A : Term n} → A ⇒* `ℕ → ⊩ A
    ⊩False : ∀ {n} {A : Term n} → A ⇒* `False → ⊩ A
    ⊩≡     : ∀ {n} {A a b : Term n} → A ⇒* (a `≡ b) → ⊩ A
    ⊩U     : ∀ {n} {A U : Term n} → A ⇒* U → Univ U → ⊩ A
    ⊩∀     : ∀ {n} {A B : Term n} {C : Term (suc n)} → A ⇒* ∀[x⦂ B ] C
      → (XB  : ∀ {m} (ρ : Ren n m) → Term m)
      → (XB≈ : ∀ {m} (ρ : Ren n m) → XB ρ ≈ ren ρ B)
      → (⊩B  : ∀ {m} (ρ : Ren n m) → ⊩ XB ρ)
      → (XC  : ∀ {m} (ρ : Ren n m) {u : Term m} → ⊩B ρ ∋ u → Term m)
      → (XC≈ : ∀ {m} (ρ : Ren n m) {u : Term m} (u∈ : ⊩B ρ ∋ u) → XC ρ u∈ ≈ ren (extᵣ ρ) C [ u ])
      → (⊩C  : ∀ {m} (ρ : Ren n m) {u : Term m} (u∈ : ⊩B ρ ∋ u) → ⊩ XC ρ u∈)
      → ⊩ A
    ⊩∃     : ∀ {n} {A B : Term n} {C : Term (suc n)} → A ⇒* ∃[x⦂ B ] C
      → (XB  : ∀ {m} (ρ : Ren n m) → Term m)
      → (XB≈ : ∀ {m} (ρ : Ren n m) → XB ρ ≈ ren ρ B)
      → (⊩B  : ∀ {m} (ρ : Ren n m) → ⊩ XB ρ)
      → (XC  : ∀ {m} (ρ : Ren n m) {u : Term m} → ⊩B ρ ∋ u → Term m)
      → (XC≈ : ∀ {m} (ρ : Ren n m) {u : Term m} (u∈ : ⊩B ρ ∋ u) → XC ρ u∈ ≈ ren (extᵣ ρ) C [ u ])
      → (⊩C  : ∀ {m} (ρ : Ren n m) {u : Term m} (u∈ : ⊩B ρ ∋ u) → ⊩ XC ρ u∈)
      → ⊩ A

  ⊩ne _ _                 ∋ e = SN e
  ⊩Level _                ∋ e = SN e × SN (`latom e)
  ⊩Unit _                 ∋ e = SN e
  ⊩ℕ _                    ∋ e = Nat e
  ⊩False _                ∋ e = Empty e
  ⊩≡ {a = a} {b} _        ∋ e = SN e × ∃[ w ] e ⇒* w × ((w ≡ `refl × a ≈ b) ⊎ SNe w)
  ⊩U _ u                  ∋ e = u ∋ᵁ e
  ⊩∀ _ _ _ ⊩B _ _ ⊩C      ∋ f = SN f × (∀ {m} ρ {u : Term m} (u∈ : ⊩B ρ ∋ u) → ⊩C ρ u∈ ∋ ren ρ f · u)
  ⊩∃ _ _ _ ⊩B _ _ ⊩C      ∋ p = SN p × Σ (⊩B idᵣ ∋ `proj₁ p) (λ q → ⊩C idᵣ q ∋ `proj₂ p)

  -- The whnf and its head ------------------------------------------------------------

  whnf : ∀ {n} {A : Term n} → ⊩ A → Term n
  whnf (⊩ne {N = N} _ _)              = N
  whnf (⊩Level _)                     = `Level
  whnf (⊩Unit _)                      = `Unit
  whnf (⊩ℕ _)                        = `ℕ
  whnf (⊩False _)                    = `False
  whnf (⊩≡ {a = a} {b} _)             = a `≡ b
  whnf (⊩U {U = U} _ _)               = U
  whnf (⊩∀ {B = B} {C} _ _ _ _ _ _ _) = ∀[x⦂ B ] C
  whnf (⊩∃ {B = B} {C} _ _ _ _ _ _ _) = ∃[x⦂ B ] C

  whnf⇒ : ∀ {n} {A : Term n} (p : ⊩ A) → A ⇒* whnf p
  whnf⇒ (⊩ne r _)              = r
  whnf⇒ (⊩Level r)             = r
  whnf⇒ (⊩Unit r)              = r
  whnf⇒ (⊩ℕ r)                = r
  whnf⇒ (⊩False r)            = r
  whnf⇒ (⊩≡ r)                 = r
  whnf⇒ (⊩U r _)               = r
  whnf⇒ (⊩∀ r _ _ _ _ _ _)     = r
  whnf⇒ (⊩∃ r _ _ _ _ _ _)     = r

  -- Prepending weak head steps to a reducible type; the members stay the same.
  ⇒*-⊩ : ∀ {n} {A A' : Term n} → A ⇒* A' → ⊩ A' → ⊩ A
  ⇒*-⊩ q (⊩ne r s)                   = ⊩ne (⇒*-trans q r) s
  ⇒*-⊩ q (⊩Level r)                  = ⊩Level (⇒*-trans q r)
  ⇒*-⊩ q (⊩Unit r)                   = ⊩Unit (⇒*-trans q r)
  ⇒*-⊩ q (⊩ℕ r)                     = ⊩ℕ (⇒*-trans q r)
  ⇒*-⊩ q (⊩False r)                 = ⊩False (⇒*-trans q r)
  ⇒*-⊩ q (⊩≡ r)                      = ⊩≡ (⇒*-trans q r)
  ⇒*-⊩ q (⊩U r u)                    = ⊩U (⇒*-trans q r) u
  ⇒*-⊩ q (⊩∀ r XB XB≈ ⊩B XC XC≈ ⊩C) = ⊩∀ (⇒*-trans q r) XB XB≈ ⊩B XC XC≈ ⊩C
  ⇒*-⊩ q (⊩∃ r XB XB≈ ⊩B XC XC≈ ⊩C) = ⊩∃ (⇒*-trans q r) XB XB≈ ⊩B XC XC≈ ⊩C

  ⇒*-⊩-∋ : ∀ {n} {A A' e : Term n} (q : A ⇒* A') (p : ⊩ A') → p ∋ e → ⇒*-⊩ q p ∋ e
  ⇒*-⊩-∋ q (⊩ne _ _)          x = x
  ⇒*-⊩-∋ q (⊩Level _)         x = x
  ⇒*-⊩-∋ q (⊩Unit _)          x = x
  ⇒*-⊩-∋ q (⊩ℕ _)            x = x
  ⇒*-⊩-∋ q (⊩False _)        x = x
  ⇒*-⊩-∋ q (⊩≡ _)             x = x
  ⇒*-⊩-∋ q (⊩U _ _)           x = x
  ⇒*-⊩-∋ q (⊩∀ _ _ _ _ _ _ _) x = x
  ⇒*-⊩-∋ q (⊩∃ _ _ _ _ _ _ _) x = x

  -- The head of the whnf; nothing for neutral types.
  tag : ∀ {n} {A : Term n} → ⊩ A → Maybe Head
  tag (⊩ne _ _)          = nothing
  tag (⊩Level _)         = just hLevel
  tag (⊩Unit _)          = just hUnit
  tag (⊩ℕ _)             = just hℕ
  tag (⊩False _)         = just hFalse
  tag (⊩≡ _)             = just h≡
  tag (⊩U _ _)           = just hSet
  tag (⊩∀ _ _ _ _ _ _ _) = just h∀
  tag (⊩∃ _ _ _ _ _ _ _) = just h∃

  module Properties (L : KitLaws K) where
    open KitLaws L

    private
      whnf≈ : ∀ {n} {A A' W W' : Term n} → A ⇒* W → A' ⇒* W' → A ≈ A' → W ≈ W'
      whnf≈ r r' eq = ≈-trans (≈-sym (⇒*→≈ r)) (≈-trans eq (⇒*→≈ r'))

      clash : ∀ {n} {W W' : Term n} {h h' : Head}
        → W ≈ W' → head W ≡ just h → head W' ≡ just h' → (h ≡ h' → ⊥) → ⊥
      clash eq hW hW' ne = ne (≈-head eq hW hW')

    -- A reducible type convertible to a type former has that head.
    tag-≈ : ∀ {n} {A Y : Term n} {h} (p : ⊩ A) → A ≈ Y → head Y ≡ just h → tag p ≡ just h
    tag-≈ (⊩ne r s)          eq hY = ⊥-elim (Spine≉head (SNe→Spine s) (≈-trans (≈-sym (⇒*→≈ r)) eq) hY)
    tag-≈ (⊩Level r)         eq hY = cong just (≈-head (≈-trans (≈-sym (⇒*→≈ r)) eq) refl hY)
    tag-≈ (⊩Unit r)          eq hY = cong just (≈-head (≈-trans (≈-sym (⇒*→≈ r)) eq) refl hY)
    tag-≈ (⊩ℕ r)             eq hY = cong just (≈-head (≈-trans (≈-sym (⇒*→≈ r)) eq) refl hY)
    tag-≈ (⊩False r)         eq hY = cong just (≈-head (≈-trans (≈-sym (⇒*→≈ r)) eq) refl hY)
    tag-≈ (⊩≡ r)             eq hY = cong just (≈-head (≈-trans (≈-sym (⇒*→≈ r)) eq) refl hY)
    tag-≈ (⊩U r u)           eq hY = cong just (≈-head (≈-trans (≈-sym (⇒*→≈ r)) eq) (⊩U-head u) hY)
    tag-≈ (⊩∀ r _ _ _ _ _ _) eq hY = cong just (≈-head (≈-trans (≈-sym (⇒*→≈ r)) eq) refl hY)
    tag-≈ (⊩∃ r _ _ _ _ _ _) eq hY = cong just (≈-head (≈-trans (≈-sym (⇒*→≈ r)) eq) refl hY)

    -- Conversion irrelevance --------------------------------------------------------

    -- Convertible reducible types have the same members. The whnfs are
    -- convertible; different shapes are excluded by the head lemmas, and
    -- equal shapes have convertible components (confluence takes the place of
    -- determinism of weak head reduction in AÖV).
    conv : ∀ {n} {A A' e : Term n} (p : ⊩ A) (q : ⊩ A') → A ≈ A' → p ∋ e → q ∋ e
    conv (⊩ne r s)     (⊩ne r' s')     eq x = x
    conv (⊩Level r)    (⊩Level r')     eq x = x
    conv (⊩Unit r)     (⊩Unit r')      eq x = x
    conv (⊩≡ r)        (⊩≡ r')         eq ⟨ s , ⟨ w , ⟨ rs , inj₂ n ⟩ ⟩ ⟩ = ⟨ s , ⟨ w , ⟨ rs , inj₂ n ⟩ ⟩ ⟩
    conv (⊩≡ r)        (⊩≡ r')         eq ⟨ s , ⟨ w , ⟨ rs , inj₁ ⟨ w≡ , a≈b ⟩ ⟩ ⟩ ⟩
      with invert-≈-≡ (whnf≈ r r' eq)
    ... | ⟨ a≈a' , b≈b' ⟩ =
      ⟨ s , ⟨ w , ⟨ rs , inj₁ ⟨ w≡ , ≈-trans (≈-sym a≈a') (≈-trans a≈b b≈b') ⟩ ⟩ ⟩ ⟩
    conv (⊩U r u)      (⊩U r' u')      eq x = ∋ᵁ-conv u u' (whnf≈ r r' eq) x
    conv (⊩∀ r XB XB≈ ⊩B XC XC≈ ⊩C) (⊩∀ r' XB' XB≈' ⊩B' XC' XC≈' ⊩C') eq ⟨ s , app ⟩
      with invert-≈-∀ (whnf≈ r r' eq)
    ... | ⟨ B≈B' , C≈C' ⟩ = ⟨ s , app' ⟩
      where
      app' : ∀ {m} ρ {u : Term m} (u∈ : ⊩B' ρ ∋ u) → ⊩C' ρ u∈ ∋ ren ρ _ · u
      app' ρ u∈' =
        let u∈ = conv (⊩B' ρ) (⊩B ρ)
                   (≈-trans (XB≈' ρ) (≈-trans (≈-ren ρ (≈-sym B≈B')) (≈-sym (XB≈ ρ)))) u∈'
        in conv (⊩C ρ u∈) (⊩C' ρ u∈')
             (≈-trans (XC≈ ρ u∈) (≈-trans (≈-sub (0↦ _) (≈-ren (extᵣ ρ) C≈C')) (≈-sym (XC≈' ρ u∈'))))
             (app ρ u∈)
    conv (⊩∃ r XB XB≈ ⊩B XC XC≈ ⊩C) (⊩∃ r' XB' XB≈' ⊩B' XC' XC≈' ⊩C') eq ⟨ s , ⟨ q₁ , q₂ ⟩ ⟩
      with invert-≈-∃ (whnf≈ r r' eq)
    ... | ⟨ B≈B' , C≈C' ⟩ =
      let q₁' = conv (⊩B idᵣ) (⊩B' idᵣ)
                  (≈-trans (XB≈ idᵣ) (≈-trans (≈-ren idᵣ B≈B') (≈-sym (XB≈' idᵣ)))) q₁
      in ⟨ s , ⟨ q₁' , conv (⊩C idᵣ q₁) (⊩C' idᵣ q₁')
                          (≈-trans (XC≈ idᵣ q₁) (≈-trans (≈-sub (0↦ _) (≈-ren (extᵣ idᵣ) C≈C'))
                                                         (≈-sym (XC≈' idᵣ q₁')))) q₂ ⟩ ⟩
    -- different shapes
    conv (⊩ne r s) (⊩Level r')           eq _ = ⊥-elim (Spine≉head (SNe→Spine s) (whnf≈ r r' eq) refl)
    conv (⊩ne r s) (⊩Unit r')            eq _ = ⊥-elim (Spine≉head (SNe→Spine s) (whnf≈ r r' eq) refl)
    conv (⊩ne r s) (⊩≡ r')               eq _ = ⊥-elim (Spine≉head (SNe→Spine s) (whnf≈ r r' eq) refl)
    conv (⊩ne r s) (⊩U r' u')            eq _ = ⊥-elim (Spine≉head (SNe→Spine s) (whnf≈ r r' eq) (⊩U-head u'))
    conv (⊩ne r s) (⊩∀ r' _ _ _ _ _ _)   eq _ = ⊥-elim (Spine≉head (SNe→Spine s) (whnf≈ r r' eq) refl)
    conv (⊩ne r s) (⊩∃ r' _ _ _ _ _ _)   eq _ = ⊥-elim (Spine≉head (SNe→Spine s) (whnf≈ r r' eq) refl)
    conv (⊩Level r) (⊩ne r' s')          eq _ = ⊥-elim (Spine≉head (SNe→Spine s') (≈-sym (whnf≈ r r' eq)) refl)
    conv (⊩Unit r)  (⊩ne r' s')          eq _ = ⊥-elim (Spine≉head (SNe→Spine s') (≈-sym (whnf≈ r r' eq)) refl)
    conv (⊩≡ r)     (⊩ne r' s')          eq _ = ⊥-elim (Spine≉head (SNe→Spine s') (≈-sym (whnf≈ r r' eq)) refl)
    conv (⊩U r u)   (⊩ne r' s')          eq _ = ⊥-elim (Spine≉head (SNe→Spine s') (≈-sym (whnf≈ r r' eq)) (⊩U-head u))
    conv (⊩∀ r _ _ _ _ _ _) (⊩ne r' s')  eq _ = ⊥-elim (Spine≉head (SNe→Spine s') (≈-sym (whnf≈ r r' eq)) refl)
    conv (⊩∃ r _ _ _ _ _ _) (⊩ne r' s')  eq _ = ⊥-elim (Spine≉head (SNe→Spine s') (≈-sym (whnf≈ r r' eq)) refl)
    conv (⊩Level r) (⊩Unit r')           eq _ = ⊥-elim (clash (whnf≈ r r' eq) refl refl λ ())
    conv (⊩Level r) (⊩≡ r')              eq _ = ⊥-elim (clash (whnf≈ r r' eq) refl refl λ ())
    conv (⊩Level r) (⊩U r' u')           eq _ = ⊥-elim (clash (whnf≈ r r' eq) refl (⊩U-head u') λ ())
    conv (⊩Level r) (⊩∀ r' _ _ _ _ _ _)  eq _ = ⊥-elim (clash (whnf≈ r r' eq) refl refl λ ())
    conv (⊩Level r) (⊩∃ r' _ _ _ _ _ _)  eq _ = ⊥-elim (clash (whnf≈ r r' eq) refl refl λ ())
    conv (⊩Unit r)  (⊩Level r')          eq _ = ⊥-elim (clash (whnf≈ r r' eq) refl refl λ ())
    conv (⊩Unit r)  (⊩≡ r')              eq _ = ⊥-elim (clash (whnf≈ r r' eq) refl refl λ ())
    conv (⊩Unit r)  (⊩U r' u')           eq _ = ⊥-elim (clash (whnf≈ r r' eq) refl (⊩U-head u') λ ())
    conv (⊩Unit r)  (⊩∀ r' _ _ _ _ _ _)  eq _ = ⊥-elim (clash (whnf≈ r r' eq) refl refl λ ())
    conv (⊩Unit r)  (⊩∃ r' _ _ _ _ _ _)  eq _ = ⊥-elim (clash (whnf≈ r r' eq) refl refl λ ())
    conv (⊩≡ r) (⊩Level r')              eq _ = ⊥-elim (clash (whnf≈ r r' eq) refl refl λ ())
    conv (⊩≡ r) (⊩Unit r')               eq _ = ⊥-elim (clash (whnf≈ r r' eq) refl refl λ ())
    conv (⊩≡ r) (⊩U r' u')               eq _ = ⊥-elim (clash (whnf≈ r r' eq) refl (⊩U-head u') λ ())
    conv (⊩≡ r) (⊩∀ r' _ _ _ _ _ _)      eq _ = ⊥-elim (clash (whnf≈ r r' eq) refl refl λ ())
    conv (⊩≡ r) (⊩∃ r' _ _ _ _ _ _)      eq _ = ⊥-elim (clash (whnf≈ r r' eq) refl refl λ ())
    conv (⊩U r u)   (⊩Level r')          eq _ = ⊥-elim (clash (whnf≈ r r' eq) (⊩U-head u) refl λ ())
    conv (⊩U r u)   (⊩Unit r')           eq _ = ⊥-elim (clash (whnf≈ r r' eq) (⊩U-head u) refl λ ())
    conv (⊩U r u)   (⊩≡ r')              eq _ = ⊥-elim (clash (whnf≈ r r' eq) (⊩U-head u) refl λ ())
    conv (⊩U r u)   (⊩∀ r' _ _ _ _ _ _)  eq _ = ⊥-elim (clash (whnf≈ r r' eq) (⊩U-head u) refl λ ())
    conv (⊩U r u)   (⊩∃ r' _ _ _ _ _ _)  eq _ = ⊥-elim (clash (whnf≈ r r' eq) (⊩U-head u) refl λ ())
    conv (⊩∀ r _ _ _ _ _ _) (⊩Level r')  eq _ = ⊥-elim (clash (whnf≈ r r' eq) refl refl λ ())
    conv (⊩∀ r _ _ _ _ _ _) (⊩Unit r')   eq _ = ⊥-elim (clash (whnf≈ r r' eq) refl refl λ ())
    conv (⊩∀ r _ _ _ _ _ _) (⊩≡ r')      eq _ = ⊥-elim (clash (whnf≈ r r' eq) refl refl λ ())
    conv (⊩∀ r _ _ _ _ _ _) (⊩U r' u')   eq _ = ⊥-elim (clash (whnf≈ r r' eq) refl (⊩U-head u') λ ())
    conv (⊩∀ r _ _ _ _ _ _) (⊩∃ r' _ _ _ _ _ _) eq _ = ⊥-elim (clash (whnf≈ r r' eq) refl refl λ ())
    conv (⊩∃ r _ _ _ _ _ _) (⊩Level r')  eq _ = ⊥-elim (clash (whnf≈ r r' eq) refl refl λ ())
    conv (⊩∃ r _ _ _ _ _ _) (⊩Unit r')   eq _ = ⊥-elim (clash (whnf≈ r r' eq) refl refl λ ())
    conv (⊩∃ r _ _ _ _ _ _) (⊩≡ r')      eq _ = ⊥-elim (clash (whnf≈ r r' eq) refl refl λ ())
    conv (⊩∃ r _ _ _ _ _ _) (⊩U r' u')   eq _ = ⊥-elim (clash (whnf≈ r r' eq) refl (⊩U-head u') λ ())
    conv (⊩∃ r _ _ _ _ _ _) (⊩∀ r' _ _ _ _ _ _) eq _ = ⊥-elim (clash (whnf≈ r r' eq) refl refl λ ())
    conv (⊩False r)   (⊩False r')      eq x = x
    conv (⊩False r) (⊩ne r' s') eq _ = ⊥-elim (Spine≉head (SNe→Spine s') (≈-sym (whnf≈ r r' eq)) refl)
    conv (⊩ne r s) (⊩False r') eq _ = ⊥-elim (Spine≉head (SNe→Spine s) (whnf≈ r r' eq) refl)
    conv (⊩False r) (⊩Level r') eq _ = ⊥-elim (clash (whnf≈ r r' eq) refl refl λ ())
    conv (⊩Level r) (⊩False r') eq _ = ⊥-elim (clash (whnf≈ r r' eq) refl refl λ ())
    conv (⊩False r) (⊩Unit r') eq _ = ⊥-elim (clash (whnf≈ r r' eq) refl refl λ ())
    conv (⊩Unit r) (⊩False r') eq _ = ⊥-elim (clash (whnf≈ r r' eq) refl refl λ ())
    conv (⊩False r) (⊩ℕ r') eq _ = ⊥-elim (clash (whnf≈ r r' eq) refl refl λ ())
    conv (⊩ℕ r) (⊩False r') eq _ = ⊥-elim (clash (whnf≈ r r' eq) refl refl λ ())
    conv (⊩False r) (⊩≡ r') eq _ = ⊥-elim (clash (whnf≈ r r' eq) refl refl λ ())
    conv (⊩≡ r) (⊩False r') eq _ = ⊥-elim (clash (whnf≈ r r' eq) refl refl λ ())
    conv (⊩False r) (⊩U r' u') eq _ = ⊥-elim (clash (whnf≈ r r' eq) refl (⊩U-head u') λ ())
    conv (⊩U r u) (⊩False r') eq _ = ⊥-elim (clash (whnf≈ r r' eq) (⊩U-head u) refl λ ())
    conv (⊩False r) (⊩∀ r' _ _ _ _ _ _) eq _ = ⊥-elim (clash (whnf≈ r r' eq) refl refl λ ())
    conv (⊩∀ r _ _ _ _ _ _) (⊩False r') eq _ = ⊥-elim (clash (whnf≈ r r' eq) refl refl λ ())
    conv (⊩False r) (⊩∃ r' _ _ _ _ _ _) eq _ = ⊥-elim (clash (whnf≈ r r' eq) refl refl λ ())
    conv (⊩∃ r _ _ _ _ _ _) (⊩False r') eq _ = ⊥-elim (clash (whnf≈ r r' eq) refl refl λ ())
    conv (⊩ℕ r)       (⊩ℕ r')          eq x = x
    conv (⊩ℕ r) (⊩ne r' s') eq _ = ⊥-elim (Spine≉head (SNe→Spine s') (≈-sym (whnf≈ r r' eq)) refl)
    conv (⊩ne r s) (⊩ℕ r') eq _ = ⊥-elim (Spine≉head (SNe→Spine s) (whnf≈ r r' eq) refl)
    conv (⊩ℕ r) (⊩Level r') eq _ = ⊥-elim (clash (whnf≈ r r' eq) refl refl λ ())
    conv (⊩Level r) (⊩ℕ r') eq _ = ⊥-elim (clash (whnf≈ r r' eq) refl refl λ ())
    conv (⊩ℕ r) (⊩Unit r') eq _ = ⊥-elim (clash (whnf≈ r r' eq) refl refl λ ())
    conv (⊩Unit r) (⊩ℕ r') eq _ = ⊥-elim (clash (whnf≈ r r' eq) refl refl λ ())
    conv (⊩ℕ r) (⊩≡ r') eq _ = ⊥-elim (clash (whnf≈ r r' eq) refl refl λ ())
    conv (⊩≡ r) (⊩ℕ r') eq _ = ⊥-elim (clash (whnf≈ r r' eq) refl refl λ ())
    conv (⊩ℕ r) (⊩U r' u') eq _ = ⊥-elim (clash (whnf≈ r r' eq) refl (⊩U-head u') λ ())
    conv (⊩U r u) (⊩ℕ r') eq _ = ⊥-elim (clash (whnf≈ r r' eq) (⊩U-head u) refl λ ())
    conv (⊩ℕ r) (⊩∀ r' _ _ _ _ _ _) eq _ = ⊥-elim (clash (whnf≈ r r' eq) refl refl λ ())
    conv (⊩∀ r _ _ _ _ _ _) (⊩ℕ r') eq _ = ⊥-elim (clash (whnf≈ r r' eq) refl refl λ ())
    conv (⊩ℕ r) (⊩∃ r' _ _ _ _ _ _) eq _ = ⊥-elim (clash (whnf≈ r r' eq) refl refl λ ())
    conv (⊩∃ r _ _ _ _ _ _) (⊩ℕ r') eq _ = ⊥-elim (clash (whnf≈ r r' eq) refl refl λ ())

    -- Candidate properties ------------------------------------------------------------

    -- CR1: members are SN.
    ∋→SN : ∀ {n} {A e : Term n} (p : ⊩ A) → p ∋ e → SN e
    ∋→SN (⊩ne _ _)            s = s
    ∋→SN (⊩Level _)           x = proj₁ x
    ∋→SN (⊩Unit _)            s = s
    ∋→SN (⊩ℕ _)              x = Nat→SN x
    ∋→SN (⊩False _)          ⟨ w , ⟨ rs , s ⟩ ⟩ = SN-⇒* rs (sn-ne s)
    ∋→SN (⊩≡ _)               x = proj₁ x
    ∋→SN (⊩U _ u)             x = ∋ᵁ-SN u x
    ∋→SN (⊩∀ _ _ _ _ _ _ _)   x = proj₁ x
    ∋→SN (⊩∃ _ _ _ _ _ _ _)   x = proj₁ x

    -- CR3: SN neutral terms are members.
    SNe→∋ : ∀ {n} {A e : Term n} (p : ⊩ A) → SNe e → p ∋ e
    SNe→∋ (⊩ne _ _)      s = sn-ne s
    SNe→∋ (⊩Level _)     s = ⟨ sn-ne s , sn-latom s ⟩
    SNe→∋ (⊩Unit _)      s = sn-ne s
    SNe→∋ (⊩ℕ _)        s = nat-ne ⇒*-refl s
    SNe→∋ (⊩False _)    s = ⟨ _ , ⟨ ⇒*-refl , s ⟩ ⟩
    SNe→∋ (⊩≡ _)         s = ⟨ sn-ne s , ⟨ _ , ⟨ ⇒*-refl , inj₂ s ⟩ ⟩ ⟩
    SNe→∋ (⊩U _ u)       s = ∋ᵁ-SNe u s
    SNe→∋ (⊩∀ _ _ _ ⊩B _ _ ⊩C) s =
      ⟨ sn-ne s , (λ ρ u∈ → SNe→∋ (⊩C ρ u∈) (ne-· (SNe-ren ρ s) (∋→SN (⊩B ρ) u∈))) ⟩
    SNe→∋ (⊩∃ _ _ _ ⊩B _ _ ⊩C) s =
      let q₁ = SNe→∋ (⊩B idᵣ) (ne-proj₁ s)
      in ⟨ sn-ne s , ⟨ q₁ , SNe→∋ (⊩C idᵣ q₁) (ne-proj₂ s) ⟩ ⟩

    -- Closure under weak head expansion.
    ⇒-∋ : ∀ {n} {A e e' : Term n} (p : ⊩ A) → e ⇒ e' → p ∋ e' → p ∋ e
    ⇒-∋ (⊩ne _ _)     r s = sn-⇒ r s
    ⇒-∋ (⊩Level _)    r ⟨ s , s' ⟩ = ⟨ sn-⇒ r s , sn-⇒ (⇒latom-cong r) s' ⟩
    ⇒-∋ (⊩Unit _)     r s = sn-⇒ r s
    ⇒-∋ (⊩ℕ _)       r x = Nat-⇒ r x
    ⇒-∋ (⊩False _)   r ⟨ w , ⟨ rs , s ⟩ ⟩ = ⟨ w , ⟨ ⇒*-step r rs , s ⟩ ⟩
    ⇒-∋ (⊩≡ _)        r ⟨ s , ⟨ w , ⟨ rs , c ⟩ ⟩ ⟩ = ⟨ sn-⇒ r s , ⟨ w , ⟨ ⇒*-step r rs , c ⟩ ⟩ ⟩
    ⇒-∋ (⊩U _ u)      r x = ∋ᵁ-⇒ u r x
    ⇒-∋ (⊩∀ _ _ _ ⊩B _ _ ⊩C) r ⟨ s , app ⟩ =
      ⟨ sn-⇒ r s , (λ ρ u∈ → ⇒-∋ (⊩C ρ u∈) (⇒· (⇒-ren ρ r)) (app ρ u∈)) ⟩
    ⇒-∋ (⊩∃ {C = C} _ _ _ ⊩B _ XC≈ ⊩C) r ⟨ s , ⟨ q₁' , q₂' ⟩ ⟩ =
      let q₁ = ⇒-∋ (⊩B idᵣ) (⇒proj₁ r) q₁'
          q₂ = ⇒-∋ (⊩C idᵣ q₁') (⇒proj₂ r) q₂'
      in ⟨ sn-⇒ r s
         , ⟨ q₁ , conv (⊩C idᵣ q₁') (⊩C idᵣ q₁)
                    (≈-trans (XC≈ idᵣ q₁')
                    (≈-trans (≈σ-sub₁ {e = ren (extᵣ idᵣ) C} (≈-sym (↪→≈ (ξ-proj₁ (⇒→↪ r)))))
                             (≈-sym (XC≈ idᵣ q₁)))) q₂ ⟩ ⟩

    ⇒*-∋ : ∀ {n} {A e e' : Term n} (p : ⊩ A) → e ⇒* e' → p ∋ e' → p ∋ e
    ⇒*-∋ p ⇒*-refl        x = x
    ⇒*-∋ p (⇒*-step r rs) x = ⇒-∋ p r (⇒*-∋ p rs x)

    -- Renaming (Kripke monotonicity) ---------------------------------------------------

    private
      ext-fusion : ∀ {k m n} (ρ' : Ren m n) (ρ : Ren k m) (C : Term (suc k)) (u : Term n)
        → ren (extᵣ (ρ' ∘ᵣᵣ ρ)) C [ u ] ≡ ren (extᵣ ρ') (ren (extᵣ ρ) C) [ u ]
      ext-fusion ρ' ρ C u = primEraseEquality
        (cong (_[ u ]) (trans (cong (λ x → ren x C) (ext-dist-∘ᵣᵣ ρ' ρ))
                              (sym (fusion-∘ᵣᵣ (extᵣ ρ') (extᵣ ρ) C))))

      ren-id-[] : ∀ {k} (C : Term (suc k)) (a : Term k) → ren (extᵣ idᵣ) C [ a ] ≡ C [ a ]
      ren-id-[] C a = cong (_[ a ]) (ren-id' (extᵣ idᵣ) (λ { zero → refl ; (suc x) → refl }) C)

    ren-⊩ : ∀ {m n} {A : Term m} (ρ : Ren m n) → ⊩ A → ⊩ ren ρ A
    ren-⊩ ρ (⊩ne r s)  = ⊩ne (⇒*-ren ρ r) (SNe-ren ρ s)
    ren-⊩ ρ (⊩Level r) = ⊩Level (⇒*-ren ρ r)
    ren-⊩ ρ (⊩Unit r)  = ⊩Unit (⇒*-ren ρ r)
    ren-⊩ ρ (⊩ℕ r)     = ⊩ℕ (⇒*-ren ρ r)
    ren-⊩ ρ (⊩False r) = ⊩False (⇒*-ren ρ r)
    ren-⊩ ρ (⊩≡ r)     = ⊩≡ (⇒*-ren ρ r)
    ren-⊩ ρ (⊩U r u)   = ⊩U (⇒*-ren ρ r) (ren-⊩U ρ u)
    ren-⊩ ρ (⊩∀ {B = B} {C} r XB XB≈ ⊩B XC XC≈ ⊩C) =
      ⊩∀ (⇒*-ren ρ r)
         (λ ρ' → XB (ρ' ∘ᵣᵣ ρ))
         (λ ρ' → ≈-trans (XB≈ (ρ' ∘ᵣᵣ ρ)) (≡→≈ (sym (fusion-∘ᵣᵣ ρ' ρ B))))
         (λ ρ' → ⊩B (ρ' ∘ᵣᵣ ρ))
         (λ ρ' u∈ → XC (ρ' ∘ᵣᵣ ρ) u∈)
         (λ ρ' {u} u∈ → ≈-trans (XC≈ (ρ' ∘ᵣᵣ ρ) u∈) (≡→≈ (ext-fusion ρ' ρ C u)))
         (λ ρ' u∈ → ⊩C (ρ' ∘ᵣᵣ ρ) u∈)
    ren-⊩ ρ (⊩∃ {B = B} {C} r XB XB≈ ⊩B XC XC≈ ⊩C) =
      ⊩∃ (⇒*-ren ρ r)
         (λ ρ' → XB (ρ' ∘ᵣᵣ ρ))
         (λ ρ' → ≈-trans (XB≈ (ρ' ∘ᵣᵣ ρ)) (≡→≈ (sym (fusion-∘ᵣᵣ ρ' ρ B))))
         (λ ρ' → ⊩B (ρ' ∘ᵣᵣ ρ))
         (λ ρ' u∈ → XC (ρ' ∘ᵣᵣ ρ) u∈)
         (λ ρ' {u} u∈ → ≈-trans (XC≈ (ρ' ∘ᵣᵣ ρ) u∈) (≡→≈ (ext-fusion ρ' ρ C u)))
         (λ ρ' u∈ → ⊩C (ρ' ∘ᵣᵣ ρ) u∈)

    ren-∋ : ∀ {m n} {A e : Term m} (ρ : Ren m n) (p : ⊩ A) → p ∋ e → ren-⊩ ρ p ∋ ren ρ e
    ren-∋ ρ (⊩ne _ _)    s = SN-ren ρ s
    ren-∋ ρ (⊩Level _)   ⟨ s , s' ⟩ = ⟨ SN-ren ρ s , SN-ren ρ s' ⟩
    ren-∋ ρ (⊩Unit _)    s = SN-ren ρ s
    ren-∋ ρ (⊩ℕ _)      x = Nat-ren ρ x
    ren-∋ ρ (⊩False _)  ⟨ w , ⟨ rs , s ⟩ ⟩ = ⟨ ren ρ w , ⟨ ⇒*-ren ρ rs , SNe-ren ρ s ⟩ ⟩
    ren-∋ ρ (⊩≡ _)       ⟨ s , ⟨ w , ⟨ rs , inj₁ ⟨ refl , a≈b ⟩ ⟩ ⟩ ⟩ =
      ⟨ SN-ren ρ s , ⟨ `refl , ⟨ ⇒*-ren ρ rs , inj₁ ⟨ refl , ≈-ren ρ a≈b ⟩ ⟩ ⟩ ⟩
    ren-∋ ρ (⊩≡ _)       ⟨ s , ⟨ w , ⟨ rs , inj₂ n ⟩ ⟩ ⟩ =
      ⟨ SN-ren ρ s , ⟨ ren ρ w , ⟨ ⇒*-ren ρ rs , inj₂ (SNe-ren ρ n) ⟩ ⟩ ⟩
    ren-∋ ρ (⊩U _ u)     x = ren-∋ᵁ ρ u x
    ren-∋ {e = f} ρ (⊩∀ _ _ _ ⊩B _ _ ⊩C) ⟨ s , app ⟩ =
      ⟨ SN-ren ρ s
      , (λ ρ' {u} u∈ → subst (λ x → ⊩C (ρ' ∘ᵣᵣ ρ) u∈ ∋ x · u) (sym (fusion-∘ᵣᵣ ρ' ρ f))
                              (app (ρ' ∘ᵣᵣ ρ) u∈)) ⟩
    ren-∋ {e = p} ρ (⊩∃ {B = B} {C} _ XB XB≈ ⊩B XC XC≈ ⊩C) ⟨ s , ⟨ q₁ , q₂ ⟩ ⟩ =
      let q₁' = conv (ren-⊩ ρ (⊩B idᵣ)) (⊩B ρ)
                  (≈-trans (≈-ren ρ (≈-trans (XB≈ idᵣ) (≡→≈ (ren-id B)))) (≈-sym (XB≈ ρ)))
                  (ren-∋ ρ (⊩B idᵣ) q₁)
      in ⟨ SN-ren ρ s
         , ⟨ q₁' , conv (ren-⊩ ρ (⊩C idᵣ q₁)) (⊩C ρ q₁')
                     (≈-trans (≈-ren ρ (≈-trans (XC≈ idᵣ q₁) (≡→≈ (ren-id-[] C (`proj₁ p)))))
                     (≈-trans (≡→≈ (sym (swap-0↦-extᵣ-fusion ρ (`proj₁ p) C)))
                              (≈-sym (XC≈ ρ q₁'))))
                     (ren-∋ ρ (⊩C idᵣ q₁) q₂) ⟩ ⟩
