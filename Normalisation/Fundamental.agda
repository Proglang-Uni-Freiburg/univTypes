module univTypes.Normalisation.Fundamental where

open import Data.Nat using (ℕ; zero; suc; _⊔_)
open import Data.Nat.Properties using (m≤m⊔n; m≤n⊔m)
open import Data.Fin using (Fin; zero; suc)
open import Data.Product using (Σ; _×_; ∃-syntax; proj₁; proj₂) renaming (_,_ to ⟨_,_⟩)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)

open import univTypes.Specification
open import univTypes.Foundations.Postulates using (fun-ext)
open import Agda.Builtin.Equality.Erase using (primEraseEquality)
open import univTypes.Metatheory.Syntax.Substitution
  using (_∘ᵣₛ_; _∘ₛₛ_; fusion-∘ᵣₛ; fusion-∘ₛᵣ; fusion-∘ₛₛ; ext-dist-∘ᵣₛ; swap-0↦-extₛ-fusion;
         wk-0↦-fusion; idₛ; sub-id)
open import univTypes.Metatheory.Confluence.Conversion
  using (≈-refl; ≈-sym; ≈-trans; ≡→≈; ↪→≈; ≈-ren; ≈-sub; ≈σ-sub₁; ≈-·)
open import univTypes.Metatheory.Typing.Inversion using (invert-≈-∀; invert-≈-∃; invert-≈-≡)
open import univTypes.Metatheory.Typing.Substitution using (natrec-step; natrec-step-sub)
open import univTypes.Metatheory.Typing.SubjectReduction using (natrec-suc-type)
open import univTypes.Normalisation.Statement using (⊢_; ⊢∅; ⊢,; Normalisation; Normalisationₗ; Decidable-≈; Decidable-≈ₗ)
open import univTypes.Normalisation.SN.Inductive
open import univTypes.Normalisation.SN.Properties
open import univTypes.Normalisation.LogRel.LevelValue
open import univTypes.Normalisation.LogRel.Core
open import univTypes.Normalisation.LogRel.Universes
open import univTypes.Normalisation.Decision
  using (SNᵢ→Normalisation; SNᵢₗ→Normalisationₗ; SNᵢ→Decidable-≈; SNᵢₗ→Decidable-≈ₗ)

open R∞
open P∞

-- The fundamental theorem: under a reducible substitution, every well-typed
-- term is a member of a reducible type convertible to its type (in the
-- relation of all universes), and every well-formed level is SN. With the
-- identity substitution this gives SN of well-typed terms, hence
-- decidability of conversion.

-- Substitution lemmas -----------------------------------------------------------------

infixl 5 _▸_

_▸_ : ∀ {n m} → Sub n m → Term m → Sub (suc n) m
(σ ▸ u) zero    = u
(σ ▸ u) (suc x) = σ x

▸-wk : ∀ {s n m} (σ : Sub n m) (u : Term m) (t : Tm s n) → sub (σ ▸ u) (ren wk t) ≡ sub σ t
▸-wk σ u t = fusion-∘ₛᵣ (σ ▸ u) wk t

ext-[] : ∀ {s n m} (τ : Sub n m) (b : Tm s (suc n)) (u : Term m) → sub (extₛ τ) b [ u ] ≡ sub (τ ▸ u) b
ext-[] τ b u = primEraseEquality
  (trans (fusion-∘ₛₛ (0↦ u) (extₛ τ) b)
         (cong (λ σ → sub σ b) (fun-ext λ { zero → refl ; (suc x) → wk-0↦-fusion u (τ x) })))

ren-ext-[] : ∀ {s n m k} (ρ : Ren m k) (σ : Sub n m) (b : Tm s (suc n)) (u : Term k)
  → ren (extᵣ ρ) (sub (extₛ σ) b) [ u ] ≡ sub ((ρ ∘ᵣₛ σ) ▸ u) b
ren-ext-[] ρ σ b u = primEraseEquality
  (trans (cong (_[ u ]) (trans (fusion-∘ᵣₛ (extᵣ ρ) (extₛ σ) b)
                               (cong (λ τ → sub τ b) (sym (ext-dist-∘ᵣₛ ρ σ)))))
         (ext-[] (ρ ∘ᵣₛ σ) b u))

ext≡ : ∀ {n m} (σ : Sub n m) → extₛ σ ≡ (wk ∘ᵣₛ σ) ▸ ` zero
ext≡ σ = primEraseEquality (fun-ext λ { zero → refl ; (suc x) → refl })

sub-[] : ∀ {s n m} (σ : Sub n m) (t : Tm s (suc n)) (e : Term n) → sub σ (t [ e ]) ≡ sub (extₛ σ) t [ sub σ e ]
sub-[] σ t e = sym (swap-0↦-extₛ-fusion σ e t)

ren-id-[] : ∀ {s k} (C : Tm s (suc k)) (a : Term k) → ren (extᵣ idᵣ) C [ a ] ≡ C [ a ]
ren-id-[] C a = cong (_[ a ]) (ren-id' (extᵣ idᵣ) (λ { zero → refl ; (suc x) → refl }) C)

-- Semantic typing ----------------------------------------------------------------------

infix 4 _⊨_

record _⊨_ {n} (e T : Term n) : Set where
  constructor sem
  field
    X  : Term n
    X≈ : X ≈ T
    ⊩X : ⊩ X
    ∋X : ⊩X ∋ e
open _⊨_

sem-conv : ∀ {n} {e T T' : Term n} → e ⊨ T → T ≈ T' → e ⊨ T'
sem-conv (sem X X≈ p m) eq = sem X (≈-trans X≈ eq) p m

sem-SN : ∀ {n} {e T : Term n} → e ⊨ T → SN e
sem-SN (sem _ _ p m) = ∋→SN p m

sem-ren : ∀ {m n} {e T : Term m} (ρ : Ren m n) → e ⊨ T → ren ρ e ⊨ ren ρ T
sem-ren ρ (sem X X≈ p m) = sem (ren ρ X) (≈-ren ρ X≈) (ren-⊩ ρ p) (ren-∋ ρ p m)

-- The fresh variable, at a type with a semantic inhabitant.
sem-var : ∀ {n} {e A : Term n} → e ⊨ A → ` zero ⊨ ren wk A
sem-var (sem X X≈ p m) = sem (ren wk X) (≈-ren wk X≈) (ren-⊩ wk p) (SNe→∋ (ren-⊩ wk p) ne-`)

-- The fresh variable, at a reducible type.
sem-fresh : ∀ {n} {A : Term n} → ⊩ A → ` zero ⊨ ren wk A
sem-fresh p = sem _ ≈-refl (ren-⊩ wk p) (SNe→∋ (ren-⊩ wk p) ne-`)

-- Universes.
elimF : ∀ {n} {e : Term n} {L : Lvl n} → e ⊨ `Setn L → Σ ℕ λ j → L ⟦≡⟧⁺ j × El (fin j) e
elimF (sem _ X≈ p m) = univ-elim p X≈ m

elimW : ∀ {n} {e : Term n} {m} → e ⊨ `Setω m → El (ω+ m) e
elimW (sem _ X≈ p x) = univ-elimω p X≈ x

introF : ∀ {n} {e : Term n} {L : Lvl n} {j} → L ⟦≡⟧⁺ j → El (fin j) e → e ⊨ `Setn L
introF x el = sem _ ≈-refl (⊩∞Setn x) el

introW : ∀ {n} {e : Term n} {m} → El (ω+ m) e → e ⊨ `Setω m
introW {m = m} el = sem _ ≈-refl (⊩∞Setω m) el

-- A reducible type at a stratum, as a reducible type of the relation of all universes.
to∞ : ∀ {n} {A : Term n} (β : Stratum) → ⊩⟨ β ⟩ A → ⊩ A
to∞ β p = To∞.lift β p

-- Eliminations -------------------------------------------------------------------------

sem-app : ∀ {n} {f a A : Term n} {B} → f ⊨ ∀[x⦂ A ] B → a ⊨ A → f · a ⊨ B [ a ]
sem-app (sem X X≈ p m) a⊨ with tag-≈ p X≈ refl
sem-app {f = f} {a} (sem X X≈ (⊩∀ {B = B} {C} r XB XB≈ ⊩B XC XC≈ ⊩C) ⟨ s , app ⟩) (sem Y Y≈ q n) | refl
  with invert-≈-∀ (≈-trans (≈-sym (⇒*→≈ r)) X≈)
... | ⟨ B≈A , C≈B' ⟩ =
  let a∈ = conv q (⊩B idᵣ) (≈-trans Y≈ (≈-trans (≈-sym B≈A) (≈-trans (≡→≈ (sym (ren-id B))) (≈-sym (XB≈ idᵣ))))) n
  in sem (XC idᵣ a∈)
         (≈-trans (XC≈ idᵣ a∈) (≈-trans (≡→≈ (ren-id-[] C a)) (≈-sub (0↦ a) C≈B')))
         (⊩C idᵣ a∈)
         (subst (λ x → ⊩C idᵣ a∈ ∋ x · a) (ren-id f) (app idᵣ a∈))
sem-app (sem _ _ (⊩ne _ _) _)           _ | ()
sem-app (sem _ _ (⊩Level _) _)          _ | ()
sem-app (sem _ _ (⊩Unit _) _)           _ | ()
sem-app (sem _ _ (⊩≡ _) _)              _ | ()
sem-app (sem _ _ (⊩U _ _) _)            _ | ()
sem-app (sem _ _ (⊩∃ _ _ _ _ _ _ _) _)  _ | ()

sem-proj : ∀ {n} {p A : Term n} {B} → p ⊨ ∃[x⦂ A ] B → (`proj₁ p ⊨ A) × (`proj₂ p ⊨ B [ `proj₁ p ])
sem-proj (sem X X≈ q m) with tag-≈ q X≈ refl
sem-proj {p = p} (sem X X≈ (⊩∃ {B = B} {C} r XB XB≈ ⊩B XC XC≈ ⊩C) ⟨ s , ⟨ q₁ , q₂ ⟩ ⟩) | refl
  with invert-≈-∃ (≈-trans (≈-sym (⇒*→≈ r)) X≈)
... | ⟨ B≈A , C≈B' ⟩ =
  ⟨ sem (XB idᵣ) (≈-trans (XB≈ idᵣ) (≈-trans (≡→≈ (ren-id B)) B≈A)) (⊩B idᵣ) q₁
  , sem (XC idᵣ q₁) (≈-trans (XC≈ idᵣ q₁) (≈-trans (≡→≈ (ren-id-[] C (`proj₁ p))) (≈-sub (0↦ _) C≈B')))
        (⊩C idᵣ q₁) q₂ ⟩
sem-proj (sem _ _ (⊩ne _ _) _)           | ()
sem-proj (sem _ _ (⊩Level _) _)          | ()
sem-proj (sem _ _ (⊩Unit _) _)           | ()
sem-proj (sem _ _ (⊩≡ _) _)              | ()
sem-proj (sem _ _ (⊩U _ _) _)            | ()
sem-proj (sem _ _ (⊩∀ _ _ _ _ _ _ _) _)  | ()

sem-Level : ∀ {n} {e : Term n} → e ⊨ `Level → SN (`latom e)
sem-Level (sem X X≈ p m) with tag-≈ p X≈ refl
sem-Level (sem _ _ (⊩Level _) ⟨ _ , s ⟩)    | refl = s
sem-Level (sem _ _ (⊩ne _ _) _)             | ()
sem-Level (sem _ _ (⊩Unit _) _)             | ()
sem-Level (sem _ _ (⊩≡ _) _)                | ()
sem-Level (sem _ _ (⊩U _ _) _)              | ()
sem-Level (sem _ _ (⊩∀ _ _ _ _ _ _ _) _)    | ()
sem-Level (sem _ _ (⊩∃ _ _ _ _ _ _ _) _)    | ()

sem-≡ : ∀ {n} {e a b : Term n} → e ⊨ a `≡ b → ∃[ w ] e ⇒* w × ((w ≡ `refl × a ≈ b) ⊎ SNe w)
sem-≡ (sem X X≈ p m) with tag-≈ p X≈ refl
sem-≡ (sem X X≈ (⊩≡ r) ⟨ _ , ⟨ w , ⟨ rs , c ⟩ ⟩ ⟩) | refl with invert-≈-≡ (≈-trans (≈-sym (⇒*→≈ r)) X≈)
... | ⟨ a'≈a , b'≈b ⟩ with c
...   | inj₁ ⟨ w≡ , a'≈b' ⟩ = ⟨ w , ⟨ rs , inj₁ ⟨ w≡ , ≈-trans (≈-sym a'≈a) (≈-trans a'≈b' b'≈b) ⟩ ⟩ ⟩
...   | inj₂ n                = ⟨ w , ⟨ rs , inj₂ n ⟩ ⟩
sem-≡ (sem _ _ (⊩ne _ _) _)             | ()
sem-≡ (sem _ _ (⊩Level _) _)            | ()
sem-≡ (sem _ _ (⊩Unit _) _)             | ()
sem-≡ (sem _ _ (⊩U _ _) _)              | ()
sem-≡ (sem _ _ (⊩∀ _ _ _ _ _ _ _) _)    | ()
sem-≡ (sem _ _ (⊩∃ _ _ _ _ _ _ _) _)    | ()

-- Natural numbers.
sem-ℕ : ∀ {n} {e : Term n} → e ⊨ `ℕ → Nat e
sem-ℕ (sem X X≈ p m) with tag-≈ p X≈ refl
sem-ℕ (sem _ _ (⊩ℕ _) x)                 | refl = x
sem-ℕ (sem _ _ (⊩ne _ _) _)              | ()
sem-ℕ (sem _ _ (⊩Level _) _)             | ()
sem-ℕ (sem _ _ (⊩Unit _) _)              | ()
sem-ℕ (sem _ _ (⊩≡ _) _)                 | ()
sem-ℕ (sem _ _ (⊩U _ _) _)               | ()
sem-ℕ (sem _ _ (⊩∀ _ _ _ _ _ _ _) _)     | ()
sem-ℕ (sem _ _ (⊩∃ _ _ _ _ _ _ _) _)     | ()

-- The empty type: its members are (reduce to) neutral terms.
sem-False : ∀ {n} {e : Term n} → e ⊨ `False → Empty e
sem-False (sem X X≈ p m) with tag-≈ p X≈ refl
sem-False (sem _ _ (⊩False _) x)             | refl = x
sem-False (sem _ _ (⊩ne _ _) _)              | ()
sem-False (sem _ _ (⊩Level _) _)             | ()
sem-False (sem _ _ (⊩Unit _) _)              | ()
sem-False (sem _ _ (⊩ℕ _) _)                 | ()
sem-False (sem _ _ (⊩≡ _) _)                 | ()
sem-False (sem _ _ (⊩U _ _) _)               | ()
sem-False (sem _ _ (⊩∀ _ _ _ _ _ _ _) _)     | ()
sem-False (sem _ _ (⊩∃ _ _ _ _ _ _ _) _)     | ()
nat⊨ : ∀ {n} {e : Term n} → Nat e → e ⊨ `ℕ
nat⊨ x = sem _ ≈-refl (⊩ℕ ⇒*-refl) x

-- natrec, by induction on the members of ℕ, given a reducible type for every
-- instance of the motive.
sem-natrec : ∀ {n} {P z s t : Term n}
  → (∀ {u} → u ⊨ `ℕ → ⊩ P · u)
  → SN P → z ⊨ P · `zero → s ⊨ natrec-step P → Nat t
  → `natrec P z s t ⊨ P · t
sem-natrec {P = P} {z} {s} mot sP z⊨ s⊨ nt = sem _ ≈-refl (mot (nat⊨ nt)) (go nt)
  where
  sz = sem-SN z⊨
  ss = sem-SN s⊨
  steps : ∀ {t t'} → t ⇒* t' → `natrec P z s t ⇒* `natrec P z s t'
  steps = ⇒*-map (`natrec P z s) ⇒natrec
  -- A semantic inhabitant of P · t', moved to the motive at t ⇒* t'.
  back : ∀ {t t' e} (nt : Nat t) → t ⇒* t' → e ⊨ P · t' → mot (nat⊨ nt) ∋ e
  back nt rs e⊨ = conv (⊩X e⊨) (mot (nat⊨ nt)) (≈-trans (X≈ e⊨) (≈-· ≈-refl (≈-sym (⇒*→≈ rs)))) (∋X e⊨)
  go : ∀ {t} (nt : Nat t) → mot (nat⊨ nt) ∋ `natrec P z s t
  go nt@(nat-zero rs) = ⇒*-∋ (mot _) (steps rs) (⇒-∋ (mot _) (⇒natrec-zero sP ss) (back nt rs z⊨))
  go nt@(nat-suc {k = k} rs nk) =
    ⇒*-∋ (mot _) (steps rs) (⇒-∋ (mot _) ⇒natrec-suc (back nt rs app))
    where
    ih : `natrec P z s k ⊨ sub (0↦ k) (ren wk P) · k
    ih = sem _ (≡→≈ (cong (_· k) (sym (wk-0↦-fusion k P)))) (mot (nat⊨ nk)) (go nk)
    app : s · k · `natrec P z s k ⊨ P · `suc k
    app = sem-conv (sem-app (sem-app s⊨ (nat⊨ nk)) ih) (≡→≈ (natrec-suc-type P k (`natrec P z s k)))
  go (nat-ne rs w) = ⇒*-∋ (mot _) (steps rs) (SNe→∋ (mot _) (ne-natrec sP sz ss w))

-- The motive, at every natural number.
motiveF : ∀ {n} {P : Term n} {L} → P ⊨ ∀[x⦂ `ℕ ] `Setn L → ∀ {u} → u ⊨ `ℕ → ⊩ P · u
motiveF P⊨ u⊨ with elimF (sem-app P⊨ u⊨)
... | ⟨ j , ⟨ _ , ⟨ p , _ ⟩ ⟩ ⟩ = to∞ (fin j) p

motiveW : ∀ {n} {P : Term n} {m} → P ⊨ ∀[x⦂ `ℕ ] `Setω m → ∀ {u} → u ⊨ `ℕ → ⊩ P · u
motiveW {m = m} P⊨ u⊨ = to∞ (ω+ m) (proj₁ (elimW (sem-app P⊨ u⊨)))
-- Introductions --------------------------------------------------------------------------

-- λ, given the body for every renaming and argument.
sem-λ : ∀ {n} {A : Term n} {b C : Term (suc n)} {l}
  → A ⊨ `Setω l
  → (∀ {m} (ρ : Ren n m) {u} → u ⊨ ren ρ A → ren (extᵣ ρ) b [ u ] ⊨ ren (extᵣ ρ) C [ u ])
  → `λ[x⦂ A ] b ⊨ ∀[x⦂ A ] C
sem-λ {A = A} {b} {C} {l} A⊨ body =
  sem _ ≈-refl
    (⊩∀ ⇒*-refl (λ ρ → ren ρ A) (λ ρ → ≈-refl) ⊩B
        (λ ρ u∈ → X (body ρ (arg ρ u∈))) (λ ρ u∈ → X≈ (body ρ (arg ρ u∈))) (λ ρ u∈ → ⊩X (body ρ (arg ρ u∈))))
    ⟨ sn-λ (sem-SN A⊨) (subst SN (ext-wk-0 b) (sem-SN (body wk (arg wk (SNe→∋ (⊩B wk) ne-`)))))
    , (λ ρ u∈ → ⇒-∋ (⊩X (body ρ (arg ρ u∈))) (⇒β (SN-ren ρ (sem-SN A⊨)) (∋→SN (⊩B ρ) u∈))
                    (∋X (body ρ (arg ρ u∈)))) ⟩
  where
  pA : ⊩ A
  pA = to∞ (ω+ l) (proj₁ (elimW A⊨))
  ⊩B : ∀ {m} (ρ : Ren _ m) → ⊩ ren ρ A
  ⊩B ρ = ren-⊩ ρ pA
  arg : ∀ {m} (ρ : Ren _ m) {u} → ⊩B ρ ∋ u → u ⊨ ren ρ A
  arg ρ u∈ = sem _ ≈-refl (⊩B ρ) u∈

-- Pairs, given the codomain as a type for every renaming and argument.
sem-pair : ∀ {n} {a b A : Term n} {C : Term (suc n)} {l}
  → a ⊨ A → b ⊨ C [ a ]
  → (∀ {m} (ρ : Ren n m) {u} → u ⊨ ren ρ A → ren (extᵣ ρ) C [ u ] ⊨ `Setω l)
  → (a `, b) ⊨ ∃[x⦂ A ] C
sem-pair {a = a} {b} {A} {C} {l} (sem X₁ X₁≈ p₁ m₁) (sem X₂ X₂≈ p₂ m₂) cod =
  sem _ ≈-refl
    (⊩∃ ⇒*-refl (λ ρ → ren ρ X₁) (λ ρ → ≈-ren ρ X₁≈) ⊩B
        (λ ρ {u} u∈ → ren (extᵣ ρ) C [ u ]) (λ ρ u∈ → ≈-refl) ⊩C)
    ⟨ sn-, sa sb , ⟨ q₁ , q₂ ⟩ ⟩
  where
  sa = ∋→SN p₁ m₁
  sb = ∋→SN p₂ m₂
  ⊩B : ∀ {m} (ρ : Ren _ m) → ⊩ ren ρ X₁
  ⊩B ρ = ren-⊩ ρ p₁
  arg : ∀ {m} (ρ : Ren _ m) {u} → ⊩B ρ ∋ u → u ⊨ ren ρ A
  arg ρ u∈ = sem _ (≈-ren ρ X₁≈) (⊩B ρ) u∈
  ⊩C : ∀ {m} (ρ : Ren _ m) {u} (u∈ : ⊩B ρ ∋ u) → ⊩ ren (extᵣ ρ) C [ u ]
  ⊩C ρ u∈ = to∞ (ω+ l) (proj₁ (elimW (cod ρ (arg ρ u∈))))
  q₁ : ⊩B idᵣ ∋ `proj₁ (a `, b)
  q₁ = ⇒-∋ (⊩B idᵣ) (⇒π₁ sb) (subst (λ x → ⊩B idᵣ ∋ x) (ren-id a) (ren-∋ idᵣ p₁ m₁))
  q₂ : ⊩C idᵣ q₁ ∋ `proj₂ (a `, b)
  q₂ = ⇒-∋ (⊩C idᵣ q₁) (⇒π₂ sa)
         (conv p₂ (⊩C idᵣ q₁)
               (≈-trans X₂≈ (≈-trans (≈σ-sub₁ {e = C} (≈-sym (↪→≈ β-proj₁))) (≡→≈ (sym (ren-id-[] C _)))))
               m₂)

-- subst, given the target type exactly.
sem-subst : ∀ {n} {T : Term (suc n)} {u₁ u₂ e₁ e₂ : Term n}
  → SN T → e₁ ⊨ u₁ `≡ u₂ → e₂ ⊨ T [ u₁ ] → ⊩ T [ u₂ ] → `subst T e₁ e₂ ⊨ T [ u₂ ]
sem-subst {T = T} {e₂ = e₂} sT e₁⊨ (sem X₂ X₂≈ p₂ m₂) pT with sem-≡ e₁⊨
... | ⟨ w , ⟨ rs , c ⟩ ⟩ = sem _ ≈-refl pT (⇒*-∋ pT steps (at c))
  where
  steps = ⇒*-map (λ x → `subst T x e₂) ⇒subst rs
  at : _ → pT ∋ `subst T w e₂
  at (inj₁ ⟨ refl , u₁≈u₂ ⟩) =
    ⇒-∋ pT (⇒subst-refl sT) (conv p₂ pT (≈-trans X₂≈ (≈σ-sub₁ {e = T} u₁≈u₂)) m₂)
  at (inj₂ sw) = SNe→∋ pT (ne-subst sT sw (∋→SN p₂ m₂))

-- Type formers ---------------------------------------------------------------------------

data Former : Set where
  ∀ᶠ ∃ᶠ : Former

former : Former → ∀ {n} → Term n → Term (suc n) → Term n
former ∀ᶠ = ∀[x⦂_]_
former ∃ᶠ = ∃[x⦂_]_

snF : ∀ (f : Former) {n} {B : Term n} {C} → SN B → SN C → SN (former f B C)
snF ∀ᶠ = sn-∀
snF ∃ᶠ = sn-∃

module AtStratum (β : Stratum) where
  private
    module Rβ = LogRel (kit β)
    module Pβ = Rβ.Properties (laws β)

  -- A type former at stratum β with exact families.
  mk : ∀ (f : Former) {n} {B : Term n} {C} (pB : ⊩⟨ β ⟩ B)
    → (∀ {m} (ρ : Ren n m) {u} → Pβ.ren-⊩ ρ pB Rβ.∋ u → ⊩⟨ β ⟩ ren (extᵣ ρ) C [ u ])
    → ⊩⟨ β ⟩ former f B C
  mk ∀ᶠ {B = B} {C} pB cod =
    Rβ.⊩∀ ⇒*-refl (λ ρ → ren ρ B) (λ ρ → ≈-refl) (λ ρ → Pβ.ren-⊩ ρ pB)
          (λ ρ {u} _ → ren (extᵣ ρ) C [ u ]) (λ ρ u∈ → ≈-refl) cod
  mk ∃ᶠ {B = B} {C} pB cod =
    Rβ.⊩∃ ⇒*-refl (λ ρ → ren ρ B) (λ ρ → ≈-refl) (λ ρ → Pβ.ren-⊩ ρ pB)
          (λ ρ {u} _ → ren (extᵣ ρ) C [ u ]) (λ ρ u∈ → ≈-refl) cod

  -- An argument of such a family, semantically.
  arg : ∀ {n m} {B : Term n} {u} (pB : ⊩⟨ β ⟩ B) (ρ : Ren n m) → Pβ.ren-⊩ ρ pB Rβ.∋ u → u ⊨ ren ρ B
  arg pB ρ u∈ = sem _ ≈-refl (To∞.lift β (Pβ.ren-⊩ ρ pB)) (To∞.lift-∋ β (Pβ.ren-⊩ ρ pB) u∈)

  ren-⊩β : ∀ {m n} {B : Term m} (ρ : Ren m n) → ⊩⟨ β ⟩ B → ⊩⟨ β ⟩ ren ρ B
  ren-⊩β = Pβ.ren-⊩

-- Small type formers: domain in Set l₁, codomain in Set l₂ (not depending on x).
sem-formerF : ∀ (f : Former) {n} {A : Term n} {C : Term (suc n)} {L₁ L₂ : Lvl n}
  → A ⊨ `Setn L₁
  → (∀ {m} (ρ : Ren n m) {u} → u ⊨ ren ρ A → ren (extᵣ ρ) C [ u ] ⊨ `Setn (ren ρ L₂))
  → former f A C ⊨ `Setn (L₁ `⊔ L₂)
sem-formerF f {A = A} {C} {L₁} {L₂} A⊨ cod with elimF A⊨
... | ⟨ j₁ , ⟨ x₁ , ⟨ pA , sA ⟩ ⟩ ⟩ with elimF (cod wk (sem-fresh (to∞ (fin j₁) pA)))
...   | ⟨ j₂ , ⟨ x₂ , ⟨ _ , sC ⟩ ⟩ ⟩ =
  introF (⟦≡⟧⁺-⊔ x₁ (⟦≡⟧⁺-str x₂))
    ⟨ AtStratum.mk (fin j) f pA' codβ , snF f sA (subst SN (ext-wk-0 C) sC) ⟩
  where
  j = j₁ ⊔ j₂
  pA' : ⊩⟨ fin j ⟩ A
  pA' = Up.lift (fin≤ (m≤m⊔n j₁ j₂)) pA
  codβ : ∀ {m} (ρ : Ren _ m) {u} → _ → ⊩⟨ fin j ⟩ ren (extᵣ ρ) C [ u ]
  codβ ρ u∈ with elimF (cod ρ (AtStratum.arg (fin j) pA' ρ u∈))
  ... | ⟨ j' , ⟨ y , ⟨ pC , _ ⟩ ⟩ ⟩ rewrite ⟦≡⟧⁺-unique ≈-refl y (⟦≡⟧⁺-ren ρ (⟦≡⟧⁺-str x₂)) =
    Up.lift (fin≤ (m≤n⊔m j₁ j₂)) pC

-- Large type formers: domain in Setω l₁, codomain in Setω l₂.
sem-formerW : ∀ (f : Former) {n} {A : Term n} {C : Term (suc n)} {l₁ l₂}
  → A ⊨ `Setω l₁
  → (∀ {m} (ρ : Ren n m) {u} → u ⊨ ren ρ A → ren (extᵣ ρ) C [ u ] ⊨ `Setω l₂)
  → former f A C ⊨ `Setω (l₁ ⊔ l₂)
sem-formerW f {A = A} {C} {l₁} {l₂} A⊨ cod =
  introW ⟨ AtStratum.mk (ω+ (l₁ ⊔ l₂)) f pA' codβ , snF f sA (subst SN (ext-wk-0 C) sC) ⟩
  where
  pA = proj₁ (elimW A⊨)
  sA = proj₂ (elimW A⊨)
  sC = proj₂ (elimW (cod wk (sem-fresh (to∞ (ω+ l₁) pA))))
  pA' : ⊩⟨ ω+ (l₁ ⊔ l₂) ⟩ A
  pA' = Up.lift (ω≤ (m≤m⊔n l₁ l₂)) pA
  codβ : ∀ {m} (ρ : Ren _ m) {u} → _ → ⊩⟨ ω+ (l₁ ⊔ l₂) ⟩ ren (extᵣ ρ) C [ u ]
  codβ ρ u∈ = Up.lift (ω≤ (m≤n⊔m l₁ l₂)) (proj₁ (elimW (cod ρ (AtStratum.arg (ω+ (l₁ ⊔ l₂)) pA' ρ u∈))))

-- Level-dependent type formers: domain in Setω l₁, codomain in some Set L.
sem-formerD : ∀ (f : Former) {n} {A : Term n} {C : Term (suc n)} {l₁}
  → A ⊨ `Setω l₁
  → (∀ {m} (ρ : Ren n m) {u} → u ⊨ ren ρ A → Σ (Lvl m) λ L → ren (extᵣ ρ) C [ u ] ⊨ `Setn L)
  → former f A C ⊨ `Setω l₁
sem-formerD f {A = A} {C} {l₁} A⊨ cod =
  introW ⟨ AtStratum.mk (ω+ l₁) f pA codβ , snF f sA (subst SN (ext-wk-0 C) sC) ⟩
  where
  pA = proj₁ (elimW A⊨)
  sA = proj₂ (elimW A⊨)
  sC = proj₂ (proj₂ (proj₂ (elimF (proj₂ (cod wk (sem-fresh (to∞ (ω+ l₁) pA)))))))
  codβ : ∀ {m} (ρ : Ren _ m) {u} → _ → ⊩⟨ ω+ l₁ ⟩ ren (extᵣ ρ) C [ u ]
  codβ ρ u∈ = Up.lift finω (proj₁ (proj₂ (proj₂ (elimF (proj₂ (cod ρ (AtStratum.arg (ω+ l₁) pA ρ u∈)))))))

-- Reducible substitutions -----------------------------------------------------------------

RedSub : ∀ {n m} → Context n → Sub n m → Set
RedSub Γ σ = ∀ x → σ x ⊨ sub σ (lookup Γ x)

RedSub-ren : ∀ {n m k} {Γ : Context n} {σ : Sub n m} → RedSub Γ σ → (ρ : Ren m k) → RedSub Γ (ρ ∘ᵣₛ σ)
RedSub-ren {Γ = Γ} {σ} θ ρ x = sem-conv (sem-ren ρ (θ x)) (≡→≈ (fusion-∘ᵣₛ ρ σ (lookup Γ x)))

RedSub-ext : ∀ {n m} {Γ : Context n} {σ : Sub n m} {A : Term n} {u : Term m}
  → RedSub Γ σ → u ⊨ sub σ A → RedSub (Γ , A) (σ ▸ u)
RedSub-ext {σ = σ} {A} {u} θ u⊨ zero    = sem-conv u⊨ (≡→≈ (sym (▸-wk σ u A)))
RedSub-ext {Γ = Γ} {σ} {u = u} θ u⊨ (suc x) = sem-conv (θ x) (≡→≈ (sym (▸-wk σ u (lookup Γ x))))

-- Extending a renamed reducible substitution by an argument.
inst : ∀ {n m k} {Γ : Context n} {σ : Sub n m} {A : Term n} {u : Term k}
  → RedSub Γ σ → (ρ : Ren m k) → u ⊨ ren ρ (sub σ A) → RedSub (Γ , A) ((ρ ∘ᵣₛ σ) ▸ u)
inst {Γ = Γ} {σ = σ} {A} θ ρ u⊨ = RedSub-ext (RedSub-ren {Γ = Γ} θ ρ) (sem-conv u⊨ (≡→≈ (fusion-∘ᵣₛ ρ σ A)))

-- Reading a body under an instance as a body under the extended substitution.
inst-term : ∀ {n m k} {σ : Sub n m} (ρ : Ren m k) {u : Term k} {b : Term (suc n)} {T : Term k}
  → sub ((ρ ∘ᵣₛ σ) ▸ u) b ⊨ T → ren (extᵣ ρ) (sub (extₛ σ) b) [ u ] ⊨ T
inst-term {σ = σ} ρ {u} {b} {T} x = subst (_⊨ T) (sym (ren-ext-[] ρ σ b u)) x

inst-lvl : ∀ {n m k} (σ : Sub n m) (ρ : Ren m k) (u : Term k) (l : Lvl n)
  → sub ((ρ ∘ᵣₛ σ) ▸ u) (ren wk l) ≡ ren ρ (sub σ l)
inst-lvl σ ρ u l = trans (▸-wk (ρ ∘ᵣₛ σ) u l) (sym (fusion-∘ᵣₛ ρ σ l))

-- The fundamental theorem --------------------------------------------------------------------

fund  : ∀ {n m} {Γ : Context n} {σ : Sub n m} {e t : Term n} → RedSub Γ σ → Γ ⊢ e ⦂ t → sub σ e ⊨ sub σ t
fundₗ : ∀ {n m} {Γ : Context n} {σ : Sub n m} {l : Lvl n} → RedSub Γ σ → Γ ⊢ₗ l → SN (sub σ l)

fund θ (⊢-` x refl) = θ x
fund {σ = σ} θ (⊢-λ {e = b} {t₂ = t₂} d₁ d₂) =
  sem-λ (fund θ d₁) (λ ρ u⊨ →
    let r = fund (inst θ ρ u⊨) d₂
    in sem-conv (inst-term ρ {b = b} r) (≡→≈ (sym (ren-ext-[] ρ σ t₂ _))))
fund {σ = σ} θ (⊢-· {e₂ = e₂} {t₂ = t₂} d₁ d₂) =
  sem-conv (sem-app (fund θ d₁) (fund θ d₂)) (≡→≈ (sym (sub-[] σ t₂ e₂)))
fund {σ = σ} θ (⊢-∀ {l₂ = l₂} {t₂ = t₂} d₁ d₂ _) =
  sem-formerF ∀ᶠ (fund θ d₁) (λ ρ {u} u⊨ →
    sem-conv (inst-term ρ {b = t₂} (fund (inst θ ρ u⊨) d₂)) (≡→≈ (cong `Setn_ (inst-lvl σ ρ u l₂))))
fund {σ = σ} θ (⊢-∀ω {t₂ = t₂} d₁ d₂) =
  sem-formerW ∀ᶠ (fund θ d₁) (λ ρ u⊨ → inst-term ρ {b = t₂} (fund (inst θ ρ u⊨) d₂))
fund {σ = σ} θ (⊢-∀-dep {t₂ = t₂} {l₂ = l₂} d₁ d₂) =
  sem-formerD ∀ᶠ (fund θ d₁) (λ ρ {u} u⊨ → ⟨ _ , inst-term ρ {b = t₂} (fund (inst θ ρ u⊨) d₂) ⟩)
fund {σ = σ} θ (⊢-≈ t≈t' d) = sem-conv (fund θ d) (≈-sub σ t≈t')
fund {σ = σ} θ (⊢-∃ {l₂ = l₂} {t₂ = t₂} d₁ d₂ _) =
  sem-formerF ∃ᶠ (fund θ d₁) (λ ρ {u} u⊨ →
    sem-conv (inst-term ρ {b = t₂} (fund (inst θ ρ u⊨) d₂)) (≡→≈ (cong `Setn_ (inst-lvl σ ρ u l₂))))
fund {σ = σ} θ (⊢-∃ω {t₂ = t₂} d₁ d₂) =
  sem-formerW ∃ᶠ (fund θ d₁) (λ ρ u⊨ → inst-term ρ {b = t₂} (fund (inst θ ρ u⊨) d₂))
fund {σ = σ} θ (⊢-∃-dep {t₂ = t₂} {l₂ = l₂} d₁ d₂) =
  sem-formerD ∃ᶠ (fund θ d₁) (λ ρ {u} u⊨ → ⟨ _ , inst-term ρ {b = t₂} (fund (inst θ ρ u⊨) d₂) ⟩)
fund {σ = σ} θ (⊢-, {e₁ = e₁} {t₂ = t₂} d₁ d₂ d₃) =
  sem-pair (fund θ d₁) (sem-conv (fund θ d₂) (≡→≈ (sub-[] σ t₂ e₁)))
    (λ ρ u⊨ → inst-term ρ {b = t₂} (fund (inst θ ρ u⊨) d₃))
fund θ (⊢-proj₁ d) = proj₁ (sem-proj (fund θ d))
fund {σ = σ} θ (⊢-proj₂ {e = e} {t₂ = t₂} d) =
  sem-conv (proj₂ (sem-proj (fund θ d))) (≡→≈ (sym (sub-[] σ t₂ (`proj₁ e))))
fund θ (⊢-≡ dt d₁ d₂) with elimF (fund θ dt)
... | ⟨ j , ⟨ x , _ ⟩ ⟩ = introF x ⟨ LogRel.⊩≡ ⇒*-refl , sn-≡ (sem-SN (fund θ d₁)) (sem-SN (fund θ d₂)) ⟩
fund θ (⊢-refl d) = sem _ ≈-refl (⊩≡ ⇒*-refl) ⟨ sn-refl , ⟨ `refl , ⟨ ⇒*-refl , inj₁ ⟨ refl , ≈-refl ⟩ ⟩ ⟩ ⟩
fund {Γ = Γ} {σ = σ} θ (⊢-subst {e₁ = e₁} {e₂} {u₁} {u₂} {l} {t'} {t} dt du₁ du₂ de₁ de₂) =
  sem-conv (sem-subst sT (fund θ de₁) (sem-conv (fund θ de₂) (≡→≈ (sub-[] σ t u₁))) pT)
           (≡→≈ (sym (sub-[] σ t u₂)))
  where
  u₂⊨ = fund θ du₂
  θ₂ = RedSub-ext θ u₂⊨
  pT : ⊩ sub (extₛ σ) t [ sub σ u₂ ]
  pT with elimF (fund θ₂ dt)
  ... | ⟨ j , ⟨ _ , ⟨ p , _ ⟩ ⟩ ⟩ = subst ⊩_ (sym (ext-[] σ t (sub σ u₂))) (to∞ (fin j) p)
  θ₀ = RedSub-ext (RedSub-ren {Γ = Γ} θ wk) (sem-conv (sem-var u₂⊨) (≡→≈ (fusion-∘ᵣₛ wk σ t')))
  sT : SN (sub (extₛ σ) t)
  sT = subst (λ τ → SN (sub τ t)) (sym (ext≡ σ)) (sem-SN (fund θ₀ dt))
fund θ (⊢-Setn dl) with SN→⟦≡⟧⁺ (fundₗ θ dl)
... | ⟨ j , x ⟩ = introF (⟦≡⟧⁺-lsuc x) ⟨ LogRel.⊩U ⇒*-refl (inj₁ (isSetn x)) , sn-Setn (fundₗ θ dl) ⟩
fund θ (⊢-Setω {l = m}) = introW {m = suc m} ⟨ LogRel.⊩U ⇒*-refl (inj₁ isSetω) , sn-Setω ⟩
fund θ (⊢-lvl dl) =
  let s = fundₗ θ dl in sem _ ≈-refl (⊩Level ⇒*-refl) ⟨ sn-lvl s , sn-⇒ ⇒latom s ⟩
fund θ ⊢-Level = introF ⟦≡⟧⁺-lzero ⟨ LogRel.⊩Level ⇒*-refl , sn-Level ⟩
fund θ (⊢-Set<Setω d) with elimF (fund θ d)
... | ⟨ j , ⟨ _ , ⟨ p , s ⟩ ⟩ ⟩ = introW ⟨ Up.lift finω p , s ⟩
fund θ ⊢-tt = sem _ ≈-refl (⊩Unit ⇒*-refl) sn-tt
fund θ ⊢-Unit = introF ⟦≡⟧⁺-lzero ⟨ LogRel.⊩Unit ⇒*-refl , sn-Unit ⟩
fund θ ⊢-ℕ = introF ⟦≡⟧⁺-lzero ⟨ LogRel.⊩ℕ ⇒*-refl , sn-ℕ ⟩
fund θ ⊢-False = introF ⟦≡⟧⁺-lzero ⟨ LogRel.⊩False ⇒*-refl , sn-False ⟩
fund {σ = σ} θ (⊢-absurd {P = P} {l = l} dP de) with elimW (fund θ dP) | sem-False (fund θ de)
... | ⟨ pP , sP ⟩ | ⟨ w , ⟨ rs , sw ⟩ ⟩ =
  sem _ ≈-refl q (⇒*-∋ q (⇒*-map (`absurd (sub σ P)) ⇒absurd rs) (SNe→∋ q (ne-absurd sP sw)))
  where q = to∞ (ω+ l) pP
fund θ ⊢-zero = nat⊨ (nat-zero ⇒*-refl)
fund θ (⊢-suc d) = nat⊨ (nat-suc ⇒*-refl (sem-ℕ (fund θ d)))
fund {σ = σ} θ (⊢-natrec {P = P} dP dz ds dt) =
  sem-natrec (motiveF (fund θ dP)) (sem-SN (fund θ dP)) (fund θ dz)
             (sem-conv (fund θ ds) (≡→≈ (natrec-step-sub σ P))) (sem-ℕ (fund θ dt))
fund {σ = σ} θ (⊢-natrecω {P = P} dP dz ds dt) =
  sem-natrec (motiveW (fund θ dP)) (sem-SN (fund θ dP)) (fund θ dz)
             (sem-conv (fund θ ds) (≡→≈ (natrec-step-sub σ P))) (sem-ℕ (fund θ dt))

fundₗ θ (⊢-latom d) = sem-Level (fund θ d)
fundₗ θ ⊢-lzero     = sn-lzero
fundₗ θ (⊢-lsuc d)  = sn-lsuc (fundₗ θ d)
fundₗ θ (⊢-⊔ d₁ d₂) = sn-⊔ (fundₗ θ d₁) (fundₗ θ d₂)

-- Well-formed contexts give the reducible identity substitution -------------------------------

private
  wk-id : ∀ {s n} (e : Tm s n) → ren wk (sub idₛ e) ≡ sub idₛ (ren wk e)
  wk-id e = trans (cong (ren wk) (sub-id e)) (sym (sub-id (ren wk e)))

idRed : ∀ {n} {Γ : Context n} → ⊢ Γ → RedSub Γ idₛ
idRed (⊢, {A = A} {m} wf dA) zero =
  sem-conv (sem (ren wk (sub idₛ A)) ≈-refl q (SNe→∋ q ne-`)) (≡→≈ (wk-id A))
  where
  q = ren-⊩ wk (to∞ (ω+ m) (proj₁ (elimW (fund (idRed wf) dA))))
idRed (⊢, {Γ = Γ} wf dA) (suc x) = sem-conv (sem-ren wk (idRed wf x)) (≡→≈ (wk-id (lookup Γ x)))

-- Strong normalisation (inductively) of well-typed terms and well-formed levels.
sn-wt : ∀ {n} {Γ : Context n} {e t : Term n} → ⊢ Γ → Γ ⊢ e ⦂ t → SN e
sn-wt {e = e} wf d = subst SN (sub-id e) (sem-SN (fund (idRed wf) d))

sn-wtₗ : ∀ {n} {Γ : Context n} {l : Lvl n} → ⊢ Γ → Γ ⊢ₗ l → SN l
sn-wtₗ {l = l} wf d = subst SN (sub-id l) (fundₗ (idRed wf) d)

-- Normalisation and decidability of conversion -----------------------------------------------------

normalisation : Normalisation
normalisation = SNᵢ→Normalisation sn-wt

normalisationₗ : Normalisationₗ
normalisationₗ = SNᵢₗ→Normalisationₗ sn-wtₗ

decidable-≈ : Decidable-≈
decidable-≈ = SNᵢ→Decidable-≈ sn-wt

decidable-≈ₗ : Decidable-≈ₗ
decidable-≈ₗ = SNᵢₗ→Decidable-≈ₗ sn-wtₗ
