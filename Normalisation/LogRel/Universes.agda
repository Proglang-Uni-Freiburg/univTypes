module univTypes.Normalisation.LogRel.Universes where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Maybe using (just)
open import Data.Nat using (ℕ; zero; suc; _≤_; _+_)
open import Data.Nat.Properties using (m≤n⇒∃[o]m+o≡n; +-comm)
open import Data.Product using (Σ; _×_; ∃-syntax; proj₁; proj₂) renaming (_,_ to ⟨_,_⟩)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)

open import univTypes.Specification
open import univTypes.Metatheory.Confluence.Conversion using (≈-sym; ≈-trans)
open import univTypes.Metatheory.Typing.Inversion
  using (invert-≈-Setn; invert-≈-Setω; ↪~*-Setn-shape; ↪~*-Setω-shape)
open import univTypes.Metatheory.Typing.Progress using (hSet; head)
open import univTypes.Normalisation.SN.Inductive
open import univTypes.Normalisation.SN.Properties
open import univTypes.Normalisation.LogRel.LevelValue
open import univTypes.Normalisation.LogRel.Core
open import univTypes.Normalisation.LogRel.Lift

-- The universe hierarchy of the logical relation.
--
-- Strata: fin k (types of Set k) below ω+ m (types of Setω m), ordered
--   fin 0 < fin 1 < … < ω+ 0 < ω+ 1 < … .
-- The kit at a stratum contains the universes of the lower strata; members
-- of a universe are the reducible types of its stratum (with SN). Kits are
-- built by structural recursion: kitF (suc k) adds Set k to kitF k, kitW 0
-- has all Set j, kitW (suc m) adds Setω m to kitW m.
--
-- kit∞ contains every universe. Its relation is used for type annotations in
-- the fundamental theorem, where no stratum needs to be fixed; universe
-- members are always reducible at their exact stratum.

data IsSetn {n} (j : ℕ) : Term n → Set where
  isSetn : ∀ {l : Lvl n} → l ⟦≡⟧⁺ j → IsSetn j (`Setn l)

data IsSetω {n} (m : ℕ) : Term n → Set where
  isSetω : IsSetω m (`Setω m)

-- Finite strata.
UnivF : ℕ → ∀ {n} → Term n → Set
memF  : ∀ k {n} {U : Term n} → UnivF k U → Term n → Set
kitF  : ℕ → Kit

UnivF zero    U = ⊥
UnivF (suc k) U = IsSetn k U ⊎ UnivF k U

memF zero    ()       _
memF (suc k) (inj₁ _) B = LogRel.⊩_ (kitF k) B × SN B
memF (suc k) (inj₂ u) B = memF k u B

kitF k = record { Univ = UnivF k ; _∋ᵁ_ = memF k }

-- ω strata.
UnivW : ℕ → ∀ {n} → Term n → Set
memW  : ∀ m {n} {U : Term n} → UnivW m U → Term n → Set
kitW  : ℕ → Kit

UnivW zero    U = Σ ℕ (λ j → IsSetn j U)
UnivW (suc m) U = IsSetω m U ⊎ UnivW m U

memW zero    ⟨ j , _ ⟩ B = LogRel.⊩_ (kitF j) B × SN B
memW (suc m) (inj₁ _)  B = LogRel.⊩_ (kitW m) B × SN B
memW (suc m) (inj₂ u)  B = memW m u B

kitW m = record { Univ = UnivW m ; _∋ᵁ_ = memW m }

data Stratum : Set where
  fin : ℕ → Stratum
  ω+  : ℕ → Stratum

kit : Stratum → Kit
kit (fin k) = kitF k
kit (ω+ m)  = kitW m

infix 4 ⊩⟨_⟩_

⊩⟨_⟩_ : ∀ {n} → Stratum → Term n → Set
⊩⟨ α ⟩ A = LogRel.⊩_ (kit α) A

-- Members of a universe at stratum β.
El : ∀ {n} → Stratum → Term n → Set
El β B = ⊩⟨ β ⟩ B × SN B

record Iso (P Q : Set) : Set where
  constructor iso
  field
    to   : P → Q
    from : Q → P

-- Every universe of a kit is Set j or Setω m, with the members of its stratum.
Class : (K : Kit) → ∀ {n} {U : Term n} → Kit.Univ K U → Set
Class K {U = U} u =
    (Σ ℕ λ j → IsSetn j U × (∀ {e} → Iso (Kit._∋ᵁ_ K u e) (El (fin j) e)))
  ⊎ (Σ ℕ λ m → IsSetω m U × (∀ {e} → Iso (Kit._∋ᵁ_ K u e) (El (ω+ m) e)))

private
  idIso : ∀ {P} → Iso P P
  idIso = iso (λ x → x) (λ x → x)

finF : ∀ k {n} {U : Term n} (u : UnivF k U) → Σ ℕ λ j → IsSetn j U × (∀ {e} → Iso (memF k u e) (El (fin j) e))
finF (suc k) (inj₁ s) = ⟨ k , ⟨ s , idIso ⟩ ⟩
finF (suc k) (inj₂ u) = finF k u

classW : ∀ m {n} {U : Term n} (u : UnivW m U) → Class (kitW m) u
classW zero    ⟨ j , s ⟩       = inj₁ ⟨ j , ⟨ s , idIso ⟩ ⟩
classW (suc m) (inj₁ isSetω)  = inj₂ ⟨ m , ⟨ isSetω , idIso ⟩ ⟩
classW (suc m) (inj₂ u)       = classW m u

class : ∀ α {n} {U : Term n} (u : Kit.Univ (kit α) U) → Class (kit α) u
class (fin k) u = inj₁ (finF k u)
class (ω+ m)  u = classW m u

-- Laws from the classification ---------------------------------------------------

Setn≉Setω : ∀ {n} {l : Lvl n} {m} → `Setn l ≈ `Setω m → ⊥
Setn≉Setω (mk-≈ _ p q) with ↪~*-Setn-shape p | ↪~*-Setω-shape q
... | ⟨ _ , ⟨ refl , _ ⟩ ⟩ | ()

private
  levels≡ : ∀ {n} {U U' : Term n} {j j'} → IsSetn j U → IsSetn j' U' → U ≈ U' → j ≡ j'
  levels≡ (isSetn x) (isSetn y) eq = ⟦≡⟧⁺-unique (invert-≈-Setn eq) x y

  ω≡ : ∀ {n} {U U' : Term n} {m m'} → IsSetω m U → IsSetω m' U' → U ≈ U' → m ≡ m'
  ω≡ isSetω isSetω eq = invert-≈-Setω eq

  n≉ω : ∀ {n} {U U' : Term n} {j m} → IsSetn j U → IsSetω m U' → U ≈ U' → ⊥
  n≉ω (isSetn _) isSetω eq = Setn≉Setω eq

module _ (K : Kit) where
  open Kit K

  head-class : ∀ {n} {U : Term n} {u : Univ U} → Class K u → head U ≡ just hSet
  head-class (inj₁ ⟨ _ , ⟨ isSetn _ , _ ⟩ ⟩) = refl
  head-class (inj₂ ⟨ _ , ⟨ isSetω , _ ⟩ ⟩)   = refl

  SN-class : ∀ {n} {U e : Term n} {u : Univ U} → Class K u → u ∋ᵁ e → SN e
  SN-class (inj₁ ⟨ _ , ⟨ _ , i ⟩ ⟩) x = proj₂ (Iso.to i x)
  SN-class (inj₂ ⟨ _ , ⟨ _ , i ⟩ ⟩) x = proj₂ (Iso.to i x)

  SNe-class : ∀ {n} {U e : Term n} {u : Univ U} → Class K u → SNe e → u ∋ᵁ e
  SNe-class (inj₁ ⟨ j , ⟨ _ , i ⟩ ⟩) s = Iso.from i ⟨ LogRel.⊩ne ⇒*-refl s , sn-ne s ⟩
  SNe-class (inj₂ ⟨ m , ⟨ _ , i ⟩ ⟩) s = Iso.from i ⟨ LogRel.⊩ne ⇒*-refl s , sn-ne s ⟩

  ⇒-class : ∀ {n} {U e e' : Term n} {u : Univ U} → Class K u → e ⇒ e' → u ∋ᵁ e' → u ∋ᵁ e
  ⇒-class (inj₁ ⟨ j , ⟨ _ , i ⟩ ⟩) r x with Iso.to i x
  ... | ⟨ p , s ⟩ = Iso.from i ⟨ LogRel.⇒*-⊩ (kit (fin j)) (⇒*-step r ⇒*-refl) p , sn-⇒ r s ⟩
  ⇒-class (inj₂ ⟨ m , ⟨ _ , i ⟩ ⟩) r x with Iso.to i x
  ... | ⟨ p , s ⟩ = Iso.from i ⟨ LogRel.⇒*-⊩ (kit (ω+ m)) (⇒*-step r ⇒*-refl) p , sn-⇒ r s ⟩

conv-class : ∀ (K K' : Kit) {n} {U U' e : Term n} {u : Kit.Univ K U} {u' : Kit.Univ K' U'}
  → Class K u → Class K' u' → U ≈ U' → Kit._∋ᵁ_ K u e → Kit._∋ᵁ_ K' u' e
conv-class K K' (inj₁ ⟨ j , ⟨ s , i ⟩ ⟩) (inj₁ ⟨ j' , ⟨ s' , i' ⟩ ⟩) eq x
  rewrite levels≡ s s' eq = Iso.from i' (Iso.to i x)
conv-class K K' (inj₂ ⟨ m , ⟨ s , i ⟩ ⟩) (inj₂ ⟨ m' , ⟨ s' , i' ⟩ ⟩) eq x
  rewrite ω≡ s s' eq = Iso.from i' (Iso.to i x)
conv-class K K' (inj₁ ⟨ _ , ⟨ s , _ ⟩ ⟩) (inj₂ ⟨ _ , ⟨ s' , _ ⟩ ⟩) eq x = ⊥-elim (n≉ω s s' eq)
conv-class K K' (inj₂ ⟨ _ , ⟨ s , _ ⟩ ⟩) (inj₁ ⟨ _ , ⟨ s' , _ ⟩ ⟩) eq x = ⊥-elim (n≉ω s' s (≈-sym eq))

-- Renaming of universes, and the laws of all kits ---------------------------------

renF   : ∀ k {m n} {U : Term m} (ρ : Ren m n) → UnivF k U → UnivF k (ren ρ U)
renF-∋ : ∀ k {m n} {U e : Term m} (ρ : Ren m n) (u : UnivF k U) → memF k u e → memF k (renF k ρ u) (ren ρ e)
lawsF  : ∀ k → KitLaws (kitF k)

renF (suc k) ρ (inj₁ (isSetn x)) = inj₁ (isSetn (⟦≡⟧⁺-ren ρ x))
renF (suc k) ρ (inj₂ u)          = inj₂ (renF k ρ u)

renF-∋ (suc k) ρ (inj₁ (isSetn x)) ⟨ p , s ⟩ =
  ⟨ LogRel.Properties.ren-⊩ (kitF k) (lawsF k) ρ p , SN-ren ρ s ⟩
renF-∋ (suc k) ρ (inj₂ u) x = renF-∋ k ρ u x

lawsF k = record
  { ⊩U-head = λ u → head-class (kit (fin k)) (class (fin k) u)
  ; ∋ᵁ-conv = λ u u' eq → conv-class (kit (fin k)) (kit (fin k)) (class (fin k) u) (class (fin k) u') eq
  ; ∋ᵁ-SN   = λ u → SN-class (kit (fin k)) (class (fin k) u)
  ; ∋ᵁ-SNe  = λ u → SNe-class (kit (fin k)) (class (fin k) u)
  ; ∋ᵁ-⇒    = λ u → ⇒-class (kit (fin k)) (class (fin k) u)
  ; ren-⊩U  = renF k
  ; ren-∋ᵁ  = renF-∋ k
  }

renW   : ∀ m {k n} {U : Term k} (ρ : Ren k n) → UnivW m U → UnivW m (ren ρ U)
renW-∋ : ∀ m {k n} {U e : Term k} (ρ : Ren k n) (u : UnivW m U) → memW m u e → memW m (renW m ρ u) (ren ρ e)
lawsW  : ∀ m → KitLaws (kitW m)

renW zero    ρ ⟨ j , isSetn x ⟩ = ⟨ j , isSetn (⟦≡⟧⁺-ren ρ x) ⟩
renW (suc m) ρ (inj₁ isSetω)    = inj₁ isSetω
renW (suc m) ρ (inj₂ u)         = inj₂ (renW m ρ u)

renW-∋ zero    ρ ⟨ j , isSetn x ⟩ ⟨ p , s ⟩ =
  ⟨ LogRel.Properties.ren-⊩ (kitF j) (lawsF j) ρ p , SN-ren ρ s ⟩
renW-∋ (suc m) ρ (inj₁ isSetω) ⟨ p , s ⟩ =
  ⟨ LogRel.Properties.ren-⊩ (kitW m) (lawsW m) ρ p , SN-ren ρ s ⟩
renW-∋ (suc m) ρ (inj₂ u) x = renW-∋ m ρ u x

lawsW m = record
  { ⊩U-head = λ u → head-class (kit (ω+ m)) (class (ω+ m) u)
  ; ∋ᵁ-conv = λ u u' eq → conv-class (kit (ω+ m)) (kit (ω+ m)) (class (ω+ m) u) (class (ω+ m) u') eq
  ; ∋ᵁ-SN   = λ u → SN-class (kit (ω+ m)) (class (ω+ m) u)
  ; ∋ᵁ-SNe  = λ u → SNe-class (kit (ω+ m)) (class (ω+ m) u)
  ; ∋ᵁ-⇒    = λ u → ⇒-class (kit (ω+ m)) (class (ω+ m) u)
  ; ren-⊩U  = renW m
  ; ren-∋ᵁ  = renW-∋ m
  }

laws : ∀ α → KitLaws (kit α)
laws (fin k) = lawsF k
laws (ω+ m)  = lawsW m

-- The kit of all universes -----------------------------------------------------------

kit∞ : Kit
kit∞ = record
  { Univ = λ U → Σ Stratum (λ α → Kit.Univ (kit α) U)
  ; _∋ᵁ_ = λ { ⟨ α , u ⟩ e → Kit._∋ᵁ_ (kit α) u e }
  }

laws∞ : KitLaws kit∞
laws∞ = record
  { ⊩U-head = λ { ⟨ α , u ⟩ → head-class (kit α) (class α u) }
  ; ∋ᵁ-conv = λ { ⟨ α , u ⟩ ⟨ α' , u' ⟩ eq → conv-class (kit α) (kit α') (class α u) (class α' u') eq }
  ; ∋ᵁ-SN   = λ { ⟨ α , u ⟩ → SN-class (kit α) (class α u) }
  ; ∋ᵁ-SNe  = λ { ⟨ α , u ⟩ → SNe-class (kit α) (class α u) }
  ; ∋ᵁ-⇒    = λ { ⟨ α , u ⟩ → ⇒-class (kit α) (class α u) }
  ; ren-⊩U  = λ { ρ ⟨ α , u ⟩ → ⟨ α , KitLaws.ren-⊩U (laws α) ρ u ⟩ }
  ; ren-∋ᵁ  = λ { ρ ⟨ α , u ⟩ → KitLaws.ren-∋ᵁ (laws α) ρ u }
  }

module R∞ = LogRel kit∞
module P∞ = R∞.Properties laws∞

-- Cumulativity between strata ---------------------------------------------------------

embF : ∀ k → KitEmb (kitF k) (kitF (suc k))
embF k = record { emb = inj₂ ; to = λ u x → x ; from = λ u x → x }

embW : ∀ m → KitEmb (kitW m) (kitW (suc m))
embW m = record { emb = inj₂ ; to = λ u x → x ; from = λ u x → x }

embFW : ∀ k → KitEmb (kitF k) (kitW 0)
embFW k = record
  { emb  = λ u → ⟨ proj₁ (finF k u) , proj₁ (proj₂ (finF k u)) ⟩
  ; to   = λ u x → Iso.to (proj₂ (proj₂ (finF k u))) x
  ; from = λ u x → Iso.from (proj₂ (proj₂ (finF k u))) x
  }

private
  embF+ : ∀ j d → KitEmb (kitF j) (kitF (d + j))
  embF+ j zero    = idᴱ
  embF+ j (suc d) = embF (d + j) ∘ᴱ embF+ j d

  embW+ : ∀ m d → KitEmb (kitW m) (kitW (d + m))
  embW+ m zero    = idᴱ
  embW+ m (suc d) = embW (d + m) ∘ᴱ embW+ m d

  embF≤ : ∀ {j k} → j ≤ k → KitEmb (kitF j) (kitF k)
  embF≤ {j} {k} j≤k with m≤n⇒∃[o]m+o≡n j≤k
  ... | ⟨ d , eq ⟩ = subst (λ k → KitEmb (kitF j) (kitF k)) (trans (+-comm d j) eq) (embF+ j d)

  embW≤ : ∀ {m m'} → m ≤ m' → KitEmb (kitW m) (kitW m')
  embW≤ {m} {m'} m≤m' with m≤n⇒∃[o]m+o≡n m≤m'
  ... | ⟨ d , eq ⟩ = subst (λ k → KitEmb (kitW m) (kitW k)) (trans (+-comm d m) eq) (embW+ m d)

infix 4 _≤ˢ_

data _≤ˢ_ : Stratum → Stratum → Set where
  fin≤ : ∀ {j k} → j ≤ k → fin j ≤ˢ fin k
  finω : ∀ {j m} → fin j ≤ˢ ω+ m
  ω≤   : ∀ {m m'} → m ≤ m' → ω+ m ≤ˢ ω+ m'

emb≤ : ∀ {α β} → α ≤ˢ β → KitEmb (kit α) (kit β)
emb≤ (fin≤ j≤k)            = embF≤ j≤k
emb≤ (finω {j} {m})        = embW≤ {0} {m} Data.Nat.z≤n ∘ᴱ embFW j
emb≤ (ω≤ m≤m')             = embW≤ m≤m'

emb∞ : ∀ α → KitEmb (kit α) kit∞
emb∞ α = record { emb = λ u → ⟨ α , u ⟩ ; to = λ u x → x ; from = λ u x → x }

module Up {α β} (α≤β : α ≤ˢ β) = Lift (emb≤ α≤β) (laws α)
module To∞ (α : Stratum) = Lift (emb∞ α) (laws α)

-- Universes in the relation of all universes ------------------------------------------

⊩∞Setn : ∀ {n} {l : Lvl n} {j} → l ⟦≡⟧⁺ j → R∞.⊩ `Setn l
⊩∞Setn {j = j} x = R∞.⊩U ⇒*-refl ⟨ fin (suc j) , inj₁ (isSetn x) ⟩

⊩∞Setω : ∀ {n} m → R∞.⊩_ {n} (`Setω m)
⊩∞Setω m = R∞.⊩U ⇒*-refl ⟨ ω+ (suc m) , inj₁ isSetω ⟩

-- The members of a reducible type convertible to a universe.
univ-elim : ∀ {n} {X e : Term n} {L : Lvl n} (p : R∞.⊩ X) → X ≈ `Setn L → p R∞.∋ e
  → Σ ℕ λ j → L ⟦≡⟧⁺ j × El (fin j) e
univ-elim p eq x with P∞.tag-≈ p eq refl
univ-elim (R∞.⊩U r ⟨ α , u ⟩) eq x | refl with class α u
... | inj₁ ⟨ j , ⟨ isSetn y , i ⟩ ⟩ =
  ⟨ j , ⟨ ⟦≡⟧⁺-≈ (invert-≈-Setn (≈-trans (≈-sym (⇒*→≈ r)) eq)) y , Iso.to i x ⟩ ⟩
... | inj₂ ⟨ _ , ⟨ isSetω , _ ⟩ ⟩ = ⊥-elim (Setn≉Setω (≈-sym (≈-trans (≈-sym (⇒*→≈ r)) eq)))
univ-elim (R∞.⊩ne _ _)           eq x | ()
univ-elim (R∞.⊩Level _)          eq x | ()
univ-elim (R∞.⊩Unit _)           eq x | ()
univ-elim (R∞.⊩≡ _)              eq x | ()
univ-elim (R∞.⊩∀ _ _ _ _ _ _ _)  eq x | ()
univ-elim (R∞.⊩∃ _ _ _ _ _ _ _)  eq x | ()

univ-elimω : ∀ {n} {X e : Term n} {m} (p : R∞.⊩ X) → X ≈ `Setω m → p R∞.∋ e → El (ω+ m) e
univ-elimω p eq x with P∞.tag-≈ p eq refl
univ-elimω (R∞.⊩U r ⟨ α , u ⟩) eq x | refl with class α u
... | inj₁ ⟨ _ , ⟨ isSetn _ , _ ⟩ ⟩ = ⊥-elim (Setn≉Setω (≈-trans (≈-sym (⇒*→≈ r)) eq))
... | inj₂ ⟨ m' , ⟨ isSetω , i ⟩ ⟩ rewrite invert-≈-Setω (≈-trans (≈-sym (⇒*→≈ r)) eq) = Iso.to i x
univ-elimω (R∞.⊩ne _ _)           eq x | ()
univ-elimω (R∞.⊩Level _)          eq x | ()
univ-elimω (R∞.⊩Unit _)           eq x | ()
univ-elimω (R∞.⊩≡ _)              eq x | ()
univ-elimω (R∞.⊩∀ _ _ _ _ _ _ _)  eq x | ()
univ-elimω (R∞.⊩∃ _ _ _ _ _ _ _)  eq x | ()
