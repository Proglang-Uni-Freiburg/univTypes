open import univTypes.Model.SetTheory.ZF using (ZF)

module univTypes.Model.SetTheory.Instances.FromZF (Z : ZF) where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Nat using (ℕ; zero; suc; _<_; _≤_; s≤s; z≤n)
open import Data.Nat.Properties using (<-cmp; ≤⇒≤′; n<1+n; ≤-trans; m≤n⇒m<n∨m≡n)
open import Data.Product using (Σ; _×_; proj₁; proj₂) renaming (_,_ to ⟨_,_⟩)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Relation.Nullary using (¬_)

open import univTypes.Model.SetTheory.Interface using (SetTheory; Stratum; fin; ω+; _≤ˢ_; _<ˢ_; fin≤; finω; ω≤; fin<; ω<)
open ZF Z

-- The operations of Model/SetTheory/Interface, built from the ZF axioms (classically,
-- via em). Functions are sets of Kuratowski pairs, numbers von Neumann
-- numerals, and the universes are the given Grothendieck universes.

-- Basics ---------------------------------------------------------------------------------------

sng : V → V
sng a = upair a a

sng-in : ∀ {z a} → z ∈ sng a → z ≡ a
sng-in p with upair-in p
... | inj₁ q = q
... | inj₂ q = q

sng-intro : ∀ {a} → a ∈ sng a
sng-intro = upair-l

∈-≡ : ∀ {z z' x} → z ≡ z' → z ∈ x → z' ∈ x
∈-≡ refl p = p

-- The empty set, from regularity (as in con-leche): univ (fin 1) is
-- nonempty, so it has an ∈-minimal member y; by transitivity every member
-- of y would be a member of univ (fin 1) as well, so y has none.
private
  minimal : Σ V λ y → y ∈ univ (fin 1) × (∀ z → z ∈ y → z ∈ univ (fin 1) → ⊥)
  minimal = regularity (univ (fin 1)) ⟨ univ (fin 0) , univ-fin-suc 0 ⟩

∅ : V
∅ = proj₁ minimal

∉∅ : ∀ {z} → z ∈ ∅ → ⊥
∉∅ {z} z∈ = proj₂ (proj₂ minimal) z z∈ (univ-trans (fin 1) (proj₁ (proj₂ minimal)) z∈)

-- Empty sets are equal to ∅ (extensionality).
empty-∅ : ∀ {e} → (∀ z → z ∈ e → ⊥) → e ≡ ∅
empty-∅ e∅ = ext (λ z z∈ → ⊥-elim (e∅ z z∈)) (λ z z∈ → ⊥-elim (∉∅ z∈))

-- The union of a singleton.
⋃-sng : ∀ a → ⋃ (sng a) ≡ a
⋃-sng a = ext to from
  where
  to : ∀ z → z ∈ ⋃ (sng a) → z ∈ a
  to z p with ⋃-in p
  ... | ⟨ y , ⟨ y∈ , z∈y ⟩ ⟩ = subst (z ∈_) (sng-in y∈) z∈y
  from : ∀ z → z ∈ a → z ∈ ⋃ (sng a)
  from z p = ⋃-intro sng-intro p

-- Separation, from replacement and classical logic.
private
  pick : (V → Set) → V → V
  pick P w with em (P w)
  ... | inj₁ _ = sng w
  ... | inj₂ _ = ∅

sep : (V → Set) → V → V
sep P x = ⋃ (image (pick P) x)

sep-in : ∀ {P z x} → z ∈ sep P x → z ∈ x × P z
sep-in {P} {z} p with ⋃-in p
... | ⟨ y , ⟨ y∈ , z∈y ⟩ ⟩ with image-in y∈
...   | ⟨ w , ⟨ w∈ , refl ⟩ ⟩ = go w w∈ z∈y
  where
  go : ∀ w → w ∈ _ → z ∈ pick P w → z ∈ _ × P z
  go w w∈ z∈ with em (P w)
  ... | inj₁ pw = let e = sng-in z∈ in ⟨ ∈-≡ (sym e) w∈ , subst P (sym e) pw ⟩
  ... | inj₂ _  = ⊥-elim (∉∅ z∈)

sep-intro : ∀ {P z x} → z ∈ x → P z → z ∈ sep P x
sep-intro {P} {z} {x} z∈ pz = ⋃-intro (image-intro z∈) (go (em (P z)))
  where
  go : (r : P z ⊎ ¬ P z) → z ∈ pick P z
  go _ with em (P z)
  ... | inj₁ _  = sng-intro
  ... | inj₂ ¬p = ⊥-elim (¬p pz)

-- Pairs ---------------------------------------------------------------------------------------

⟪_,_⟫ : V → V → V
⟪ a , b ⟫ = upair (sng a) (upair a b)

-- The members of the union of a pair.
⋃⟪⟫-in : ∀ {z a b} → z ∈ ⋃ ⟪ a , b ⟫ → z ≡ a ⊎ z ≡ b
⋃⟪⟫-in p with ⋃-in p
... | ⟨ y , ⟨ y∈ , z∈y ⟩ ⟩ with upair-in y∈
...   | inj₁ refl = inj₁ (sng-in z∈y)
...   | inj₂ refl = upair-in z∈y

⋃⟪⟫-l : ∀ {a b} → a ∈ ⋃ ⟪ a , b ⟫
⋃⟪⟫-l = ⋃-intro upair-l sng-intro

⋃⟪⟫-r : ∀ {a b} → b ∈ ⋃ ⟪ a , b ⟫
⋃⟪⟫-r = ⋃-intro upair-r upair-r

⋃⟪⟫ : ∀ a b → ⋃ ⟪ a , b ⟫ ≡ upair a b
⋃⟪⟫ a b = ext (λ z p → [ (λ e → ∈-≡ (sym e) upair-l) , (λ e → ∈-≡ (sym e) upair-r) ] (⋃⟪⟫-in p))
              (λ z p → [ (λ e → ∈-≡ (sym e) ⋃⟪⟫-l) , (λ e → ∈-≡ (sym e) ⋃⟪⟫-r) ] (upair-in p))
  where
  [_,_] : ∀ {A B C : Set} → (A → C) → (B → C) → A ⊎ B → C
  [ f , g ] (inj₁ x) = f x
  [ f , g ] (inj₂ y) = g y

-- The first component: the element of every member.
fstᶻ : V → V
fstᶻ p = ⋃ (sep (λ z → ∀ w → w ∈ p → z ∈ w) (⋃ p))

fst-pairᶻ : ∀ {a b} → fstᶻ ⟪ a , b ⟫ ≡ a
fst-pairᶻ {a} {b} = trans (cong ⋃ (ext to from)) (⋃-sng a)
  where
  to : ∀ z → z ∈ sep _ (⋃ ⟪ a , b ⟫) → z ∈ sng a
  to z p = proj₂ (sep-in p) (sng a) upair-l
  from : ∀ z → z ∈ sng a → z ∈ sep _ (⋃ ⟪ a , b ⟫)
  from z p with sng-in p
  ... | refl = sep-intro ⋃⟪⟫-l all
    where
    all : ∀ w → w ∈ ⟪ z , b ⟫ → z ∈ w
    all w w∈ with upair-in w∈
    ... | inj₁ refl = sng-intro
    ... | inj₂ refl = upair-l

-- The second component: the member of the union that differs from the
-- first, or the only one.
sndᶻ : V → V
sndᶻ p = ⋃ (sep (λ z → ¬ (z ≡ fstᶻ p) ⊎ ⋃ p ≡ sng z) (⋃ p))

snd-pairᶻ : ∀ {a b} → sndᶻ ⟪ a , b ⟫ ≡ b
snd-pairᶻ {a} {b} rewrite fst-pairᶻ {a} {b} = trans (cong ⋃ (ext to from)) (⋃-sng b)
  where
  to : ∀ z → z ∈ sep (λ z → ¬ (z ≡ a) ⊎ ⋃ ⟪ a , b ⟫ ≡ sng z) (⋃ ⟪ a , b ⟫) → z ∈ sng b
  to z p with sep-in p
  ... | ⟨ z∈ , q ⟩ with ⋃⟪⟫-in z∈
  ...   | inj₂ refl = sng-intro
  ...   | inj₁ refl with q
  ...     | inj₁ z≢a = ⊥-elim (z≢a refl)
  ...     | inj₂ eq  = ∈-≡ (sng-in (subst (b ∈_) eq ⋃⟪⟫-r)) sng-intro
  from : ∀ z → z ∈ sng b → z ∈ sep (λ z → ¬ (z ≡ a) ⊎ ⋃ ⟪ a , b ⟫ ≡ sng z) (⋃ ⟪ a , b ⟫)
  from z p with sng-in p
  ... | refl with em (z ≡ a)
  ...   | inj₂ z≢a = sep-intro ⋃⟪⟫-r (inj₁ z≢a)
  ...   | inj₁ refl = sep-intro ⋃⟪⟫-r (inj₂ (ext (λ w w∈ → ∈-≡ (sym (both w∈)) sng-intro)
                                                  (λ w w∈ → ∈-≡ (sym (sng-in w∈)) ⋃⟪⟫-l)))
    where
    both : ∀ {w} → w ∈ ⋃ ⟪ z , z ⟫ → w ≡ z
    both w∈ with ⋃⟪⟫-in w∈
    ... | inj₁ e = e
    ... | inj₂ e = e

pair-inj : ∀ {a b a' b'} → ⟪ a , b ⟫ ≡ ⟪ a' , b' ⟫ → a ≡ a' × b ≡ b'
pair-inj {a} {b} {a'} {b'} e =
  ⟨ trans (sym fst-pairᶻ) (trans (cong fstᶻ e) fst-pairᶻ)
  , trans (sym snd-pairᶻ) (trans (cong sndᶻ e) snd-pairᶻ) ⟩

-- Dependent pairs ------------------------------------------------------------------------------

Sigᶻ : V → (V → V) → V
Sigᶻ A F = ⋃ (image (λ a → image (λ b → ⟪ a , b ⟫) (F a)) A)

Sig-in : ∀ {A F p} → p ∈ Sigᶻ A F → Σ V λ a → Σ V λ b → a ∈ A × b ∈ F a × p ≡ ⟪ a , b ⟫
Sig-in p∈ with ⋃-in p∈
... | ⟨ y , ⟨ y∈ , p∈y ⟩ ⟩ with image-in y∈
...   | ⟨ a , ⟨ a∈ , refl ⟩ ⟩ with image-in p∈y
...     | ⟨ b , ⟨ b∈ , e ⟩ ⟩ = ⟨ a , ⟨ b , ⟨ a∈ , ⟨ b∈ , e ⟩ ⟩ ⟩ ⟩

Sig-intro : ∀ {A F a b} → a ∈ A → b ∈ F a → ⟪ a , b ⟫ ∈ Sigᶻ A F
Sig-intro {F = F} {a = a} a∈ b∈ =
  ⋃-intro (image-intro {f = λ a → image (λ b → ⟪ a , b ⟫) (F a)} a∈) (image-intro {f = λ b → ⟪ a , b ⟫} b∈)

-- A pair in a Σ-set has its components in the right sets.
Sig-pair : ∀ {A F a b} → ⟪ a , b ⟫ ∈ Sigᶻ A F → a ∈ A × b ∈ F a
Sig-pair {F = F} p∈ with Sig-in p∈
... | ⟨ a' , ⟨ b' , ⟨ a∈ , ⟨ b∈ , e ⟩ ⟩ ⟩ ⟩ with pair-inj e
...   | ⟨ refl , refl ⟩ = ⟨ a∈ , b∈ ⟩

-- Functions --------------------------------------------------------------------------------------

-- A graph over A: total and functional.
IsFun : V → V → Set
IsFun A g = (∀ a → a ∈ A → Σ V λ b → ⟪ a , b ⟫ ∈ g) × (∀ a b b' → ⟪ a , b ⟫ ∈ g → ⟪ a , b' ⟫ ∈ g → b ≡ b')

Piᶻ : V → (V → V) → V
Piᶻ A F = sep (IsFun A) (𝒫 (Sigᶻ A F))

Pi-in : ∀ {A F f} → f ∈ Piᶻ A F → (∀ w → w ∈ f → w ∈ Sigᶻ A F) × IsFun A f
Pi-in f∈ with sep-in f∈
... | ⟨ f∈𝒫 , isf ⟩ = ⟨ 𝒫-in f∈𝒫 , isf ⟩

lamᶻ : V → (V → V) → V
lamᶻ A g = image (λ a → ⟪ a , g a ⟫) A

lam-in : ∀ {A g p} → p ∈ lamᶻ A g → Σ V λ a → a ∈ A × p ≡ ⟪ a , g a ⟫
lam-in = image-in

lam-intro : ∀ {A g a} → a ∈ A → ⟪ a , g a ⟫ ∈ lamᶻ A g
lam-intro {g = g} = image-intro {f = λ a → ⟪ a , g a ⟫}

-- Components of pairs in a set of pairs lie in its double union.
⋃⋃-l : ∀ {f a b} → ⟪ a , b ⟫ ∈ f → a ∈ ⋃ (⋃ f)
⋃⋃-l p∈ = ⋃-intro (⋃-intro p∈ upair-r) upair-l

⋃⋃-r : ∀ {f a b} → ⟪ a , b ⟫ ∈ f → b ∈ ⋃ (⋃ f)
⋃⋃-r p∈ = ⋃-intro (⋃-intro p∈ upair-r) upair-r

-- Application: the unique y with ⟪ x , y ⟫ ∈ f.
appᶻ : V → V → V
appᶻ f x = ⋃ (sep (λ y → ⟪ x , y ⟫ ∈ f) (⋃ (⋃ f)))

app-unique : ∀ {f x y} → ⟪ x , y ⟫ ∈ f → (∀ y' → ⟪ x , y' ⟫ ∈ f → y' ≡ y) → appᶻ f x ≡ y
app-unique {f} {x} {y} p∈ uniq = trans (cong ⋃ (ext to from)) (⋃-sng y)
  where
  to : ∀ z → z ∈ sep (λ y → ⟪ x , y ⟫ ∈ f) (⋃ (⋃ f)) → z ∈ sng y
  to z z∈ = ∈-≡ (sym (uniq z (proj₂ (sep-in z∈)))) sng-intro
  from : ∀ z → z ∈ sng y → z ∈ sep (λ y → ⟪ x , y ⟫ ∈ f) (⋃ (⋃ f))
  from z z∈ with sng-in z∈
  ... | refl = sep-intro (⋃⋃-r p∈) p∈

-- The domain.
domᶻ : V → V
domᶻ f = sep (λ x → Σ V λ y → ⟪ x , y ⟫ ∈ f) (⋃ (⋃ f))

dom-lamᶻ : ∀ {A g} → domᶻ (lamᶻ A g) ≡ A
dom-lamᶻ {A} {g} = ext to from
  where
  to : ∀ x → x ∈ domᶻ (lamᶻ A g) → x ∈ A
  to x x∈ with proj₂ (sep-in x∈)
  ... | ⟨ y , p∈ ⟩ with lam-in p∈
  ...   | ⟨ a , ⟨ a∈ , e ⟩ ⟩ = ∈-≡ (sym (proj₁ (pair-inj e))) a∈
  from : ∀ x → x ∈ A → x ∈ domᶻ (lamᶻ A g)
  from x x∈ = sep-intro (⋃⋃-l (lam-intro {g = g} x∈)) ⟨ g x , lam-intro {g = g} x∈ ⟩

app-lamᶻ : ∀ {A g x} → x ∈ A → appᶻ (lamᶻ A g) x ≡ g x
app-lamᶻ {A} {g} {x} x∈ = app-unique (lam-intro {g = g} x∈) uniq
  where
  uniq : ∀ y' → ⟪ x , y' ⟫ ∈ lamᶻ A g → y' ≡ g x
  uniq y' p∈ with lam-in p∈
  ... | ⟨ a , ⟨ _ , e ⟩ ⟩ with pair-inj e
  ...   | ⟨ refl , e₂ ⟩ = e₂

lam-∈ᶻ : ∀ {A F g} → (∀ {x} → x ∈ A → g x ∈ F x) → lamᶻ A g ∈ Piᶻ A F
lam-∈ᶻ {A} {F} {g} h = sep-intro (𝒫-intro sub) ⟨ total , func ⟩
  where
  sub : ∀ w → w ∈ lamᶻ A g → w ∈ Sigᶻ A F
  sub w w∈ with lam-in w∈
  ... | ⟨ a , ⟨ a∈ , refl ⟩ ⟩ = Sig-intro a∈ (h a∈)
  total : ∀ a → a ∈ A → Σ V λ b → ⟪ a , b ⟫ ∈ lamᶻ A g
  total a a∈ = ⟨ g a , lam-intro {g = g} a∈ ⟩
  func : ∀ a b b' → ⟪ a , b ⟫ ∈ lamᶻ A g → ⟪ a , b' ⟫ ∈ lamᶻ A g → b ≡ b'
  func a b b' p q with lam-in p | lam-in q
  ... | ⟨ a₁ , ⟨ _ , e₁ ⟩ ⟩ | ⟨ a₂ , ⟨ _ , e₂ ⟩ ⟩ with pair-inj e₁ | pair-inj e₂
  ...   | ⟨ refl , refl ⟩ | ⟨ refl , refl ⟩ = refl

app-∈ᶻ : ∀ {A F f x} → f ∈ Piᶻ A F → x ∈ A → appᶻ f x ∈ F x
app-∈ᶻ {A} {F} {f} {x} f∈ x∈ with Pi-in f∈
... | ⟨ sub , ⟨ total , func ⟩ ⟩ with total x x∈
...   | ⟨ b , p∈ ⟩ =
  subst (_∈ F x) (sym (app-unique p∈ (λ y' q → func x y' b q p∈))) (proj₂ (Sig-pair (sub _ p∈)))

Pi-domᶻ : ∀ {A F f} → f ∈ Piᶻ A F → domᶻ f ≡ A
Pi-domᶻ {A} {F} {f} f∈ with Pi-in f∈
... | ⟨ sub , ⟨ total , func ⟩ ⟩ = ext to from
  where
  to : ∀ x → x ∈ domᶻ f → x ∈ A
  to x x∈ with proj₂ (sep-in x∈)
  ... | ⟨ y , p∈ ⟩ = proj₁ (Sig-pair (sub _ p∈))
  from : ∀ x → x ∈ A → x ∈ domᶻ f
  from x x∈ with total x x∈
  ... | ⟨ b , p∈ ⟩ = sep-intro (⋃⋃-l p∈) ⟨ b , p∈ ⟩

lam-extᶻ : ∀ {A g g'} → (∀ {x} → x ∈ A → g x ≡ g' x) → lamᶻ A g ≡ lamᶻ A g'
lam-extᶻ {A} {g} {g'} h = ext (move g g' h) (move g' g (λ x∈ → sym (h x∈)))
  where
  move : ∀ g g' → (∀ {x} → x ∈ A → g x ≡ g' x) → ∀ z → z ∈ lamᶻ A g → z ∈ lamᶻ A g'
  move g g' h z z∈ with lam-in z∈
  ... | ⟨ a , ⟨ a∈ , refl ⟩ ⟩ = subst (λ v → ⟪ a , v ⟫ ∈ lamᶻ A g') (sym (h a∈)) (lam-intro {g = g'} a∈)

Sig-extᶻ : ∀ {A F F'} → (∀ {x} → x ∈ A → F x ≡ F' x) → Sigᶻ A F ≡ Sigᶻ A F'
Sig-extᶻ {A} {F} {F'} h = ext (move F F' h) (move F' F (λ x∈ → sym (h x∈)))
  where
  move : ∀ F F' → (∀ {x} → x ∈ A → F x ≡ F' x) → ∀ z → z ∈ Sigᶻ A F → z ∈ Sigᶻ A F'
  move F F' h z z∈ with Sig-in z∈
  ... | ⟨ a , ⟨ b , ⟨ a∈ , ⟨ b∈ , refl ⟩ ⟩ ⟩ ⟩ = Sig-intro a∈ (subst (b ∈_) (h a∈) b∈)

Pi-extᶻ : ∀ {A F F'} → (∀ {x} → x ∈ A → F x ≡ F' x) → Piᶻ A F ≡ Piᶻ A F'
Pi-extᶻ {A} h = cong (λ S → sep (IsFun A) (𝒫 S)) (Sig-extᶻ h)

fst-∈ᶻ : ∀ {A F p} → p ∈ Sigᶻ A F → fstᶻ p ∈ A
fst-∈ᶻ p∈ with Sig-in p∈
... | ⟨ a , ⟨ b , ⟨ a∈ , ⟨ b∈ , refl ⟩ ⟩ ⟩ ⟩ = subst (_∈ _) (sym fst-pairᶻ) a∈

snd-∈ᶻ : ∀ {A F p} → p ∈ Sigᶻ A F → sndᶻ p ∈ F (fstᶻ p)
snd-∈ᶻ {F = F} p∈ with Sig-in p∈
... | ⟨ a , ⟨ b , ⟨ a∈ , ⟨ b∈ , refl ⟩ ⟩ ⟩ ⟩ = subst₂ (λ u v → u ∈ F v) (sym snd-pairᶻ) (sym fst-pairᶻ) b∈

-- Truth and equality -----------------------------------------------------------------------------

Idᶻ : V → V → V
Idᶻ a b = sep (λ _ → a ≡ b) (sng ∅)

-- Natural numbers ----------------------------------------------------------------------------------

succᶻ : V → V
succᶻ x = ⋃ (upair x (upair x x))

num : ℕ → V
num zero    = ∅
num (suc k) = succᶻ (num k)

num-∈ : ∀ {k} → num k ∈ ω
num-∈ {zero}  = ω-zero (λ z → ∉∅)
num-∈ {suc k} = ω-suc (num-∈ {k})

succ-self : ∀ {x} → x ∈ succᶻ x
succ-self = ⋃-intro upair-r sng-intro

succ-in : ∀ {z x} → z ∈ x → z ∈ succᶻ x
succ-in z∈ = ⋃-intro upair-l z∈

num-< : ∀ {j k} → j < k → num j ∈ num k
num-< {j} {suc k} (s≤s j≤k) with m≤n⇒m<n∨m≡n j≤k
... | inj₁ j<k  = succ-in (num-< j<k)
... | inj₂ refl = succ-self

-- No set is a member of itself (regularity on {x}).
∉self : ∀ {x} → x ∈ x → ⊥
∉self {x} x∈x with regularity (sng x) ⟨ x , sng-intro ⟩
... | ⟨ y , ⟨ y∈ , min ⟩ ⟩ with sng-in y∈
...   | refl = min y x∈x sng-intro

num-inj : ∀ {j k} → num j ≡ num k → j ≡ k
num-inj {j} {k} e with <-cmp j k
... | tri< j<k _ _ = ⊥-elim (∉self (subst (num j ∈_) (sym e) (num-< j<k)))
... | tri≈ _ j≡k _ = j≡k
... | tri> _ _ k<j = ⊥-elim (∉self (subst (num k ∈_) e (num-< k<j)))

toℕᶻ : V → ℕ
toℕᶻ x with em (Σ ℕ λ k → num k ≡ x)
... | inj₁ ⟨ k , _ ⟩ = k
... | inj₂ _         = 0

toℕ-numᶻ : ∀ k → toℕᶻ (num k) ≡ k
toℕ-numᶻ k with em (Σ ℕ λ j → num j ≡ num k)
... | inj₁ ⟨ j , e ⟩ = num-inj e
... | inj₂ ¬p        = ⊥-elim (¬p ⟨ k , refl ⟩)

ω-elimᶻ : ∀ {x} → x ∈ ω → num (toℕᶻ x) ≡ x
ω-elimᶻ {x} x∈ with em (Σ ℕ λ k → num k ≡ x)
... | inj₁ ⟨ k , e ⟩ = e
... | inj₂ ¬p        =
  ⊥-elim (¬p (ω-ind (λ x → Σ ℕ λ k → num k ≡ x) (λ e e∅ → ⟨ 0 , sym (empty-∅ e∅) ⟩) step x x∈))
  where
  step : ∀ x → x ∈ ω → Σ ℕ (λ k → num k ≡ x) → Σ ℕ λ k → num k ≡ succᶻ x
  step x _ ⟨ k , e ⟩ = ⟨ suc k , cong succᶻ e ⟩

-- Universes -----------------------------------------------------------------------------------------

sng-U : ∀ β {a} → a ∈ univ β → sng a ∈ univ β
sng-U β a∈ = univ-upair β a∈ a∈

pair-U : ∀ β {a b} → a ∈ univ β → b ∈ univ β → ⟪ a , b ⟫ ∈ univ β
pair-U β a∈ b∈ = univ-upair β (sng-U β a∈) (univ-upair β a∈ b∈)

-- Subsets of members are members.
sub-U : ∀ β {x y} → x ∈ univ β → (∀ w → w ∈ y → w ∈ x) → y ∈ univ β
sub-U β x∈ sub = univ-trans β (univ-𝒫 β x∈) (𝒫-intro sub)

Sig-Uᶻ : ∀ {β A F} → A ∈ univ β → (∀ {x} → x ∈ A → F x ∈ univ β) → Sigᶻ A F ∈ univ β
Sig-Uᶻ {β} {A} {F} A∈ F∈ =
  univ-⋃ β (univ-image β A∈ λ a a∈ →
    univ-image β (F∈ a∈) λ b b∈ → pair-U β (univ-trans β A∈ a∈) (univ-trans β (F∈ a∈) b∈))

Pi-Uᶻ : ∀ {β A F} → A ∈ univ β → (∀ {x} → x ∈ A → F x ∈ univ β) → Piᶻ A F ∈ univ β
Pi-Uᶻ {β} A∈ F∈ = sub-U β (univ-𝒫 β (Sig-Uᶻ A∈ F∈)) (λ w w∈ → proj₁ (sep-in w∈))

-- Each universe is a member of every later one: consecutive steps
-- (univ-fin-suc, univ-ω-suc), the limit step (univ-lim), and transitivity.
fin-up : ∀ j k → j < k → univ (fin j) ∈ univ (fin k)
fin-up j (suc k) (s≤s j≤k) with m≤n⇒m<n∨m≡n j≤k
... | inj₁ j<k  = univ-trans (fin (suc k)) (univ-fin-suc k) (fin-up j k j<k)
... | inj₂ refl = univ-fin-suc k

ω-up : ∀ m m' → m < m' → univ (ω+ m) ∈ univ (ω+ m')
ω-up m (suc m') (s≤s m≤m') with m≤n⇒m<n∨m≡n m≤m'
... | inj₁ m<m' = univ-trans (ω+ (suc m')) (univ-ω-suc m') (ω-up m m' m<m')
... | inj₂ refl = univ-ω-suc m'

lim-up : ∀ j m → univ (fin j) ∈ univ (ω+ m)
lim-up j zero    = univ-lim j
lim-up j (suc m) = univ-trans (ω+ (suc m)) (univ-ω-suc m) (lim-up j m)

univ-∈ᶻ : ∀ {β β'} → β <ˢ β' → univ β ∈ univ β'
univ-∈ᶻ (fin< {j} {k} j<k)  = fin-up j k j<k
univ-∈ᶻ (finω {j} {m})      = lim-up j m
univ-∈ᶻ (ω< {m} {m'} m<m')  = ω-up m m' m<m'

U-⊆ᶻ : ∀ {β β' x} → β ≤ˢ β' → x ∈ univ β → x ∈ univ β'
U-⊆ᶻ (fin≤ {k = k} j≤k) x∈ with m≤n⇒m<n∨m≡n j≤k
... | inj₁ j<k  = univ-trans (fin k) (univ-∈ᶻ (fin< j<k)) x∈
... | inj₂ refl = x∈
U-⊆ᶻ (finω {m = m}) x∈ = univ-trans (ω+ m) (univ-∈ᶻ finω) x∈
U-⊆ᶻ (ω≤ {m' = m'} m≤m') x∈ with m≤n⇒m<n∨m≡n m≤m'
... | inj₁ m<m' = univ-trans (ω+ m') (univ-∈ᶻ (ω< m<m')) x∈
... | inj₂ refl = x∈

-- ω, and hence ∅, are in every universe.
ω-Uᶻ : ∀ β → ω ∈ univ β
ω-Uᶻ (fin k) = U-⊆ᶻ (fin≤ z≤n) univ-ω
ω-Uᶻ (ω+ m)  = U-⊆ᶻ finω univ-ω

∅-Uᶻ : ∀ β → ∅ ∈ univ β
∅-Uᶻ β = univ-trans β (ω-Uᶻ β) (ω-zero (λ z → ∉∅))

-- The instance ----------------------------------------------------------------------------------------

fromZF : SetTheory
fromZF = record
  { V = V ; _∈_ = _∈_
  ; ⋆ = ∅ ; ⊤ˢ = sng ∅ ; ⋆∈⊤ = sng-intro
  ; Id = Idᶻ ; Id-intro = sep-intro sng-intro refl ; Id-elim = λ p → proj₂ (sep-in p)
  ; ∅ˢ = ∅ ; ∅-empty = ∉∅
  ; Pi = Piᶻ ; lam = lamᶻ ; app = appᶻ ; dom = domᶻ
  ; dom-lam = dom-lamᶻ ; app-lam = app-lamᶻ ; lam-∈ = lam-∈ᶻ ; app-∈ = app-∈ᶻ
  ; Pi-dom = Pi-domᶻ ; lam-ext = lam-extᶻ ; Pi-ext = Pi-extᶻ
  ; Sig = Sigᶻ ; pair = ⟪_,_⟫ ; fst = fstᶻ ; snd = sndᶻ
  ; fst-pair = fst-pairᶻ ; snd-pair = snd-pairᶻ ; pair-∈ = Sig-intro
  ; fst-∈ = fst-∈ᶻ ; snd-∈ = snd-∈ᶻ ; Sig-ext = Sig-extᶻ
  ; ω = ω ; fromℕ = num ; toℕ = toℕᶻ ; fromℕ-∈ = λ {k} → num-∈ {k} ; toℕ-fromℕ = toℕ-numᶻ ; ω-elim = ω-elimᶻ
  ; U = univ ; U-∈ = univ-∈ᶻ ; U-⊆ = U-⊆ᶻ
  ; ⊤-U = sng-U (fin 0) (∅-Uᶻ (fin 0)) ; ∅-U = ∅-Uᶻ (fin 0) ; ω-U = univ-ω
  ; Id-U = sub-U (fin 0) (sng-U (fin 0) (∅-Uᶻ (fin 0))) (λ w w∈ → proj₁ (sep-in w∈))
  ; Pi-U = Pi-Uᶻ ; Sig-U = Sig-Uᶻ
  }
