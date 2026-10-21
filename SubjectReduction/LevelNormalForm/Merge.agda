module univTypes.SubjectReduction.LevelNormalForm.Merge where

open import Data.List using (List; []; _∷_; map)
open import Data.List.Relation.Unary.All using (All; []; _∷_) renaming (map to mapᴬ)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Maybe.Properties using (just-injective)
open import Data.Nat using (ℕ; zero; suc; _⊔_; _≤_)
open import Data.Nat.Properties using (⊔-comm; ⊔-assoc; ⊔-idem; ⊔-identityʳ; m≤n⇒m⊔n≡n; n≤1+n)
open import Data.Product using (_×_; _,_; proj₁; proj₂; map₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; module ≡-Reasoning)

open import univTypes.SubjectReduction.Specification using (Term)
open import univTypes.SubjectReduction.LevelNormalForm
open import univTypes.SubjectReduction.LevelNormalForm.Order

-- Laws of `merge`, `join` and `shift`. Commutativity, idempotence and the
-- interaction with `shift` hold for all lists; associativity needs sorted
-- lists and is proven via lookup (two sorted lists with the same lookup
-- function are equal).

Entries : ℕ → Set
Entries n = List (Term n × ℕ)

-- Sortedness ------------------------------------------------------------------

-- a is below every atom in xs.
Above : ∀ {n} → Term n → Entries n → Set
Above a xs = All (λ y → a ≺ proj₁ y) xs

data Sorted {n} : Entries n → Set where
  []  : Sorted []
  _∷_ : ∀ {a k xs} → Above a xs → Sorted xs → Sorted ((a , k) ∷ xs)

above-trans : ∀ {n} {a b : Term n} {xs} → a ≺ b → Above b xs → Above a xs
above-trans a<b = mapᴬ (≺-trans a<b)

-- `merge` keeps every property of entries that only looks at the atom, or
-- that is closed under taking the larger offset.
mutual
  merge-All : ∀ {n} {P : Term n × ℕ → Set}
    → (∀ {a k j} → P (a , k) → P (a , j) → P (a , k ⊔ j))
    → ∀ {xs ys} → All P xs → All P ys → All P (merge xs ys)
  merge-All comb []         pys = pys
  merge-All comb (pa ∷ pxs) pys = merge-All-∷ comb pa pxs pys

  merge-All-∷ : ∀ {n} {P : Term n × ℕ → Set}
    → (∀ {a k j} → P (a , k) → P (a , j) → P (a , k ⊔ j))
    → ∀ {a k xs ys} → P (a , k) → All P xs → All P ys → All P (merge ((a , k) ∷ xs) ys)
  merge-All-∷ comb pa pxs [] = pa ∷ pxs
  merge-All-∷ comb {a = a} {ys = (b , j) ∷ ys} pa pxs (pb ∷ pys) with compare a b in eq
  ... | less    = pa ∷ merge-All comb pxs (pb ∷ pys)
  ... | equal   with refl ← compare-equal a b eq = comb pa pb ∷ merge-All comb pxs pys
  ... | greater = pb ∷ merge-All-∷ comb pa pxs pys

mutual
  merge-sorted : ∀ {n} {xs ys : Entries n} → Sorted xs → Sorted ys → Sorted (merge xs ys)
  merge-sorted []         sys = sys
  merge-sorted (ax ∷ sxs) sys = merge-sorted-∷ ax sxs sys

  merge-sorted-∷ : ∀ {n} {a : Term n} {k xs ys} → Above a xs → Sorted xs → Sorted ys
    → Sorted (merge ((a , k) ∷ xs) ys)
  merge-sorted-∷ ax sxs [] = ax ∷ sxs
  merge-sorted-∷ {a = a} {ys = (b , j) ∷ ys} ax sxs (by ∷ sys) with compare a b in eq
  ... | less    = merge-All (λ p _ → p) ax (lt eq ∷ above-trans (lt eq) by) ∷ merge-sorted sxs (by ∷ sys)
  ... | equal   with refl ← compare-equal a b eq = merge-All (λ p _ → p) ax by ∷ merge-sorted sxs sys
  ... | greater = merge-All (λ p _ → p) (b<a ∷ above-trans b<a ax) by ∷ merge-sorted-∷ ax sxs sys
    where b<a = lt (compare-swap a b eq)

-- Laws for all lists ------------------------------------------------------------

merge-[]ʳ : ∀ {n} (xs : Entries n) → merge xs [] ≡ xs
merge-[]ʳ []      = refl
merge-[]ʳ (_ ∷ _) = refl

mutual
  merge-comm : ∀ {n} (xs ys : Entries n) → merge xs ys ≡ merge ys xs
  merge-comm []            []      = refl
  merge-comm []            (_ ∷ _) = refl
  merge-comm ((a , k) ∷ xs) ys     = merge-comm-∷ a k xs ys

  merge-comm-∷ : ∀ {n} (a : Term n) k xs ys → merge ((a , k) ∷ xs) ys ≡ merge ys ((a , k) ∷ xs)
  merge-comm-∷ a k xs []            = refl
  merge-comm-∷ a k xs ((b , j) ∷ ys) rewrite compare-flip a b with compare a b in ab
  ... | less    = cong ((a , k) ∷_) (merge-comm xs ((b , j) ∷ ys))
  ... | greater = cong ((b , j) ∷_) (merge-comm-∷ a k xs ys)
  ... | equal   with refl ← compare-equal a b ab =
    cong₂ _∷_ (cong (a ,_) (⊔-comm k j)) (merge-comm xs ys)

merge-idem : ∀ {n} (xs : Entries n) → merge xs xs ≡ xs
merge-idem []            = refl
merge-idem ((a , k) ∷ xs) rewrite compare-refl a | ⊔-idem k | merge-idem xs = refl

shiftₑ : ∀ {n} → Entries n → Entries n
shiftₑ = map (map₂ suc)

mutual
  merge-shift : ∀ {n} (xs ys : Entries n) → merge (shiftₑ xs) (shiftₑ ys) ≡ shiftₑ (merge xs ys)
  merge-shift []            ys = refl
  merge-shift ((a , k) ∷ xs) ys = merge-shift-∷ a k xs ys

  merge-shift-∷ : ∀ {n} (a : Term n) k xs ys
    → merge (shiftₑ ((a , k) ∷ xs)) (shiftₑ ys) ≡ shiftₑ (merge ((a , k) ∷ xs) ys)
  merge-shift-∷ a k xs []            = refl
  merge-shift-∷ a k xs ((b , j) ∷ ys) with compare a b
  ... | less    = cong ((a , suc k) ∷_) (merge-shift xs ((b , j) ∷ ys))
  ... | equal   = cong ((a , suc (k ⊔ j)) ∷_) (merge-shift xs ys)
  ... | greater = cong ((b , suc j) ∷_) (merge-shift-∷ a k xs ys)

-- l ⊔ lsuc l = lsuc l, entrywise.
merge-shiftₑ : ∀ {n} (xs : Entries n) → merge xs (shiftₑ xs) ≡ shiftₑ xs
merge-shiftₑ []            = refl
merge-shiftₑ ((a , k) ∷ xs)
  rewrite compare-refl a | m≤n⇒m⊔n≡n (n≤1+n k) | merge-shiftₑ xs = refl

-- Lookup ------------------------------------------------------------------------

lookup : ∀ {n} → Term n → Entries n → Maybe ℕ
lookup a []            = nothing
lookup a ((b , j) ∷ xs) =
  case compare a b
    less↦    lookup a xs
    equal↦   just j
    greater↦ lookup a xs

-- Combination of lookups in a merge.
_∨_ : Maybe ℕ → Maybe ℕ → Maybe ℕ
nothing ∨ m       = m
just k  ∨ nothing = just k
just k  ∨ just j  = just (k ⊔ j)

∨-identityʳ : ∀ m → m ∨ nothing ≡ m
∨-identityʳ nothing  = refl
∨-identityʳ (just k) = refl

∨-assoc : ∀ m₁ m₂ m₃ → (m₁ ∨ m₂) ∨ m₃ ≡ m₁ ∨ (m₂ ∨ m₃)
∨-assoc nothing   m₂        m₃        = refl
∨-assoc (just k)  nothing   m₃        = refl
∨-assoc (just k)  (just j)  nothing   = refl
∨-assoc (just k)  (just j)  (just i)  = cong just (⊔-assoc k j i)

lookup-head : ∀ {n} (a : Term n) k xs → lookup a ((a , k) ∷ xs) ≡ just k
lookup-head a k xs rewrite compare-refl a = refl

lookup-above : ∀ {n} {a : Term n} {xs} → Above a xs → lookup a xs ≡ nothing
lookup-above {xs = []}           []       = refl
lookup-above {xs = (b , j) ∷ xs} (p ∷ ps) rewrite lt-proof p = lookup-above ps

lookup-skip< : ∀ {n} {c a : Term n} k xs → compare c a ≡ less → lookup c ((a , k) ∷ xs) ≡ lookup c xs
lookup-skip< k xs p rewrite p = refl

lookup-skip> : ∀ {n} {c a : Term n} k xs → compare c a ≡ greater → lookup c ((a , k) ∷ xs) ≡ lookup c xs
lookup-skip> k xs p rewrite p = refl

mutual
  merge-lookup : ∀ {n} {xs ys : Entries n} → Sorted xs → Sorted ys
    → ∀ c → lookup c (merge xs ys) ≡ lookup c xs ∨ lookup c ys
  merge-lookup []        _  c = refl
  merge-lookup (ax ∷ sx) sy c = merge-lookup-∷ ax sx sy c

  merge-lookup-∷ : ∀ {n} {a : Term n} {k xs ys} → Above a xs → Sorted xs → Sorted ys
    → ∀ c → lookup c (merge ((a , k) ∷ xs) ys) ≡ lookup c ((a , k) ∷ xs) ∨ lookup c ys
  merge-lookup-∷ ax sx [] c = sym (∨-identityʳ _)
  merge-lookup-∷ {a = a} {k} {xs} {(b , j) ∷ ys} ax sx (by ∷ sy) c with compare a b in ab
  ... | less with compare c a in ca
  ...   | less    = merge-lookup sx (by ∷ sy) c
  ...   | greater = merge-lookup sx (by ∷ sy) c
  ...   | equal   with refl ← compare-equal c a ca
                  rewrite lookup-above {a = c} {(b , j) ∷ ys} (lt ab ∷ above-trans (lt ab) by) = refl
  merge-lookup-∷ {a = a} {k} {xs} {(b , j) ∷ ys} ax sx (by ∷ sy) c | equal
    with refl ← compare-equal a b ab with compare c a
  ... | less    = merge-lookup sx sy c
  ... | equal   = refl
  ... | greater = merge-lookup sx sy c
  merge-lookup-∷ {a = a} {k} {xs} {(b , j) ∷ ys} ax sx (by ∷ sy) c | greater with compare c b in cb
  ... | less    = merge-lookup-∷ ax sx sy c
  ... | greater = merge-lookup-∷ ax sx sy c
  ... | equal   with refl ← compare-equal c b cb
    rewrite lookup-above {a = c} {(a , k) ∷ xs} (lt (compare-swap a b ab) ∷ above-trans (lt (compare-swap a b ab)) ax) = refl

-- Two sorted lists with the same lookups agree on their tails after equal heads.
lookup-tail : ∀ {n} {a : Term n} {k j xs ys} → Above a xs → Above a ys
  → (∀ c → lookup c ((a , k) ∷ xs) ≡ lookup c ((a , j) ∷ ys))
  → ∀ c → lookup c xs ≡ lookup c ys
lookup-tail {a = a} {k} {j} {xs} {ys} ax ay f c with compare c a in ca
... | less    = trans (sym (lookup-skip< k xs ca)) (trans (f c) (lookup-skip< j ys ca))
... | greater = trans (sym (lookup-skip> k xs ca)) (trans (f c) (lookup-skip> j ys ca))
... | equal   with refl ← compare-equal c a ca = trans (lookup-above ax) (sym (lookup-above ay))

sorted-ext : ∀ {n} {xs ys : Entries n} → Sorted xs → Sorted ys
  → (∀ c → lookup c xs ≡ lookup c ys) → xs ≡ ys
sorted-ext {xs = []} {[]} _ _ f = refl
sorted-ext {xs = []} {(b , j) ∷ ys} _ _ f with trans (f b) (lookup-head b j ys)
... | ()
sorted-ext {xs = (a , k) ∷ xs} {[]} _ _ f with trans (sym (f a)) (lookup-head a k xs)
... | ()
sorted-ext {xs = (a , k) ∷ xs} {(b , j) ∷ ys} (ax ∷ sx) (by ∷ sy) f with compare a b in ab
... | less
  with trans (sym (lookup-head a k xs)) (trans (f a) (lookup-above {xs = (b , j) ∷ ys} (lt ab ∷ above-trans (lt ab) by)))
...   | ()
sorted-ext {xs = (a , k) ∷ xs} {(b , j) ∷ ys} (ax ∷ sx) (by ∷ sy) f | greater
  with trans (sym (lookup-above {xs = (a , k) ∷ xs} (lt (compare-swap a b ab) ∷ above-trans (lt (compare-swap a b ab)) ax)))
             (trans (f b) (lookup-head b j ys))
...   | ()
sorted-ext {xs = (a , k) ∷ xs} {(b , j) ∷ ys} (ax ∷ sx) (by ∷ sy) f | equal
  with refl ← compare-equal a b ab =
  cong₂ _∷_ (cong (a ,_) (just-injective (trans (sym (lookup-head a k xs)) (trans (f a) (lookup-head a j ys)))))
            (sorted-ext sx sy (lookup-tail ax by f))

merge-assoc : ∀ {n} {xs ys zs : Entries n} → Sorted xs → Sorted ys → Sorted zs
  → merge (merge xs ys) zs ≡ merge xs (merge ys zs)
merge-assoc {xs = xs} {ys} {zs} sx sy sz =
  sorted-ext (merge-sorted (merge-sorted sx sy) sz) (merge-sorted sx (merge-sorted sy sz)) λ c →
    begin
      lookup c (merge (merge xs ys) zs)          ≡⟨ merge-lookup (merge-sorted sx sy) sz c ⟩
      lookup c (merge xs ys) ∨ lookup c zs       ≡⟨ cong (_∨ lookup c zs) (merge-lookup sx sy c) ⟩
      (lookup c xs ∨ lookup c ys) ∨ lookup c zs  ≡⟨ ∨-assoc (lookup c xs) _ _ ⟩
      lookup c xs ∨ (lookup c ys ∨ lookup c zs)  ≡⟨ cong (lookup c xs ∨_) (sym (merge-lookup sy sz c)) ⟩
      lookup c xs ∨ lookup c (merge ys zs)       ≡⟨ sym (merge-lookup sx (merge-sorted sy sz) c) ⟩
      lookup c (merge xs (merge ys zs))          ∎
  where open ≡-Reasoning

above-shift : ∀ {n} {a : Term n} {xs} → Above a xs → Above a (shiftₑ xs)
above-shift []       = []
above-shift (p ∷ ps) = p ∷ above-shift ps

sorted-shift : ∀ {n} {xs : Entries n} → Sorted xs → Sorted (shiftₑ xs)
sorted-shift []       = []
sorted-shift (a ∷ sx) = above-shift a ∷ sorted-shift sx

-- Laws of join and shift ------------------------------------------------------------

join-comm : ∀ {n} (L M : LNF n) → join L M ≡ join M L
join-comm (c , as) (d , bs) = cong₂ _,_ (⊔-comm c d) (merge-comm as bs)

join-assoc : ∀ {n} (L M N : LNF n) → Sorted (proj₂ L) → Sorted (proj₂ M) → Sorted (proj₂ N)
  → join (join L M) N ≡ join L (join M N)
join-assoc (c , _) (d , _) (e , _) sa sb sc = cong₂ _,_ (⊔-assoc c d e) (merge-assoc sa sb sc)

join-idem : ∀ {n} (L : LNF n) → join L L ≡ L
join-idem (c , as) = cong₂ _,_ (⊔-idem c) (merge-idem as)

join-lzero : ∀ {n} (L : LNF n) → join L (0 , []) ≡ L
join-lzero (c , as) = cong₂ _,_ (⊔-identityʳ c) (merge-[]ʳ as)

shift-join : ∀ {n} (L M : LNF n) → shift (join L M) ≡ join (shift L) (shift M)
shift-join (c , as) (d , bs) = cong (suc (c ⊔ d) ,_) (sym (merge-shift as bs))

join-shift : ∀ {n} (L : LNF n) → join L (shift L) ≡ shift L
join-shift (c , as) = cong₂ _,_ (m≤n⇒m⊔n≡n (n≤1+n c)) (merge-shiftₑ as)
