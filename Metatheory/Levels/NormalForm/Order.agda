module univTypes.Metatheory.Levels.NormalForm.Order where

open import Data.List using (List; []; _∷_)
open import Data.Maybe using (Maybe; just; nothing; zipWith; ap) renaming (map to mapᴹ)
open import Data.Maybe.Properties using (just-injective)
open import Data.Nat using (ℕ; zero; suc)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂)
open import Relation.Nullary using (Dec; yes; no)

open import Data.Fin using (Fin; zero; suc)
open import univTypes.Specification hiding (_,_)
open import univTypes.Metatheory.Levels.NormalForm

-- `compare` is a strict total order on terms (of either sort): it returns `equal` exactly on
-- equal terms, swapping the arguments flips the result, and `less` is
-- transitive.

flip : Ordering → Ordering
flip less    = greater
flip equal   = equal
flip greater = less

then-flip : ∀ o p → (flip o then flip p) ≡ flip (o then p)
then-flip less    p = refl
then-flip equal   p = refl
then-flip greater p = refl

-- Natural numbers ------------------------------------------------------------

compareℕ-refl : ∀ n → compareℕ n n ≡ equal
compareℕ-refl zero    = refl
compareℕ-refl (suc n) = compareℕ-refl n

compareℕ-equal : ∀ m n → compareℕ m n ≡ equal → m ≡ n
compareℕ-equal zero    zero    _ = refl
compareℕ-equal (suc m) (suc n) p = cong suc (compareℕ-equal m n p)
compareℕ-equal zero    (suc n) ()
compareℕ-equal (suc m) zero    ()

compareℕ-flip : ∀ m n → compareℕ n m ≡ flip (compareℕ m n)
compareℕ-flip zero    zero    = refl
compareℕ-flip zero    (suc n) = refl
compareℕ-flip (suc m) zero    = refl
compareℕ-flip (suc m) (suc n) = compareℕ-flip m n

compareℕ-trans : ∀ m n o → compareℕ m n ≡ less → compareℕ n o ≡ less → compareℕ m o ≡ less
compareℕ-trans zero    (suc n) (suc o) _  _  = refl
compareℕ-trans (suc m) (suc n) (suc o) p  q  = compareℕ-trans m n o p q
compareℕ-trans zero    zero    _       () _
compareℕ-trans zero    (suc n) zero    _  ()
compareℕ-trans (suc m) zero    _       () _
compareℕ-trans (suc m) (suc n) zero    _  ()

-- Trees ----------------------------------------------------------------------

mutual
  compareT-refl : ∀ t → compareT t t ≡ equal
  compareT-refl (leaf i)  = compareℕ-refl i
  compareT-refl (node ts) = compareTs-refl ts

  compareTs-refl : ∀ ts → compareTs ts ts ≡ equal
  compareTs-refl []       = refl
  compareTs-refl (t ∷ ts) rewrite compareT-refl t = compareTs-refl ts

mutual
  compareT-equal : ∀ t u → compareT t u ≡ equal → t ≡ u
  compareT-equal (leaf i)  (leaf j)  p = cong leaf (compareℕ-equal i j p)
  compareT-equal (node ts) (node us) p = cong node (compareTs-equal ts us p)
  compareT-equal (leaf _)  (node _)  ()
  compareT-equal (node _)  (leaf _)  ()

  compareTs-equal : ∀ ts us → compareTs ts us ≡ equal → ts ≡ us
  compareTs-equal []       []       _ = refl
  compareTs-equal (t ∷ ts) (u ∷ us) p with compareT t u in eq
  ... | equal = cong₂ _∷_ (compareT-equal t u eq) (compareTs-equal ts us p)
  compareTs-equal []       (_ ∷ _)  ()
  compareTs-equal (_ ∷ _)  []       ()

mutual
  compareT-flip : ∀ t u → compareT u t ≡ flip (compareT t u)
  compareT-flip (leaf i)  (leaf j)  = compareℕ-flip i j
  compareT-flip (leaf _)  (node _)  = refl
  compareT-flip (node _)  (leaf _)  = refl
  compareT-flip (node ts) (node us) = compareTs-flip ts us

  compareTs-flip : ∀ ts us → compareTs us ts ≡ flip (compareTs ts us)
  compareTs-flip []       []       = refl
  compareTs-flip []       (_ ∷ _)  = refl
  compareTs-flip (_ ∷ _)  []       = refl
  compareTs-flip (t ∷ ts) (u ∷ us)
    rewrite compareT-flip t u | compareTs-flip ts us = then-flip (compareT t u) (compareTs ts us)

mutual
  compareT-trans : ∀ t u v → compareT t u ≡ less → compareT u v ≡ less → compareT t v ≡ less
  compareT-trans (leaf i)  (leaf j)  (leaf k)  p q = compareℕ-trans i j k p q
  compareT-trans (leaf _)  (leaf _)  (node _)  _ _ = refl
  compareT-trans (leaf _)  (node _)  (node _)  _ _ = refl
  compareT-trans (node ts) (node us) (node vs) p q = compareTs-trans ts us vs p q
  compareT-trans (leaf _)  (node _)  (leaf _)  _ ()
  compareT-trans (node _)  (leaf _)  _         () _
  compareT-trans (node _)  (node _)  (leaf _)  _ ()

  compareTs-trans : ∀ ts us vs → compareTs ts us ≡ less → compareTs us vs ≡ less → compareTs ts vs ≡ less
  compareTs-trans []       (_ ∷ _)  (_ ∷ _)  _ _ = refl
  compareTs-trans (t ∷ ts) (u ∷ us) (v ∷ vs) p q with compareT t u in tu | compareT u v in uv
  ... | less  | less  rewrite compareT-trans t u v tu uv = refl
  ... | less  | equal rewrite sym (compareT-equal u v uv) | tu = refl
  ... | equal | less  rewrite compareT-equal t u tu | uv = refl
  ... | equal | equal rewrite compareT-equal t u tu | compareT-equal u v uv | compareT-refl v =
    compareTs-trans ts us vs p q
  compareTs-trans []       []       _        () _
  compareTs-trans []       (_ ∷ _)  []       _  ()
  compareTs-trans (_ ∷ _)  []       _        () _
  compareTs-trans (_ ∷ _)  (_ ∷ _)  []       _  ()

-- Encoding -------------------------------------------------------------------

-- `encode` is injective: it has a left inverse.

fin? : ∀ n → ℕ → Maybe (Fin n)
fin? zero    _       = nothing
fin? (suc n) zero    = just zero
fin? (suc n) (suc i) = mapᴹ suc (fin? n i)

fin?-toℕ : ∀ {n} (x : Fin n) → fin? n (toℕ x) ≡ just x
fin?-toℕ zero = refl
fin?-toℕ (suc x) rewrite fin?-toℕ x = refl

decode : ∀ s n → Tree → Maybe (Tm s n)
decode tm n (leaf i)                                  = mapᴹ `_ (fin? n i)
decode tm n (node (leaf 1 ∷ t ∷ u ∷ []))              = zipWith `λ[x⦂_]_ (decode tm n t) (decode tm (suc n) u)
decode tm n (node (leaf 2 ∷ t ∷ u ∷ []))              = zipWith _·_ (decode tm n t) (decode tm n u)
decode tm n (node (leaf 3 ∷ t ∷ u ∷ []))              = zipWith ∀[x⦂_]_ (decode tm n t) (decode tm (suc n) u)
decode tm n (node (leaf 4 ∷ leaf l ∷ []))             = just (`Setω l)
decode tm n (node (leaf 5 ∷ t ∷ []))                  = mapᴹ `Setn_ (decode lv n t)
decode tm n (node (leaf 6 ∷ []))                      = just `Level
decode lv n (node (leaf 7 ∷ []))                      = just `lzero
decode lv n (node (leaf 8 ∷ t ∷ []))                  = mapᴹ `lsuc (decode lv n t)
decode lv n (node (leaf 9 ∷ t ∷ u ∷ []))              = zipWith _`⊔_ (decode lv n t) (decode lv n u)
decode tm n (node (leaf 10 ∷ t ∷ u ∷ []))             = zipWith ∃[x⦂_]_ (decode tm n t) (decode tm (suc n) u)
decode tm n (node (leaf 11 ∷ t ∷ u ∷ []))             = zipWith _`,_ (decode tm n t) (decode tm n u)
decode tm n (node (leaf 12 ∷ t ∷ []))                 = mapᴹ `proj₁ (decode tm n t)
decode tm n (node (leaf 13 ∷ t ∷ []))                 = mapᴹ `proj₂ (decode tm n t)
decode tm n (node (leaf 14 ∷ t ∷ u ∷ []))             = zipWith _`≡_ (decode tm n t) (decode tm n u)
decode tm n (node (leaf 15 ∷ []))                     = just `refl
decode tm n (node (leaf 16 ∷ t ∷ u ∷ v ∷ []))         =
  ap (zipWith `subst (decode tm (suc n) t) (decode tm n u)) (decode tm n v)
decode tm n (node (leaf 17 ∷ t ∷ []))                 = mapᴹ `lvl (decode lv n t)
decode lv n (node (leaf 18 ∷ t ∷ []))                 = mapᴹ `latom (decode tm n t)
decode tm n (node (leaf 19 ∷ []))                     = just `Unit
decode tm n (node (leaf 20 ∷ []))                     = just `tt
decode tm n (node (leaf 0 ∷ leaf 4 ∷ []))             = just `False
decode tm n (node (leaf 0 ∷ leaf 5 ∷ t ∷ u ∷ []))     = zipWith `absurd (decode tm n t) (decode tm n u)
decode tm n (node (leaf 0 ∷ leaf 0 ∷ []))                     = just `ℕ
decode tm n (node (leaf 0 ∷ leaf 1 ∷ []))                     = just `zero
decode tm n (node (leaf 0 ∷ leaf 2 ∷ t ∷ []))                 = mapᴹ `suc_ (decode tm n t)
decode tm n (node (leaf 0 ∷ leaf 3 ∷ t ∷ u ∷ v ∷ w ∷ []))     =
  ap (ap (zipWith `natrec (decode tm n t) (decode tm n u)) (decode tm n v)) (decode tm n w)
decode _ _ _                                          = nothing

decode-encode : ∀ {s n} (e : Tm s n) → decode s n (encode e) ≡ just e
decode-encode (` x) rewrite fin?-toℕ x = refl
decode-encode (`λ[x⦂ A ] e) rewrite decode-encode A | decode-encode e = refl
decode-encode (e₁ · e₂) rewrite decode-encode e₁ | decode-encode e₂ = refl
decode-encode (∀[x⦂ t₁ ] t₂) rewrite decode-encode t₁ | decode-encode t₂ = refl
decode-encode (`Setω l) = refl
decode-encode (`Setn l) rewrite decode-encode l = refl
decode-encode `Level = refl
decode-encode `lzero = refl
decode-encode (`lsuc l) rewrite decode-encode l = refl
decode-encode (l₁ `⊔ l₂) rewrite decode-encode l₁ | decode-encode l₂ = refl
decode-encode (∃[x⦂ t₁ ] t₂) rewrite decode-encode t₁ | decode-encode t₂ = refl
decode-encode (e₁ `, e₂) rewrite decode-encode e₁ | decode-encode e₂ = refl
decode-encode (`proj₁ e) rewrite decode-encode e = refl
decode-encode (`proj₂ e) rewrite decode-encode e = refl
decode-encode (e₁ `≡ e₂) rewrite decode-encode e₁ | decode-encode e₂ = refl
decode-encode `refl = refl
decode-encode (`subst t e₁ e₂) rewrite decode-encode t | decode-encode e₁ | decode-encode e₂ = refl
decode-encode (`lvl l) rewrite decode-encode l = refl
decode-encode (`latom e) rewrite decode-encode e = refl
decode-encode `Unit = refl
decode-encode `tt = refl
decode-encode `False = refl
decode-encode (`absurd P e) rewrite decode-encode P | decode-encode e = refl
decode-encode `ℕ = refl
decode-encode `zero = refl
decode-encode (`suc k) rewrite decode-encode k = refl
decode-encode (`natrec P z s t)
  rewrite decode-encode P | decode-encode z | decode-encode s | decode-encode t = refl

encode-injective : ∀ {s n} {e e' : Tm s n} → encode e ≡ encode e' → e ≡ e'
encode-injective {s} {n} {e} {e'} p =
  just-injective (trans (sym (decode-encode e)) (trans (cong (decode s n) p) (decode-encode e')))

-- Terms ----------------------------------------------------------------------

compare-refl : ∀ {s n} (e : Tm s n) → compare e e ≡ equal
compare-refl e = compareT-refl (encode e)

compare-equal : ∀ {s n} (e e' : Tm s n) → compare e e' ≡ equal → e ≡ e'
compare-equal e e' p = encode-injective (compareT-equal (encode e) (encode e') p)

compare-flip : ∀ {s n} (e e' : Tm s n) → compare e' e ≡ flip (compare e e')
compare-flip e e' = compareT-flip (encode e) (encode e')

compare-trans : ∀ {s n} (e₁ e₂ e₃ : Tm s n) → compare e₁ e₂ ≡ less → compare e₂ e₃ ≡ less → compare e₁ e₃ ≡ less
compare-trans e₁ e₂ e₃ = compareT-trans (encode e₁) (encode e₂) (encode e₃)

-- The result for swapped arguments, from the result for the original ones.
compare-swap : ∀ {s n} (e e' : Tm s n) {o} → compare e e' ≡ o → compare e' e ≡ flip o
compare-swap e e' refl = compare-flip e e'

-- `less` as a relation. A record, so that Agda can infer the two terms from
-- its type (it cannot from `compare e e' ≡ less`, as `compare` computes).
record _≺_ {n} (e e' : Term n) : Set where
  constructor lt
  field lt-proof : compare e e' ≡ less

open _≺_ public

≺-trans : ∀ {n} {e₁ e₂ e₃ : Term n} → e₁ ≺ e₂ → e₂ ≺ e₃ → e₁ ≺ e₃
≺-trans {e₁ = e₁} {e₂} {e₃} (lt p) (lt q) = lt (compare-trans e₁ e₂ e₃ p q)

-- Decidable equality of terms, read off `compare`.
_≟_ : ∀ {s n} (e e' : Tm s n) → Dec (e ≡ e')
e ≟ e' with compare e e' in eq
... | less    = no λ { refl → less≢equal (trans (sym eq) (compare-refl e)) }
  where less≢equal : less ≢ equal
        less≢equal ()
... | equal   = yes (compare-equal e e' eq)
... | greater = no λ { refl → greater≢equal (trans (sym eq) (compare-refl e)) }
  where greater≢equal : greater ≢ equal
        greater≢equal ()
