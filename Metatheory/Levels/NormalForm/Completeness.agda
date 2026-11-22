module univTypes.Metatheory.Levels.NormalForm.Completeness where

open import Data.Bool using (true; false; T)
open import Data.List using (List; []; _∷_; [_]; _++_; map)
open import Data.List.Relation.Unary.All using (All; []; _∷_) renaming (map to mapᴬ)
open import Data.Nat using (ℕ; zero; suc; _⊔_; _≤_; _≤ᵇ_; z≤n; s≤s)
open import Data.Nat.Properties
  using (⊔-identityʳ; ⊔-lub; m≤n⇒m≤n⊔o; m≤n⇒m≤o⊔n; ≤-antisym; ≤ᵇ⇒≤; m≤n⇒m⊔n≡n)
  renaming (⊔-assoc to ⊔ℕ-assoc)
open import Data.Product using (_×_; _,_; proj₁; proj₂; map₂)
open import Data.Unit using (tt)
open import Function using (_∘_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

open import univTypes.Specification hiding (_,_)
open import univTypes.Metatheory.Levels.NormalForm
open import univTypes.Metatheory.Levels.NormalForm.Order
open import univTypes.Metatheory.Levels.NormalForm.Merge

-- Completeness of the normaliser: u ~ u' → nf u ≡ nf u'.
--
-- The level normal forms built by `flatten` are well formed (WF): sorted,
-- every offset is at most the constant, and every atom is in normal form. On well-formed normal forms `readback` has `flatten` as left
-- inverse, so `flatten l` is determined by `nf l`. This makes the
-- congruences for `lsuc and `⊔ go through.

-- nf is readback after flatten, on level expressions.
nf-readback : ∀ {n} (l : Lvl n) → nf l ≡ readback (flatten l)
nf-readback `lzero     = refl
nf-readback (`lsuc l)  = refl
nf-readback (l₁ `⊔ l₂) = refl
nf-readback (`latom e) = refl

-- Well-formed level normal forms -------------------------------------------------

Good : ∀ {n} → Term n × ℕ → Set
Good x = nf (proj₁ x) ≡ proj₁ x

record WF {n} (L : LNF n) : Set where
  constructor wf
  field
    sorted  : Sorted (proj₂ L)
    bounded : All (λ x → proj₂ x ≤ proj₁ L) (proj₂ L)
    good    : All Good (proj₂ L)

all-shift : ∀ {n} {P : Term n × ℕ → Set} {xs} → All (P ∘ map₂ suc) xs → All P (shiftₑ xs)
all-shift []       = []
all-shift (p ∷ ps) = p ∷ all-shift ps

wf-shift : ∀ {n} {L : LNF n} → WF L → WF (shift L)
wf-shift (wf s b g) = wf (sorted-shift s) (all-shift (mapᴬ s≤s b)) (all-shift g)

wf-join : ∀ {n} {L M : LNF n} → WF L → WF M → WF (join L M)
wf-join {L = c , _} {d , _} (wf sa ba ga) (wf sb bb gb) =
  wf (merge-sorted sa sb)
     (merge-All ⊔-lub (mapᴬ (m≤n⇒m≤n⊔o d) ba) (mapᴬ (m≤n⇒m≤o⊔n c) bb))
     (merge-All (λ g _ → g) ga gb)

-- Readback, then flatten ------------------------------------------------------------

flatten-lsucⁿ-lzero : ∀ {n} c → flatten (lsucⁿ c (`lzero {n})) ≡ (c , [])
flatten-lsucⁿ-lzero zero = refl
flatten-lsucⁿ-lzero {n} (suc c) rewrite flatten-lsucⁿ-lzero {n} c = refl

flatten-lsucⁿ-atom : ∀ {n} {a : Term n} k → Good (a , k) → flatten (lsucⁿ k (`latom a)) ≡ (k , [ (a , k) ])
flatten-lsucⁿ-atom zero    nfa rewrite nfa = refl
flatten-lsucⁿ-atom (suc k) g          rewrite flatten-lsucⁿ-atom k g = refl

maxOffset-≤ : ∀ {n} {c} {xs : Entries n} → All (λ x → proj₂ x ≤ c) xs → maxOffset xs ≤ c
maxOffset-≤ []       = z≤n
maxOffset-≤ (p ∷ ps) = ⊔-lub p (maxOffset-≤ ps)

-- Without the constant.
flatten-⨆ : ∀ {n} {x : Term n × ℕ} {xs} → Sorted (x ∷ xs) → All Good (x ∷ xs)
  → flatten (⨆ (atomTerm x) (map atomTerm xs)) ≡ (maxOffset (x ∷ xs) , x ∷ xs)
flatten-⨆ {x = a , k} {[]} _ (g ∷ []) rewrite flatten-lsucⁿ-atom k g | ⊔-identityʳ k = refl
flatten-⨆ {x = a , k} {(b , j) ∷ ys} ((lt a<b ∷ _) ∷ s) (g ∷ gs)
  rewrite flatten-lsucⁿ-atom k g | flatten-⨆ s gs | a<b = refl

-- With the constant c at the end.
flatten-⨆-c : ∀ {n} {x : Term n × ℕ} {xs} c → Sorted (x ∷ xs) → All Good (x ∷ xs)
  → flatten (⨆ (atomTerm x) (map atomTerm xs ++ [ lsucⁿ c `lzero ])) ≡ (maxOffset (x ∷ xs) ⊔ c , x ∷ xs)
flatten-⨆-c {n} {x = a , k} {[]} c _ (g ∷ [])
  rewrite flatten-lsucⁿ-atom k g | flatten-lsucⁿ-lzero {n} c | ⊔-identityʳ k = refl
flatten-⨆-c {x = a , k} {(b , j) ∷ ys} c ((lt a<b ∷ _) ∷ s) (g ∷ gs)
  rewrite flatten-lsucⁿ-atom k g | flatten-⨆-c c s gs | a<b | ⊔ℕ-assoc k (j ⊔ maxOffset ys) c = refl

-- The key lemma.
flatten-readback : ∀ {n} {L : LNF n} → WF L → flatten (readback L) ≡ L
flatten-readback {L = c , []}     _          = flatten-lsucⁿ-lzero c
flatten-readback {L = c , x ∷ xs} (wf s b g) with c ≤ᵇ maxOffset (x ∷ xs) in eq
... | true  = trans (flatten-⨆ s g)
                (cong (_, x ∷ xs) (≤-antisym (maxOffset-≤ b) (≤ᵇ⇒≤ c _ (subst T (sym eq) tt))))
... | false = trans (flatten-⨆-c c s g) (cong (_, x ∷ xs) (m≤n⇒m⊔n≡n (maxOffset-≤ b)))

nf-readback-wf : ∀ {n} {L : LNF n} → WF L → nf (readback L) ≡ readback L
nf-readback-wf {L = L} w = trans (nf-readback (readback L)) (cong readback (flatten-readback w))

-- Idempotence and well-formedness ------------------------------------------------

mutual
  nf-idem : ∀ {s n} (e : Tm s n) → nf (nf e) ≡ nf e
  nf-idem (` x)            = refl
  nf-idem (`λ[x⦂ A ] e)    = cong₂ `λ[x⦂_]_ (nf-idem A) (nf-idem e)
  nf-idem (e₁ · e₂)        = cong₂ _·_ (nf-idem e₁) (nf-idem e₂)
  nf-idem (∀[x⦂ t₁ ] t₂)   = cong₂ ∀[x⦂_]_ (nf-idem t₁) (nf-idem t₂)
  nf-idem (`Setω l)        = refl
  nf-idem (`Setn l)        = cong `Setn_ (nf-idem l)
  nf-idem `Level           = refl
  nf-idem (`lvl l)         = cong `lvl (nf-idem l)
  nf-idem (`latom e)       = cong `latom (nf-idem e)
  nf-idem `lzero           = refl
  nf-idem (`lsuc l)        = nf-readback-wf (wf-shift (wf-flatten l))
  nf-idem (l₁ `⊔ l₂)       = nf-readback-wf (wf-join (wf-flatten l₁) (wf-flatten l₂))
  nf-idem (∃[x⦂ t₁ ] t₂)   = cong₂ ∃[x⦂_]_ (nf-idem t₁) (nf-idem t₂)
  nf-idem (e₁ `, e₂)       = cong₂ _`,_ (nf-idem e₁) (nf-idem e₂)
  nf-idem (`proj₁ e)       = cong `proj₁ (nf-idem e)
  nf-idem (`proj₂ e)       = cong `proj₂ (nf-idem e)
  nf-idem (e₁ `≡ e₂)       = cong₂ _`≡_ (nf-idem e₁) (nf-idem e₂)
  nf-idem `refl            = refl
  nf-idem `Unit            = refl
  nf-idem `tt              = refl
  nf-idem `False           = refl
  nf-idem (`absurd P e)    = cong₂ `absurd (nf-idem P) (nf-idem e)
  nf-idem `ℕ               = refl
  nf-idem `zero            = refl
  nf-idem (`suc k)         = cong `suc_ (nf-idem k)
  nf-idem (`natrec P z s t)
    rewrite nf-idem P | nf-idem z | nf-idem s | nf-idem t = refl
  nf-idem (`subst t e₁ e₂) = cong₃ `subst (nf-idem t) (nf-idem e₁) (nf-idem e₂)

  wf-flatten : ∀ {n} (l : Lvl n) → WF (flatten l)
  wf-flatten `lzero     = wf [] [] []
  wf-flatten (`lsuc l)  = wf-shift (wf-flatten l)
  wf-flatten (l₁ `⊔ l₂) = wf-join (wf-flatten l₁) (wf-flatten l₂)
  wf-flatten (`latom e) = wf ([] ∷ []) (z≤n ∷ []) (nf-idem e ∷ [])

-- flatten l is determined by nf l.
flatten-nf : ∀ {n} (e : Lvl n) → flatten (nf e) ≡ flatten e
flatten-nf e = trans (cong flatten (nf-readback e)) (flatten-readback (wf-flatten e))

flatten-cong : ∀ {n} (e e' : Lvl n) → nf e ≡ nf e' → flatten e ≡ flatten e'
flatten-cong e e' p = trans (sym (flatten-nf e)) (trans (cong flatten p) (flatten-nf e'))

-- Completeness ----------------------------------------------------------------------

complete : ∀ {s n} {e e' : Tm s n} → e ~ e' → nf e ≡ nf e'
complete ~-refl = refl
complete (~-sym p) = sym (complete p)
complete (~-trans p q) = trans (complete p) (complete q)
complete (⊔-assoc {l₁ = l₁} {l₂} {l₃}) =
  cong readback (join-assoc (flatten l₁) (flatten l₂) (flatten l₃) (WF.sorted (wf-flatten l₁)) (WF.sorted (wf-flatten l₂)) (WF.sorted (wf-flatten l₃)))
complete (⊔-comm {l₁ = l₁} {l₂}) = cong readback (join-comm (flatten l₁) (flatten l₂))
complete (⊔-idem {l = l}) = trans (cong readback (join-idem (flatten l))) (sym (nf-readback l))
complete (⊔-lzero {l = l}) = trans (cong readback (join-lzero (flatten l))) (sym (nf-readback l))
complete (lsuc-⊔ {l₁ = l₁} {l₂}) = cong readback (shift-join (flatten l₁) (flatten l₂))
complete (⊔-lsuc {l = l}) = cong readback (join-shift (flatten l))
complete (~-λ q p) = cong₂ `λ[x⦂_]_ (complete q) (complete p)
complete (~-· p q) = cong₂ _·_ (complete p) (complete q)
complete (~-∀ p q) = cong₂ ∀[x⦂_]_ (complete p) (complete q)
complete (~-Setn p) = cong `Setn_ (complete p)
complete (~-lvl p) = cong `lvl (complete p)
complete (~-latom p) = cong `latom (complete p)
complete (~-lsuc {l = l} {l'} p) = cong (readback ∘ shift) (flatten-cong l l' (complete p))
complete (~-⊔ {l₁ = l₁} {l₁'} {l₂} {l₂'} p q) =
  cong₂ (λ L M → readback (join L M)) (flatten-cong l₁ l₁' (complete p)) (flatten-cong l₂ l₂' (complete q))
complete (~-∃ p q) = cong₂ ∃[x⦂_]_ (complete p) (complete q)
complete (~-, p q) = cong₂ _`,_ (complete p) (complete q)
complete (~-proj₁ p) = cong `proj₁ (complete p)
complete (~-proj₂ p) = cong `proj₂ (complete p)
complete (~-≡ p q) = cong₂ _`≡_ (complete p) (complete q)
complete (~-subst p q r) = cong₃ `subst (complete p) (complete q) (complete r)
complete (~-suc p) = cong `suc_ (complete p)
complete (~-absurd p q) = cong₂ `absurd (complete p) (complete q)
complete (~-natrec p q r u) rewrite complete p | complete q | complete r | complete u = refl
