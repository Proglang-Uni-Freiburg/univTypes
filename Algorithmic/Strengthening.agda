module univTypes.Algorithmic.Strengthening where

open import Data.Nat using (ℕ; suc)
open import Data.Fin using (Fin; zero; suc; punchIn; punchOut)
open import Data.Fin.Properties using (punchIn-punchOut) renaming (_≟_ to _≟ᶠ_)
open import Data.Maybe using (Maybe; just; nothing; _>>=_)
open import Data.Product using (Σ) renaming (_,_ to ⟨_,_⟩)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; trans)
open import Relation.Nullary using (yes; no)

open import univTypes.Specification
open import univTypes.Foundations.Postulates using (fun-ext)
open import Agda.Builtin.Equality.Erase using (primEraseEquality)

-- Syntactic strengthening: remove the variable i if it does not occur.
-- Used by the checker to decide whether a codomain level depends on the
-- bound variable (⊢-∀ versus ⊢-∀-dep), without evaluating anything: a level
-- that mentions the variable only inside a redex counts as dependent.

ren-ext : ∀ {s m n} {ρ ρ' : Ren m n} → (∀ x → ρ x ≡ ρ' x) → (e : Tm s m) → ren ρ e ≡ ren ρ' e
ren-ext h e = primEraseEquality (cong (λ r → ren r e) (fun-ext h))

private
  ext-punch : ∀ {n} (i : Fin (suc n)) → ∀ x → extᵣ (punchIn i) x ≡ punchIn (suc i) x
  ext-punch i zero    = refl
  ext-punch i (suc x) = refl

  -- Under a binder.
  bind : ∀ {s n} (i : Fin (suc n)) {b : Tm s (suc (suc n))} (b' : Tm s (suc n))
    → ren (punchIn (suc i)) b' ≡ b → ren (extᵣ (punchIn i)) b' ≡ b
  bind i b' q = trans (ren-ext (ext-punch i) b') q

Str : ∀ {s n} → Fin (suc n) → Tm s (suc n) → Set
Str {s} {n} i e = Maybe (Σ (Tm s n) λ e' → ren (punchIn i) e' ≡ e)

str : ∀ {s n} (i : Fin (suc n)) (e : Tm s (suc n)) → Str i e
str i (` x) with i ≟ᶠ x
... | yes _  = nothing
... | no i≢x = just ⟨ ` punchOut i≢x , cong `_ (punchIn-punchOut i≢x) ⟩
str i (`λ[x⦂ A ] b) = do
  ⟨ A' , p ⟩ ← str i A
  ⟨ b' , q ⟩ ← str (suc i) b
  just ⟨ `λ[x⦂ A' ] b' , cong₂ `λ[x⦂_]_ p (bind i b' q) ⟩
str i (f · a) = do
  ⟨ f' , p ⟩ ← str i f
  ⟨ a' , q ⟩ ← str i a
  just ⟨ f' · a' , cong₂ _·_ p q ⟩
str i (∀[x⦂ A ] B) = do
  ⟨ A' , p ⟩ ← str i A
  ⟨ B' , q ⟩ ← str (suc i) B
  just ⟨ ∀[x⦂ A' ] B' , cong₂ ∀[x⦂_]_ p (bind i B' q) ⟩
str i (`Setω k) = just ⟨ `Setω k , refl ⟩
str i (`Setn l) = do
  ⟨ l' , p ⟩ ← str i l
  just ⟨ `Setn l' , cong `Setn_ p ⟩
str i `Level = just ⟨ `Level , refl ⟩
str i (`lvl l) = do
  ⟨ l' , p ⟩ ← str i l
  just ⟨ `lvl l' , cong `lvl p ⟩
str i (`latom e) = do
  ⟨ e' , p ⟩ ← str i e
  just ⟨ `latom e' , cong `latom p ⟩
str i `lzero = just ⟨ `lzero , refl ⟩
str i (`lsuc l) = do
  ⟨ l' , p ⟩ ← str i l
  just ⟨ `lsuc l' , cong `lsuc p ⟩
str i (l₁ `⊔ l₂) = do
  ⟨ l₁' , p ⟩ ← str i l₁
  ⟨ l₂' , q ⟩ ← str i l₂
  just ⟨ l₁' `⊔ l₂' , cong₂ _`⊔_ p q ⟩
str i (∃[x⦂ A ] B) = do
  ⟨ A' , p ⟩ ← str i A
  ⟨ B' , q ⟩ ← str (suc i) B
  just ⟨ ∃[x⦂ A' ] B' , cong₂ ∃[x⦂_]_ p (bind i B' q) ⟩
str i (a `, b) = do
  ⟨ a' , p ⟩ ← str i a
  ⟨ b' , q ⟩ ← str i b
  just ⟨ a' `, b' , cong₂ _`,_ p q ⟩
str i (`proj₁ e) = do
  ⟨ e' , p ⟩ ← str i e
  just ⟨ `proj₁ e' , cong `proj₁ p ⟩
str i (`proj₂ e) = do
  ⟨ e' , p ⟩ ← str i e
  just ⟨ `proj₂ e' , cong `proj₂ p ⟩
str i (a `≡ b) = do
  ⟨ a' , p ⟩ ← str i a
  ⟨ b' , q ⟩ ← str i b
  just ⟨ a' `≡ b' , cong₂ _`≡_ p q ⟩
str i `refl = just ⟨ `refl , refl ⟩
str i (`subst t e₁ e₂) = do
  ⟨ t' , p ⟩ ← str (suc i) t
  ⟨ e₁' , q ⟩ ← str i e₁
  ⟨ e₂' , r ⟩ ← str i e₂
  just ⟨ `subst t' e₁' e₂' , cong₂ (λ x y → x y) (cong₂ `subst (bind i t' p) q) r ⟩
str i `Unit = just ⟨ `Unit , refl ⟩
str i `tt = just ⟨ `tt , refl ⟩
str i `False = just ⟨ `False , refl ⟩
str i (`absurd P e) = do
  ⟨ P' , p ⟩ ← str i P
  ⟨ e' , q ⟩ ← str i e
  just ⟨ `absurd P' e' , cong₂ `absurd p q ⟩
str i `ℕ = just ⟨ `ℕ , refl ⟩
str i `zero = just ⟨ `zero , refl ⟩
str i (`suc k) = do
  ⟨ k' , p ⟩ ← str i k
  just ⟨ `suc k' , cong `suc_ p ⟩
str i (`natrec P z s t) = do
  ⟨ P' , p ⟩ ← str i P
  ⟨ z' , q ⟩ ← str i z
  ⟨ s' , r ⟩ ← str i s
  ⟨ t' , u ⟩ ← str i t
  just ⟨ `natrec P' z' s' t' , cong₂ (λ f x → f x) (cong₂ (λ f x → f x) (cong₂ (`natrec) p q) r) u ⟩

-- The newest variable.
unwk : ∀ {s n} (e : Tm s (suc n)) → Maybe (Σ (Tm s n) λ e' → ren wk e' ≡ e)
unwk e = str zero e
