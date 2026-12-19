module univTypes.Examples.Issue where

-- Example derivations for the typing rules (universe hierarchy, cumulativity,
-- level-dependent ∀/∃, ≡) and for Value. Checked by typechecking this file.

open import Relation.Binary.PropositionalEquality using (refl; _≡_)
open import Data.Fin using (zero; suc)
open import univTypes.Specification

open import Agda.Primitive
open import Agda.Builtin.Unit


-- From the issue
basic : Set₁
basic = (t : ⊤) → Set

obfuscated : Setω
obfuscated = (λ (ℓ : ⊤ → Level) → ∀ t → Set (ℓ t)) (λ _ → lzero)

-- In my language

myBasicTerm : Term 0
myBasicTerm = ∀[x⦂ `Unit ] `Set


-- Under `λ ℓ and ∀ t: t is the innermost variable.
t : Term 2
t = ` zero

ℓ : Term 2
ℓ = ` (suc zero)

myObfuscatedTerm : Term 0
myObfuscatedTerm = (`λ[x⦂ ∀[x⦂ `Unit ] `Level ] ( ∀[x⦂ `Unit ] `Setn `latom (ℓ · t))) · (`λ[x⦂ `Unit ] `lvl `lzero)

l0 : ∀ {n} →  Lvl n
l0 = `lzero

l1 : ∀ {n} →  Lvl n
l1 =  `lsuc l0

myBasicTyping : ∅ ⊢ myBasicTerm ⦂ `Setn l0 `⊔ l1
myBasicTyping = ⊢-∀ ⊢-Unit (⊢-Setn ⊢-lzero) (⊢-lsuc ⊢-lzero)

myBasicTyping2 : ∅ ⊢ myBasicTerm ⦂ `Setn l1
myBasicTyping2 = ⊢-≈ (mk-≈ (`Setn l1) (↪~*-step (↪~-~ (~-Setn ⊔-lsuc)) ↪~*-refl) ↪~*-refl) myBasicTyping

myBasicTyping3 : ∅ ⊢ myBasicTerm ⦂ `Setω 0
myBasicTyping3 = ⊢-∀-dep (⊢-Set<Setω ⊢-Unit) (⊢-Setn ⊢-lzero) 

myBasicTyping4 : ∅ ⊢ myBasicTerm ⦂ `Setω 0
myBasicTyping4 = ⊢-Set<Setω myBasicTyping2


myObfuscatedTyping : ∅ ⊢ myObfuscatedTerm ⦂ `Setω 0
myObfuscatedTyping = 
    ⊢-·  -- Lambda applied to lambda
        (⊢-λ (⊢-Set<Setω (⊢-∀ ⊢-Unit ⊢-Level ⊢-lzero)) -- ℓ : ⊤ → Level
            (⊢-∀-dep (⊢-Set<Setω ⊢-Unit)       -- ∀ t → Set (ℓ t)
                (⊢-Setn (⊢-latom (⊢-· (⊢-` (suc zero) refl) (⊢-` zero refl))))))
        (⊢-λ -- λ _ → lzero  :  ⊤ → Level
            (⊢-Set<Setω ⊢-Unit) (⊢-lvl ⊢-lzero))

myCoolReduction : myObfuscatedTerm ↪* myBasicTerm
myCoolReduction =
  begin
    myObfuscatedTerm
  ↪⟨ β-λ ⟩                                -- substitute λ _ → lzero for ℓ
    ∀[x⦂ `Unit ] `Setn `latom ((`λ[x⦂ `Unit ] `lvl `lzero) · ` zero)
  ↪⟨ ξ-∀₂ (ξ-Setn (ξ-latom β-λ)) ⟩        -- (λ _ → lzero) t
    ∀[x⦂ `Unit ] `Setn `latom (`lvl `lzero)
  ↪⟨ ξ-∀₂ (ξ-Setn β-latom) ⟩              -- latom (lvl lzero) ↪ lzero
    myBasicTerm
  ∎
  where open ↪*-Reasoning

open import univTypes.Metatheory.Evaluation using (car)
open import Data.Maybe using (Maybe; just) renaming (map to mapᴹ)

-- Running the evaluator on the obfuscated term from the issue yields the
-- basic term: car agrees with myCoolReduction.
brrt : car 1000 myObfuscatedTyping ≡ just myBasicTerm
brrt = refl


-- Precision loss in algorithmic 
-- Because of overlap

open import univTypes.Algorithmic.Checker using (infer-closed)
open import Data.Product using (proj₁)

infer-type : Term 0 → Maybe (Term 0)
infer-type x = mapᴹ proj₁ (infer-closed x)

-- Set 1 
infer-basic : infer-type myBasicTerm ≡ just (`Setn l0 `⊔ l1)
infer-basic = refl

-- Setω
infer-obfuscated : infer-type myObfuscatedTerm ≡ just (`Setω 0)
infer-obfuscated = refl
