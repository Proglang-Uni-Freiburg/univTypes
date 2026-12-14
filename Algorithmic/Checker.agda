module univTypes.Algorithmic.Checker where

open import Data.Nat using (ℕ; zero; suc; _⊔_)
open import Data.Fin using (Fin; zero; suc)
open import Data.Maybe using (Maybe; just; nothing; _>>=_) renaming (map to mapᴹ)
open import Data.Product using (Σ; _×_; proj₁; proj₂) renaming (_,_ to ⟨_,_⟩)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (yes; no)

open import univTypes.Specification
open import univTypes.Metatheory.Confluence.Conversion using (≈-refl; ≈-sym; ≈-trans; ≈-∀; ≈-≡; ≡→≈)
open import univTypes.Metatheory.Typing.Substitution using (⊢ren; ⊢wk)
open import univTypes.Normalisation.SN.Inductive using (SN; sn-⇒)
open import univTypes.Normalisation.SN.Properties using (_⇒*_; ⇒*-refl; ⇒*-step; ⇒*→≈; ⇒*→↪*)
open import univTypes.Normalisation.Fundamental using (sn-wt)
open import univTypes.Normalisation.Canonicity using (subject-reduction*)
open import univTypes.Algorithmic.Conversion using (conv)
open import univTypes.Algorithmic.Strengthening using (unwk)
open import univTypes.Algorithmic.Sorts

-- A bidirectional type checker. Types are inferred for most terms and
-- checked for pairs and refl; conversion is used only where inference meets
-- checking. The checker never normalises: it weak-head reduces a type to
-- see its head (a function type for an application, a universe for a
-- domain, …) and compares types with the lazy conversion algorithm.
--
-- The result is a declarative derivation, so the checker is sound by
-- construction. It terminates: recursion is on the term, and weak-head
-- reduction and conversion recurse on SN derivations, which exist for the
-- types it meets because they are well typed (the fundamental theorem).
-- It is not complete; the gaps are (i) Setω k is not lifted to Setω (k+1),
-- (ii) a codomain level that mentions the bound variable syntactically
-- makes the function type large, even if the dependency would reduce
-- away, (iii) levels the checker has to re-establish (the codomain level
-- of a small ∀/∃, the level of ≡) may only have variables as atoms.

-- Results -----------------------------------------------------------------------------------

-- An inferred type, with its sort (so that it can be reduced and compared).
record Inferred {n} (Γ : Context n) (e : Term n) : Set where
  constructor inferred
  field
    T  : Term n
    ⊢e : Γ ⊢ e ⦂ T
    sT : TySort Γ T

-- A type, with a well-formed level if it is small (so that its universe
-- has a sort as well).
data TySortW {n} (Γ : Context n) (A : Term n) : Set where
  smallW : (l : Lvl n) → Γ ⊢ A ⦂ `Setn l → Γ ⊢ₗ l → TySortW Γ A
  largeW : (k : ℕ) → Γ ⊢ A ⦂ `Setω k → TySortW Γ A

plain : ∀ {n} {Γ : Context n} {A : Term n} → TySortW Γ A → TySort Γ A
plain (smallW l d _) = small l d
plain (largeW k d)   = large k d

-- A type as a term, with its universe as its type.
typeOf : ∀ {n} {Γ : Context n} {A : Term n} → TySortW Γ A → Inferred Γ A
typeOf (smallW l d dl) = inferred (`Setn l) d (small (`lsuc l) (⊢-Setn dl))
typeOf (largeW k d)    = inferred (`Setω k) d (large (suc k) ⊢-Setω)

setSort : ∀ {n} {Γ : Context n} → TySort Γ `Set
setSort = small (`lsuc `lzero) (⊢-Setn ⊢-lzero)

levelSort : ∀ {n} {Γ : Context n} → TySort Γ `Level
levelSort = small `lzero ⊢-Level

natSort : ∀ {n} {Γ : Context n} → TySort Γ `ℕ
natSort = small `lzero ⊢-ℕ

falseSort : ∀ {n} {Γ : Context n} → TySort Γ `False
falseSort = small `lzero ⊢-False

-- Weak head reduction and conversion of types ---------------------------------------------------

der : ∀ {n} {Γ : Context n} {T : Term n} → TySort Γ T → Σ (Term n) λ U → Γ ⊢ T ⦂ U
der (small l d) = ⟨ _ , d ⟩
der (large k d) = ⟨ _ , d ⟩

snSort : ∀ {n} {Γ : Context n} {T : Term n} → ⊢ᵃ Γ → TySort Γ T → SN T
snSort wf s = sn-wt (forget wf) (proj₂ (der s))

whnf : ∀ {n} {e : Term n} → SN e → Σ (Term n) λ w → e ⇒* w
whnf (sn-⇒ r s) with whnf s
... | ⟨ w , rs ⟩ = ⟨ w , ⇒*-step r rs ⟩
whnf {e = e} _ = ⟨ e , ⇒*-refl ⟩

srSort : ∀ {n} {Γ : Context n} {T W : Term n} → TySort Γ T → T ↪* W → TySort Γ W
srSort (small l d) rs = small l (subject-reduction* d rs)
srSort (large k d) rs = large k (subject-reduction* d rs)

-- The weak head normal form of a type.
record Whnf {n} (Γ : Context n) (T : Term n) : Set where
  constructor whnf⟨_,_,_⟩
  field
    W   : Term n
    T≈W : T ≈ W
    sW  : TySort Γ W

red : ∀ {n} {Γ : Context n} {T : Term n} → ⊢ᵃ Γ → TySort Γ T → Whnf Γ T
red wf sT with whnf (snSort wf sT)
... | ⟨ W , rs ⟩ = whnf⟨ W , ⇒*→≈ rs , srSort sT (⇒*→↪* rs) ⟩

convTy : ∀ {n} {Γ : Context n} {T T' : Term n} → ⊢ᵃ Γ → TySort Γ T → TySort Γ T' → Maybe (T ≈ T')
convTy wf s s' with conv (snSort wf s) (snSort wf s')
... | yes p = just p
... | no _  = nothing

convTm : ∀ {n} {Γ : Context n} {a b A B : Term n} → ⊢ᵃ Γ → Γ ⊢ a ⦂ A → Γ ⊢ b ⦂ B → Maybe (a ≈ b)
convTm wf da db with conv (sn-wt (forget wf) da) (sn-wt (forget wf) db)
... | yes p = just p
... | no _  = nothing

-- Views of types ------------------------------------------------------------------------------

asType : ∀ {n} {Γ : Context n} {A : Term n} → ⊢ᵃ Γ → Inferred Γ A → Maybe (TySortW Γ A)
asType wf (inferred T ⊢A sT) with red wf sT
... | whnf⟨ `Setn l , T≈ , sW ⟩ = just (smallW l (⊢-≈ T≈ ⊢A) (invert-Setn (proj₂ (der sW))))
... | whnf⟨ `Setω k , T≈ , _ ⟩  = just (largeW k (⊢-≈ T≈ ⊢A))
... | _                         = nothing

record Binder {n} (Γ : Context n) (T : Term n) (former : Term n → Term (suc n) → Term n) : Set where
  constructor binder
  field
    A  : Term n
    B  : Term (suc n)
    eq : T ≈ former A B
    sA : TySort Γ A
    sB : TySort (Γ , A) B

asΠ : ∀ {n} {Γ : Context n} {T : Term n} → ⊢ᵃ Γ → TySort Γ T → Maybe (Binder Γ T ∀[x⦂_]_)
asΠ wf sT with red wf sT
... | whnf⟨ ∀[x⦂ A ] B , T≈ , sW ⟩ =
  just (binder A B T≈ (proj₁ (invert-∀ (proj₂ (der sW)))) (proj₂ (invert-∀ (proj₂ (der sW)))))
... | _ = nothing

asΣ : ∀ {n} {Γ : Context n} {T : Term n} → ⊢ᵃ Γ → TySort Γ T → Maybe (Binder Γ T ∃[x⦂_]_)
asΣ wf sT with red wf sT
... | whnf⟨ ∃[x⦂ A ] B , T≈ , sW ⟩ =
  just (binder A B T≈ (proj₁ (invert-∃ (proj₂ (der sW)))) (proj₂ (invert-∃ (proj₂ (der sW)))))
... | _ = nothing

record Equality {n} (Γ : Context n) (T : Term n) : Set where
  constructor equality
  field
    u₁ u₂ : Term n
    eq    : T ≈ u₁ `≡ u₂
    t     : Term n
    l     : Lvl n
    ⊢t    : Γ ⊢ t ⦂ `Setn l
    ⊢u₁   : Γ ⊢ u₁ ⦂ t
    ⊢u₂   : Γ ⊢ u₂ ⦂ t

asId : ∀ {n} {Γ : Context n} {T : Term n} → ⊢ᵃ Γ → TySort Γ T → Maybe (Equality Γ T)
asId wf sT with red wf sT
... | whnf⟨ u₁ `≡ u₂ , T≈ , sW ⟩ with invert-≡ (proj₂ (der sW))
...   | ⟨ t , ⟨ l , ⟨ dt , ⟨ d₁ , d₂ ⟩ ⟩ ⟩ ⟩ = just (equality u₁ u₂ T≈ t l dt d₁ d₂)
asId wf sT | _ = nothing

-- Levels the checker has to establish itself: atoms must be variables (of a
-- type convertible to Level) or level literals.
wfLevel : ∀ {n} {Γ : Context n} → ⊢ᵃ Γ → (l : Lvl n) → Maybe (Γ ⊢ₗ l)
wfLevel wf `lzero = just ⊢-lzero
wfLevel wf (`lsuc l) = mapᴹ ⊢-lsuc (wfLevel wf l)
wfLevel wf (l₁ `⊔ l₂) = do
  d₁ ← wfLevel wf l₁
  d₂ ← wfLevel wf l₂
  just (⊢-⊔ d₁ d₂)
wfLevel wf (`latom (` x)) = mapᴹ (λ p → ⊢-latom (⊢-≈ p (⊢-` x refl))) (convTy wf (lookupSort wf x) levelSort)
wfLevel wf (`latom (`lvl l)) = mapᴹ (λ d → ⊢-latom (⊢-lvl d)) (wfLevel wf l)
wfLevel wf _ = nothing

-- The sort of ∀ and ∃ from the sorts of their parts: small if both are
-- small and the codomain level does not mention the bound variable, large
-- otherwise.
module Former (former : ∀ {n} → Term n → Term (suc n) → Term n)
  (rule  : ∀ {n} {Γ : Context n} {A : Term n} {B : Term (suc n)} {l₁ l₂ : Lvl n}
         → Γ ⊢ A ⦂ `Setn l₁ → Γ , A ⊢ B ⦂ `Setn (ren wk l₂) → Γ ⊢ₗ l₂ → Γ ⊢ former A B ⦂ `Setn (l₁ `⊔ l₂))
  (ruleω : ∀ {n} {Γ : Context n} {A : Term n} {B : Term (suc n)} {k₁ k₂ : ℕ}
         → Γ ⊢ A ⦂ `Setω k₁ → Γ , A ⊢ B ⦂ `Setω k₂ → Γ ⊢ former A B ⦂ `Setω (k₁ ⊔ k₂))
  (ruleD : ∀ {n} {Γ : Context n} {A : Term n} {B : Term (suc n)} {k₁ : ℕ} {l₂ : Lvl (suc n)}
         → Γ ⊢ A ⦂ `Setω k₁ → Γ , A ⊢ B ⦂ `Setn l₂ → Γ ⊢ former A B ⦂ `Setω k₁) where

  form : ∀ {n} {Γ : Context n} {A : Term n} {B : Term (suc n)}
    → ⊢ᵃ Γ → TySortW Γ A → TySort (Γ , A) B → TySortW Γ (former A B)
  form {Γ = Γ} {A} {B} wf (smallW l₁ d₁ dl₁) (small L₂ d₂) with unwk L₂
  ... | nothing = largeW 0 (ruleD (⊢-Set<Setω d₁) d₂)
  ... | just ⟨ l₂ , eq ⟩ with wfLevel wf l₂
  ...   | nothing  = largeW 0 (ruleD (⊢-Set<Setω d₁) d₂)
  ...   | just dl₂ =
    smallW (l₁ `⊔ l₂) (rule d₁ (subst (λ L → Γ , A ⊢ B ⦂ `Setn L) (sym eq) d₂) dl₂) (⊢-⊔ dl₁ dl₂)
  form wf (smallW l₁ d₁ _) (large k₂ d₂) = largeW (0 ⊔ k₂) (ruleω (⊢-Set<Setω d₁) d₂)
  form wf (largeW k₁ d₁) (small L₂ d₂)   = largeW k₁ (ruleD d₁ d₂)
  form wf (largeW k₁ d₁) (large k₂ d₂)   = largeW (k₁ ⊔ k₂) (ruleω d₁ d₂)

open Former ∀[x⦂_]_ ⊢-∀ ⊢-∀ω ⊢-∀-dep renaming (form to formΠ)
open Former ∃[x⦂_]_ ⊢-∃ ⊢-∃ω ⊢-∃-dep renaming (form to formΣ)

-- natrec ------------------------------------------------------------------------------------

-- The type of natrec's step function.
Step : ∀ {n} → Term n → Term n
Step P = ∀[x⦂ `ℕ ] ∀[x⦂ ren wk P · ` zero ] (ren wk (ren wk P) · `suc (` suc zero))

-- A motive, in Set (with a level not mentioning the number) or in Setω.
data Motive {n} (Γ : Context n) (P : Term n) : Set where
  mSmall : (l : Lvl n) → Γ ⊢ P ⦂ ∀[x⦂ `ℕ ] `Setn (ren wk l) → Motive Γ P
  mLarge : (m : ℕ) → Γ ⊢ P ⦂ ∀[x⦂ `ℕ ] `Setω m → Motive Γ P

motiveFrom : ∀ {n} {Γ : Context n} {P T A : Term n} {C : Term (suc n)}
  → Γ ⊢ P ⦂ T → T ≈ ∀[x⦂ A ] C → A ≈ `ℕ → Whnf (Γ , A) C → Maybe (Motive Γ P)
motiveFrom ⊢P eq A≈ whnf⟨ `Setn L , C≈W , _ ⟩ with unwk L
... | just ⟨ l , eqL ⟩ =
  just (mSmall l (⊢-≈ (≈-trans eq (≈-∀ A≈ (≈-trans C≈W (≡→≈ (cong `Setn_ (sym eqL)))))) ⊢P))
... | nothing = nothing
motiveFrom ⊢P eq A≈ whnf⟨ `Setω m , C≈W , _ ⟩ = just (mLarge m (⊢-≈ (≈-trans eq (≈-∀ A≈ C≈W)) ⊢P))
motiveFrom ⊢P eq A≈ _ = nothing

private
  -- The motive under one and two binders.
  ⊢P₁ : ∀ {n} {Γ : Context n} {P M : Term n} → Γ ⊢ P ⦂ M → Γ , `ℕ ⊢ ren wk P ⦂ ren wk M
  ⊢P₁ {Γ = Γ} ⊢P = ⊢ren (⊢wk {Γ = Γ} {t = `ℕ}) ⊢P

  ⊢P₂ : ∀ {n} {Γ : Context n} {P M : Term n} → Γ ⊢ P ⦂ M
    → Γ , `ℕ , ren wk P · ` zero ⊢ ren wk (ren wk P) ⦂ ren wk (ren wk M)
  ⊢P₂ {Γ = Γ} {P} ⊢P = ⊢ren (⊢wk {Γ = Γ , `ℕ} {t = ren wk P · ` zero}) (⊢P₁ ⊢P)

stepSort : ∀ {n} {Γ : Context n} {P : Term n} → Motive Γ P → TySort Γ (Step P)
stepSort (mSmall l ⊢P) =
  large _ (⊢-∀ω (⊢-Set<Setω ⊢-ℕ)
                (⊢-∀ω (⊢-Set<Setω (⊢-· (⊢P₁ ⊢P) (⊢-` zero refl)))
                      (⊢-Set<Setω (⊢-· (⊢P₂ ⊢P) (⊢-suc (⊢-` (suc zero) refl))))))
stepSort (mLarge m ⊢P) =
  large _ (⊢-∀ω (⊢-Set<Setω ⊢-ℕ)
                (⊢-∀ω (⊢-· (⊢P₁ ⊢P) (⊢-` zero refl))
                      (⊢-· (⊢P₂ ⊢P) (⊢-suc (⊢-` (suc zero) refl)))))

-- The checker ---------------------------------------------------------------------------------

infer  : ∀ {n} {Γ : Context n} → ⊢ᵃ Γ → (e : Term n) → Maybe (Inferred Γ e)
check  : ∀ {n} {Γ : Context n} → ⊢ᵃ Γ → (e T : Term n) → TySort Γ T → Maybe (Γ ⊢ e ⦂ T)
checkₗ : ∀ {n} {Γ : Context n} → ⊢ᵃ Γ → (l : Lvl n) → Maybe (Γ ⊢ₗ l)
isType : ∀ {n} {Γ : Context n} → ⊢ᵃ Γ → (A : Term n) → Maybe (TySortW Γ A)

isType wf A = infer wf A >>= asType wf

infer {Γ = Γ} wf (` x) = just (inferred (lookup Γ x) (⊢-` x refl) (lookupSort wf x))
infer wf (`λ[x⦂ A ] b) = do
  sA ← isType wf A
  inferred C ⊢b sC ← infer (wf ,ᵃ plain sA) b
  just (inferred (∀[x⦂ A ] C) (⊢-λ (proj₂ (toω (plain sA))) ⊢b) (plain (formΠ wf sA sC)))
infer wf (f · a) = do
  inferred T ⊢f sT ← infer wf f
  binder A B eq sA sB ← asΠ wf sT
  ⊢a ← check wf a A sA
  just (inferred (B [ a ]) (⊢-· (⊢-≈ eq ⊢f) ⊢a) (subSort sB ⊢a))
infer wf (∀[x⦂ A ] B) = do
  sA ← isType wf A
  sB ← isType (wf ,ᵃ plain sA) B
  just (typeOf (formΠ wf sA (plain sB)))
infer wf (∃[x⦂ A ] B) = do
  sA ← isType wf A
  sB ← isType (wf ,ᵃ plain sA) B
  just (typeOf (formΣ wf sA (plain sB)))
infer wf (`Setω k) = just (inferred (`Setω (suc k)) ⊢-Setω (large (suc (suc k)) ⊢-Setω))
infer wf (`Setn l) = do
  dl ← checkₗ wf l
  just (inferred (`Setn (`lsuc l)) (⊢-Setn dl) (small (`lsuc (`lsuc l)) (⊢-Setn (⊢-lsuc dl))))
infer wf `Level = just (inferred `Set ⊢-Level setSort)
infer wf `Unit  = just (inferred `Set ⊢-Unit setSort)
infer wf `ℕ     = just (inferred `Set ⊢-ℕ setSort)
infer wf `False = just (inferred `Set ⊢-False setSort)
infer wf `tt    = just (inferred `Unit ⊢-tt (small `lzero ⊢-Unit))
infer wf `zero  = just (inferred `ℕ ⊢-zero natSort)
infer wf (`suc k) = do
  ⊢k ← check wf k `ℕ natSort
  just (inferred `ℕ (⊢-suc ⊢k) natSort)
infer wf (`lvl l) = do
  dl ← checkₗ wf l
  just (inferred `Level (⊢-lvl dl) levelSort)
infer wf (`proj₁ p) = do
  inferred T ⊢p sT ← infer wf p
  binder A B eq sA sB ← asΣ wf sT
  just (inferred A (⊢-proj₁ (⊢-≈ eq ⊢p)) sA)
infer wf (`proj₂ p) = do
  inferred T ⊢p sT ← infer wf p
  binder A B eq sA sB ← asΣ wf sT
  just (inferred (B [ `proj₁ p ]) (⊢-proj₂ (⊢-≈ eq ⊢p)) (subSort sB (⊢-proj₁ (⊢-≈ eq ⊢p))))
infer wf (a `≡ b) with infer wf a
... | just (inferred t ⊢a (small l dt)) = do
  ⊢b ← check wf b t (small l dt)
  dl ← wfLevel wf l
  just (inferred (`Setn l) (⊢-≡ dt ⊢a ⊢b) (small (`lsuc l) (⊢-Setn dl)))
... | _ = nothing
infer {Γ = Γ} wf (`subst t e₁ e₂) = do
  inferred T₁ ⊢e₁ s₁ ← infer wf e₁
  equality u₁ u₂ eq t' l' dt' du₁ du₂ ← asId wf s₁
  smallW L dM _ ← isType (wf ,ᵃ small l' dt') t
    where _ → nothing
  ⟨ l , eqL ⟩ ← unwk L
  ⊢e₂ ← check wf e₂ (t [ u₁ ]) (subSort (small L dM) du₁)
  just (inferred (t [ u₂ ])
    (⊢-subst (subst (λ L → Γ , t' ⊢ t ⦂ `Setn L) (sym eqL) dM) du₁ du₂ (⊢-≈ eq ⊢e₁) ⊢e₂)
    (subSort (small L dM) du₂))
infer wf (`natrec P z s t) = do
  inferred T ⊢P sT ← infer wf P
  binder A C eq sA sC ← asΠ wf sT
  A≈ ← convTy wf sA natSort
  M ← motiveFrom ⊢P eq A≈ (red (wf ,ᵃ sA) sC)
  natrecWith wf M
  where
  natrecWith : _ → Motive _ P → Maybe (Inferred _ (`natrec P z s t))
  natrecWith wf M@(mSmall l ⊢P) = do
    ⊢z ← check wf z (P · `zero) (large 0 (⊢-Set<Setω (⊢-· ⊢P ⊢-zero)))
    ⊢s ← check wf s (Step P) (stepSort M)
    ⊢t ← check wf t `ℕ natSort
    just (inferred (P · t) (⊢-natrec ⊢P ⊢z ⊢s ⊢t) (large 0 (⊢-Set<Setω (⊢-· ⊢P ⊢t))))
  natrecWith wf M@(mLarge m ⊢P) = do
    ⊢z ← check wf z (P · `zero) (large m (⊢-· ⊢P ⊢-zero))
    ⊢s ← check wf s (Step P) (stepSort M)
    ⊢t ← check wf t `ℕ natSort
    just (inferred (P · t) (⊢-natrecω ⊢P ⊢z ⊢s ⊢t) (large m (⊢-· ⊢P ⊢t)))
infer wf (`absurd P e) = do
  sP ← isType wf P
  ⊢e ← check wf e `False falseSort
  just (inferred P (⊢-absurd (proj₂ (toω (plain sP))) ⊢e) (plain sP))
infer wf (a `, b) = nothing
infer wf `refl    = nothing

check wf (a `, b) T sT = do
  binder A B eq sA sB ← asΣ wf sT
  ⊢a ← check wf a A sA
  ⊢b ← check wf b (B [ a ]) (subSort sB ⊢a)
  just (⊢-≈ (≈-sym eq) (⊢-, ⊢a ⊢b (proj₂ (toω sB))))
check wf `refl T sT = do
  equality u₁ u₂ eq t l dt du₁ du₂ ← asId wf sT
  p ← convTm wf du₁ du₂
  just (⊢-≈ (≈-sym eq) (⊢-≈ (≈-≡ ≈-refl p) (⊢-refl du₁)))
check wf e T sT = do
  inferred T' ⊢e sT' ← infer wf e
  p ← convTy wf sT' sT
  just (⊢-≈ p ⊢e)

checkₗ wf `lzero = just ⊢-lzero
checkₗ wf (`lsuc l) = mapᴹ ⊢-lsuc (checkₗ wf l)
checkₗ wf (l₁ `⊔ l₂) = do
  d₁ ← checkₗ wf l₁
  d₂ ← checkₗ wf l₂
  just (⊢-⊔ d₁ d₂)
checkₗ wf (`latom e) = mapᴹ ⊢-latom (check wf e `Level levelSort)

-- Closed terms -----------------------------------------------------------------------------

-- Infer the type of a closed term.
infer-closed : (e : Term 0) → Maybe (Σ (Term 0) λ T → ∅ ⊢ e ⦂ T)
infer-closed e = mapᴹ (λ i → ⟨ Inferred.T i , Inferred.⊢e i ⟩) (infer ∅ᵃ e)

-- Check a closed term against a closed type.
check-closed : (e T : Term 0) → Maybe (∅ ⊢ e ⦂ T)
check-closed e T = isType ∅ᵃ T >>= λ sT → check ∅ᵃ e T (plain sT)
