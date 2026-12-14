module univTypes.Algorithmic.Conversion where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Nat using (ℕ; suc)
open import Data.Fin using (Fin)
import Data.Nat.Properties as ℕP
import Data.Fin.Properties as FinP
open import Data.Product using (Σ; _×_; ∃-syntax; proj₁; proj₂) renaming (_,_ to ⟨_,_⟩)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (Dec; yes; no; ¬_)

open import univTypes.Specification
open import univTypes.Metatheory.Confluence.Modulo using (↪*→↪~*; ~→↪~*)
open import univTypes.Metatheory.Confluence.Conversion
  using (≈-refl; ≈-sym; ≈-trans; ↪→≈; ↪*→≈; ≈-λ; ≈-·; ≈-∀; ≈-∃; ≈-,; ≈-≡; ≈-proj₁; ≈-proj₂;
         ≈-subst; ≈-Setn; ≈-lvl; ≈-suc; ≈-natrec; ≈-absurd)
open import univTypes.Metatheory.Levels.Equality using (~→≋; _≋_; ~-Setω-inj)
open _≋_
open import univTypes.Metatheory.Levels.Decision using (_~?_)
open import univTypes.Normalisation.NormalForms using (≈-Value)
open import univTypes.Normalisation.SN.Inductive

-- Lazy (algorithmic) conversion, in the style of Abel, Öhman, Vezzosi:
-- follow weak head steps, compare the heads of the weak head normal forms,
-- and recurse into their parts. No term is normalised by the algorithm.
-- Levels are compared by the level normaliser (they are small and must be
-- compared up to the level equations anyway).
--
-- The algorithm is driven by inductive SN derivations (for well-typed
-- terms from the fundamental theorem); recursion is structural on them.
-- A negative answer is justified through normal forms: convertible terms
-- have ~-equal normal forms (≈-Value), and an SN derivation of a weak head
-- normal form produces a normal form with the same head. This is only in
-- the proof; the answer itself is computed lazily.

-- Normal forms of SN derivations ---------------------------------------------------------

vnf : ∀ {s n} {e : Tm s n} → SN e → Tm s n
vnf s = proj₁ (nf s)

vnfₑ : ∀ {n} {e : Term n} → SNe e → Term n
vnfₑ s = proj₁ (nfₑ s)

private
  ↪*→≈' : ∀ {s n} {e e' : Tm s n} → e ↪* e' → e ≈ e'
  ↪*→≈' = ↪*→≈

-- Convertible terms have ~-equal normal forms.
nf~ : ∀ {s n} {a b : Tm s n} (sa : SN a) (sb : SN b) → a ≈ b → vnf sa ~ vnf sb
nf~ sa sb eq =
  ≈-Value (proj₂ (proj₂ (nf sa))) (proj₂ (proj₂ (nf sb)))
          (≈-trans (≈-sym (↪*→≈ (proj₁ (proj₂ (nf sa))))) (≈-trans eq (↪*→≈ (proj₁ (proj₂ (nf sb))))))

nf~ₑ : ∀ {n} {a b : Term n} (sa : SNe a) (sb : SNe b) → a ≈ b → vnfₑ sa ~ vnfₑ sb
nf~ₑ sa sb eq =
  ≈-Value (val-neu (proj₂ (proj₂ (nfₑ sa)))) (val-neu (proj₂ (proj₂ (nfₑ sb))))
          (≈-trans (≈-sym (↪*→≈ (proj₁ (proj₂ (nfₑ sa))))) (≈-trans eq (↪*→≈ (proj₁ (proj₂ (nfₑ sb))))))

-- ~-equal normal forms make convertible terms.
comp : ∀ {s n} {a b : Tm s n} (sa : SN a) (sb : SN b) → vnf sa ~ vnf sb → a ≈ b
comp sa sb p = mk-≈ (vnf sb) (↪~*-trans (↪*→↪~* (proj₁ (proj₂ (nf sa)))) (~→↪~* p))
                    (↪*→↪~* (proj₁ (proj₂ (nf sb))))

compₑ : ∀ {n} {a b : Term n} (sa : SNe a) (sb : SNe b) → vnfₑ sa ~ vnfₑ sb → a ≈ b
compₑ sa sb p = mk-≈ (vnfₑ sb) (↪~*-trans (↪*→↪~* (proj₁ (proj₂ (nfₑ sa)))) (~→↪~* p))
                     (↪*→↪~* (proj₁ (proj₂ (nfₑ sb))))

-- Heads ------------------------------------------------------------------------------------

data Tag : Set where
  tvar tλ t· t∀ tSetω tSetn tLevel tlvl t∃ t, tproj₁ tproj₂ t≡ trefl tsubst : Tag
  tUnit ttt tℕ tzero tsuc tnatrec tFalse tabsurd : Tag

tag : ∀ {n} → Term n → Tag
tag (` _)            = tvar
tag (`λ[x⦂ _ ] _)    = tλ
tag (_ · _)          = t·
tag (∀[x⦂ _ ] _)     = t∀
tag (`Setω _)        = tSetω
tag (`Setn _)        = tSetn
tag `Level           = tLevel
tag (`lvl _)         = tlvl
tag (∃[x⦂ _ ] _)     = t∃
tag (_ `, _)         = t,
tag (`proj₁ _)       = tproj₁
tag (`proj₂ _)       = tproj₂
tag (_ `≡ _)         = t≡
tag `refl            = trefl
tag (`subst _ _ _)   = tsubst
tag `Unit            = tUnit
tag `tt              = ttt
tag `ℕ               = tℕ
tag `zero            = tzero
tag (`suc _)         = tsuc
tag (`natrec _ _ _ _) = tnatrec
tag `False           = tFalse
tag (`absurd _ _)    = tabsurd

tag-~ : ∀ {n} {v v' : Term n} → v ~ v' → tag v ≡ tag v'
tag-~ p with ~→≋ p
... | ≋-` = refl
... | ≋-λ _ _ = refl
... | ≋-· _ _ = refl
... | ≋-∀ _ _ = refl
... | ≋-Setω = refl
... | ≋-Setn _ = refl
... | ≋-Level = refl
... | ≋-lvl _ = refl
... | ≋-∃ _ _ = refl
... | ≋-, _ _ = refl
... | ≋-proj₁ _ = refl
... | ≋-proj₂ _ = refl
... | ≋-≡ _ _ = refl
... | ≋-`refl = refl
... | ≋-subst _ _ _ = refl
... | ≋-`Unit = refl
... | ≋-`tt = refl
... | ≋-ℕ = refl
... | ≋-zero = refl
... | ≋-suc _ = refl
... | ≋-natrec _ _ _ _ = refl
... | ≋-False = refl
... | ≋-absurd _ _ = refl

-- Convertible terms have normal forms with the same head.
tag≈ : ∀ {n} {a b : Term n} (sa : SN a) (sb : SN b) → a ≈ b → tag (vnf sa) ≡ tag (vnf sb)
tag≈ sa sb eq = tag-~ (nf~ sa sb eq)

data NeuTag : Tag → Set where
  nvar : NeuTag tvar
  n·   : NeuTag t·
  np₁  : NeuTag tproj₁
  np₂  : NeuTag tproj₂
  nsub : NeuTag tsubst
  nrec : NeuTag tnatrec
  nabs : NeuTag tabsurd

ne-tag : ∀ {n} {e : Term n} (s : SNe e) → NeuTag (tag (vnfₑ s))
ne-tag ne-`               = nvar
ne-tag (ne-· _ _)         = n·
ne-tag (ne-proj₁ _)       = np₁
ne-tag (ne-proj₂ _)       = np₂
ne-tag (ne-subst _ _ _)   = nsub
ne-tag (ne-natrec _ _ _ _) = nrec
ne-tag (ne-absurd _ _)    = nabs

-- A contradiction, with the refutation checked against a known type.
noeq : ∀ {A : Set} → A → ¬ A → ⊥
noeq x f = f x

-- Steps ------------------------------------------------------------------------------------

step₁ : ∀ {s n} {a a' b : Tm s n} → a ⇒ a' → Dec (a' ≈ b) → Dec (a ≈ b)
step₁ r (yes p) = yes (≈-trans (↪→≈ (⇒→↪ r)) p)
step₁ r (no ¬p) = no λ q → ¬p (≈-trans (≈-sym (↪→≈ (⇒→↪ r))) q)

step₂ : ∀ {s n} {a b b' : Tm s n} → b ⇒ b' → Dec (a ≈ b') → Dec (a ≈ b)
step₂ r (yes p) = yes (≈-trans p (≈-sym (↪→≈ (⇒→↪ r))))
step₂ r (no ¬p) = no λ q → ¬p (≈-trans q (↪→≈ (⇒→↪ r)))

-- Levels: by the level normaliser.
convLvl : ∀ {n} {l l' : Lvl n} → SN l → SN l' → Dec (l ≈ l')
convLvl sl sl' with vnf sl ~? vnf sl'
... | yes p = yes (comp sl sl' p)
... | no ¬p = no λ q → ¬p (nf~ sl sl' q)

-- Components of ≋-equal terms.
private
  inj~-λ : ∀ {n} {A A' : Term n} {b b' : Term (suc n)} → `λ[x⦂ A ] b ≋ `λ[x⦂ A' ] b' → A ~ A' × b ~ b'
  inj~-λ (≋-λ p q) = ⟨ p , q ⟩
  inj~-∀ : ∀ {n} {A A' : Term n} {b b' : Term (suc n)} → ∀[x⦂ A ] b ≋ ∀[x⦂ A' ] b' → A ~ A' × b ~ b'
  inj~-∀ (≋-∀ p q) = ⟨ p , q ⟩
  inj~-∃ : ∀ {n} {A A' : Term n} {b b' : Term (suc n)} → ∃[x⦂ A ] b ≋ ∃[x⦂ A' ] b' → A ~ A' × b ~ b'
  inj~-∃ (≋-∃ p q) = ⟨ p , q ⟩
  inj~-, : ∀ {n} {a a' b b' : Term n} → (a `, b) ≋ (a' `, b') → a ~ a' × b ~ b'
  inj~-, (≋-, p q) = ⟨ p , q ⟩
  inj~-≡ : ∀ {n} {a a' b b' : Term n} → (a `≡ b) ≋ (a' `≡ b') → a ~ a' × b ~ b'
  inj~-≡ (≋-≡ p q) = ⟨ p , q ⟩
  inj~-Setn : ∀ {n} {l l' : Lvl n} → `Setn l ≋ `Setn l' → l ~ l'
  inj~-Setn (≋-Setn p) = p
  inj~-lvl : ∀ {n} {l l' : Lvl n} → `lvl l ≋ `lvl l' → l ~ l'
  inj~-lvl (≋-lvl p) = p
  inj~-suc : ∀ {n} {k k' : Term n} → `suc k ≋ `suc k' → k ~ k'
  inj~-suc (≋-suc p) = p
  inj~-· : ∀ {n} {a a' b b' : Term n} → (a · b) ≋ (a' · b') → a ~ a' × b ~ b'
  inj~-· (≋-· p q) = ⟨ p , q ⟩
  inj~-proj₁ : ∀ {n} {a a' : Term n} → `proj₁ a ≋ `proj₁ a' → a ~ a'
  inj~-proj₁ (≋-proj₁ p) = p
  inj~-proj₂ : ∀ {n} {a a' : Term n} → `proj₂ a ≋ `proj₂ a' → a ~ a'
  inj~-proj₂ (≋-proj₂ p) = p
  inj~-subst : ∀ {n} {t t' : Term (suc n)} {a a' b b' : Term n}
    → `subst t a b ≋ `subst t' a' b' → t ~ t' × a ~ a' × b ~ b'
  inj~-subst (≋-subst p q r) = ⟨ p , ⟨ q , r ⟩ ⟩
  inj~-natrec : ∀ {n} {P P' z z' s s' t t' : Term n}
    → `natrec P z s t ≋ `natrec P' z' s' t' → P ~ P' × z ~ z' × s ~ s' × t ~ t'
  inj~-natrec (≋-natrec p q r u) = ⟨ p , ⟨ q , ⟨ r , u ⟩ ⟩ ⟩
  inj~-absurd : ∀ {n} {P P' e e' : Term n} → `absurd P e ≋ `absurd P' e' → P ~ P' × e ~ e'
  inj~-absurd (≋-absurd p q) = ⟨ p , q ⟩
  var-inj : ∀ {n} {x y : Fin n} → ` x ~ ` y → x ≡ y
  var-inj p with ~→≋ p
  ... | ≋-` = refl

-- The algorithm ----------------------------------------------------------------------------

conv   : ∀ {n} {a b : Term n} → SN a → SN b → Dec (a ≈ b)
convNe : ∀ {n} {a b : Term n} → SNe a → SNe b → Dec (a ≈ b)

conv-lam : ∀ {n} {A : Term n} {b : Term (suc n)} {t : Term n} → SN A → SN b → SN t → Dec (`λ[x⦂ A ] b ≈ t)
conv-pi : ∀ {n} {A : Term n} {B : Term (suc n)} {t : Term n} → SN A → SN B → SN t → Dec (∀[x⦂ A ] B ≈ t)
conv-sig : ∀ {n} {A : Term n} {B : Term (suc n)} {t : Term n} → SN A → SN B → SN t → Dec (∃[x⦂ A ] B ≈ t)
conv-pair : ∀ {n} {a b : Term n} {t : Term n} → SN a → SN b → SN t → Dec ((a `, b) ≈ t)
conv-eq : ∀ {n} {a b : Term n} {t : Term n} → SN a → SN b → SN t → Dec ((a `≡ b) ≈ t)
conv-refl : ∀ {n}  {t : Term n} → SN t → Dec (`refl ≈ t)
conv-tt : ∀ {n}  {t : Term n} → SN t → Dec (`tt ≈ t)
conv-unit : ∀ {n}  {t : Term n} → SN t → Dec (`Unit ≈ t)
conv-level : ∀ {n}  {t : Term n} → SN t → Dec (`Level ≈ t)
conv-nat : ∀ {n}  {t : Term n} → SN t → Dec (`ℕ ≈ t)
conv-false : ∀ {n}  {t : Term n} → SN t → Dec (`False ≈ t)
conv-zero : ∀ {n}  {t : Term n} → SN t → Dec (`zero ≈ t)
conv-setw : ∀ {n} {m : ℕ} {t : Term n} → SN t → Dec (`Setω m ≈ t)
conv-setn : ∀ {n} {l : Lvl n} {t : Term n} → SN l → SN t → Dec (`Setn l ≈ t)
conv-lvl : ∀ {n} {l : Lvl n} {t : Term n} → SN l → SN t → Dec (`lvl l ≈ t)
conv-suc : ∀ {n} {k : Term n} {t : Term n} → SN k → SN t → Dec (`suc k ≈ t)
conv-ne : ∀ {n} {a b : Term n} → SNe a → SN b → Dec (a ≈ b)

conv (sn-⇒ r s) t = step₁ r (conv s t)
conv (sn-ne s) t = conv-ne s t
conv (sn-λ s1 s2) t = conv-lam s1 s2 t
conv (sn-∀ s1 s2) t = conv-pi s1 s2 t
conv (sn-∃ s1 s2) t = conv-sig s1 s2 t
conv (sn-, s1 s2) t = conv-pair s1 s2 t
conv (sn-≡ s1 s2) t = conv-eq s1 s2 t
conv sn-refl t = conv-refl t
conv sn-tt t = conv-tt t
conv sn-Unit t = conv-unit t
conv sn-Level t = conv-level t
conv sn-ℕ t = conv-nat t
conv sn-False t = conv-false t
conv sn-zero t = conv-zero t
conv (sn-Setω {m = m}) t = conv-setw {m = m} t
conv (sn-Setn s1) t = conv-setn s1 t
conv (sn-lvl s1) t = conv-lvl s1 t
conv (sn-suc s1) t = conv-suc s1 t

conv-lam s1 s2 (sn-⇒ r t) = step₂ r (conv-lam s1 s2 t)
conv-lam s1 s2 t@(sn-λ t1 t2) with conv s1 t1 | conv s2 t2
... | yes p₁ | yes p₂ = yes (≈-λ p₁ p₂)
... | no ¬p | _ = no λ q → ¬p (comp s1 t1 (proj₁ (inj~-λ (~→≋ (nf~ (sn-λ s1 s2) t q)))))
... | yes _ | no ¬p = no λ q → ¬p (comp s2 t2 (proj₂ (inj~-λ (~→≋ (nf~ (sn-λ s1 s2) t q)))))
conv-lam s1 s2 t@(sn-∀ t1 t2) = no λ q → noeq (tag≈ (sn-λ s1 s2) t q) (λ ())
conv-lam s1 s2 t@(sn-∃ t1 t2) = no λ q → noeq (tag≈ (sn-λ s1 s2) t q) (λ ())
conv-lam s1 s2 t@(sn-, t1 t2) = no λ q → noeq (tag≈ (sn-λ s1 s2) t q) (λ ())
conv-lam s1 s2 t@(sn-≡ t1 t2) = no λ q → noeq (tag≈ (sn-λ s1 s2) t q) (λ ())
conv-lam s1 s2 t@sn-refl = no λ q → noeq (tag≈ (sn-λ s1 s2) t q) (λ ())
conv-lam s1 s2 t@sn-tt = no λ q → noeq (tag≈ (sn-λ s1 s2) t q) (λ ())
conv-lam s1 s2 t@sn-Unit = no λ q → noeq (tag≈ (sn-λ s1 s2) t q) (λ ())
conv-lam s1 s2 t@sn-Level = no λ q → noeq (tag≈ (sn-λ s1 s2) t q) (λ ())
conv-lam s1 s2 t@sn-ℕ = no λ q → noeq (tag≈ (sn-λ s1 s2) t q) (λ ())
conv-lam s1 s2 t@sn-False = no λ q → noeq (tag≈ (sn-λ s1 s2) t q) (λ ())
conv-lam s1 s2 t@sn-zero = no λ q → noeq (tag≈ (sn-λ s1 s2) t q) (λ ())
conv-lam s1 s2 t@sn-Setω = no λ q → noeq (tag≈ (sn-λ s1 s2) t q) (λ ())
conv-lam s1 s2 t@(sn-Setn t1) = no λ q → noeq (tag≈ (sn-λ s1 s2) t q) (λ ())
conv-lam s1 s2 t@(sn-lvl t1) = no λ q → noeq (tag≈ (sn-λ s1 s2) t q) (λ ())
conv-lam s1 s2 t@(sn-suc t1) = no λ q → noeq (tag≈ (sn-λ s1 s2) t q) (λ ())
conv-lam s1 s2 (sn-ne t) = no λ q → noeq (subst NeuTag (sym (tag≈ (sn-λ s1 s2) (sn-ne t) q)) (ne-tag t)) (λ ())

conv-pi s1 s2 (sn-⇒ r t) = step₂ r (conv-pi s1 s2 t)
conv-pi s1 s2 t@(sn-λ t1 t2) = no λ q → noeq (tag≈ (sn-∀ s1 s2) t q) (λ ())
conv-pi s1 s2 t@(sn-∀ t1 t2) with conv s1 t1 | conv s2 t2
... | yes p₁ | yes p₂ = yes (≈-∀ p₁ p₂)
... | no ¬p | _ = no λ q → ¬p (comp s1 t1 (proj₁ (inj~-∀ (~→≋ (nf~ (sn-∀ s1 s2) t q)))))
... | yes _ | no ¬p = no λ q → ¬p (comp s2 t2 (proj₂ (inj~-∀ (~→≋ (nf~ (sn-∀ s1 s2) t q)))))
conv-pi s1 s2 t@(sn-∃ t1 t2) = no λ q → noeq (tag≈ (sn-∀ s1 s2) t q) (λ ())
conv-pi s1 s2 t@(sn-, t1 t2) = no λ q → noeq (tag≈ (sn-∀ s1 s2) t q) (λ ())
conv-pi s1 s2 t@(sn-≡ t1 t2) = no λ q → noeq (tag≈ (sn-∀ s1 s2) t q) (λ ())
conv-pi s1 s2 t@sn-refl = no λ q → noeq (tag≈ (sn-∀ s1 s2) t q) (λ ())
conv-pi s1 s2 t@sn-tt = no λ q → noeq (tag≈ (sn-∀ s1 s2) t q) (λ ())
conv-pi s1 s2 t@sn-Unit = no λ q → noeq (tag≈ (sn-∀ s1 s2) t q) (λ ())
conv-pi s1 s2 t@sn-Level = no λ q → noeq (tag≈ (sn-∀ s1 s2) t q) (λ ())
conv-pi s1 s2 t@sn-ℕ = no λ q → noeq (tag≈ (sn-∀ s1 s2) t q) (λ ())
conv-pi s1 s2 t@sn-False = no λ q → noeq (tag≈ (sn-∀ s1 s2) t q) (λ ())
conv-pi s1 s2 t@sn-zero = no λ q → noeq (tag≈ (sn-∀ s1 s2) t q) (λ ())
conv-pi s1 s2 t@sn-Setω = no λ q → noeq (tag≈ (sn-∀ s1 s2) t q) (λ ())
conv-pi s1 s2 t@(sn-Setn t1) = no λ q → noeq (tag≈ (sn-∀ s1 s2) t q) (λ ())
conv-pi s1 s2 t@(sn-lvl t1) = no λ q → noeq (tag≈ (sn-∀ s1 s2) t q) (λ ())
conv-pi s1 s2 t@(sn-suc t1) = no λ q → noeq (tag≈ (sn-∀ s1 s2) t q) (λ ())
conv-pi s1 s2 (sn-ne t) = no λ q → noeq (subst NeuTag (sym (tag≈ (sn-∀ s1 s2) (sn-ne t) q)) (ne-tag t)) (λ ())

conv-sig s1 s2 (sn-⇒ r t) = step₂ r (conv-sig s1 s2 t)
conv-sig s1 s2 t@(sn-λ t1 t2) = no λ q → noeq (tag≈ (sn-∃ s1 s2) t q) (λ ())
conv-sig s1 s2 t@(sn-∀ t1 t2) = no λ q → noeq (tag≈ (sn-∃ s1 s2) t q) (λ ())
conv-sig s1 s2 t@(sn-∃ t1 t2) with conv s1 t1 | conv s2 t2
... | yes p₁ | yes p₂ = yes (≈-∃ p₁ p₂)
... | no ¬p | _ = no λ q → ¬p (comp s1 t1 (proj₁ (inj~-∃ (~→≋ (nf~ (sn-∃ s1 s2) t q)))))
... | yes _ | no ¬p = no λ q → ¬p (comp s2 t2 (proj₂ (inj~-∃ (~→≋ (nf~ (sn-∃ s1 s2) t q)))))
conv-sig s1 s2 t@(sn-, t1 t2) = no λ q → noeq (tag≈ (sn-∃ s1 s2) t q) (λ ())
conv-sig s1 s2 t@(sn-≡ t1 t2) = no λ q → noeq (tag≈ (sn-∃ s1 s2) t q) (λ ())
conv-sig s1 s2 t@sn-refl = no λ q → noeq (tag≈ (sn-∃ s1 s2) t q) (λ ())
conv-sig s1 s2 t@sn-tt = no λ q → noeq (tag≈ (sn-∃ s1 s2) t q) (λ ())
conv-sig s1 s2 t@sn-Unit = no λ q → noeq (tag≈ (sn-∃ s1 s2) t q) (λ ())
conv-sig s1 s2 t@sn-Level = no λ q → noeq (tag≈ (sn-∃ s1 s2) t q) (λ ())
conv-sig s1 s2 t@sn-ℕ = no λ q → noeq (tag≈ (sn-∃ s1 s2) t q) (λ ())
conv-sig s1 s2 t@sn-False = no λ q → noeq (tag≈ (sn-∃ s1 s2) t q) (λ ())
conv-sig s1 s2 t@sn-zero = no λ q → noeq (tag≈ (sn-∃ s1 s2) t q) (λ ())
conv-sig s1 s2 t@sn-Setω = no λ q → noeq (tag≈ (sn-∃ s1 s2) t q) (λ ())
conv-sig s1 s2 t@(sn-Setn t1) = no λ q → noeq (tag≈ (sn-∃ s1 s2) t q) (λ ())
conv-sig s1 s2 t@(sn-lvl t1) = no λ q → noeq (tag≈ (sn-∃ s1 s2) t q) (λ ())
conv-sig s1 s2 t@(sn-suc t1) = no λ q → noeq (tag≈ (sn-∃ s1 s2) t q) (λ ())
conv-sig s1 s2 (sn-ne t) = no λ q → noeq (subst NeuTag (sym (tag≈ (sn-∃ s1 s2) (sn-ne t) q)) (ne-tag t)) (λ ())

conv-pair s1 s2 (sn-⇒ r t) = step₂ r (conv-pair s1 s2 t)
conv-pair s1 s2 t@(sn-λ t1 t2) = no λ q → noeq (tag≈ (sn-, s1 s2) t q) (λ ())
conv-pair s1 s2 t@(sn-∀ t1 t2) = no λ q → noeq (tag≈ (sn-, s1 s2) t q) (λ ())
conv-pair s1 s2 t@(sn-∃ t1 t2) = no λ q → noeq (tag≈ (sn-, s1 s2) t q) (λ ())
conv-pair s1 s2 t@(sn-, t1 t2) with conv s1 t1 | conv s2 t2
... | yes p₁ | yes p₂ = yes (≈-, p₁ p₂)
... | no ¬p | _ = no λ q → ¬p (comp s1 t1 (proj₁ (inj~-, (~→≋ (nf~ (sn-, s1 s2) t q)))))
... | yes _ | no ¬p = no λ q → ¬p (comp s2 t2 (proj₂ (inj~-, (~→≋ (nf~ (sn-, s1 s2) t q)))))
conv-pair s1 s2 t@(sn-≡ t1 t2) = no λ q → noeq (tag≈ (sn-, s1 s2) t q) (λ ())
conv-pair s1 s2 t@sn-refl = no λ q → noeq (tag≈ (sn-, s1 s2) t q) (λ ())
conv-pair s1 s2 t@sn-tt = no λ q → noeq (tag≈ (sn-, s1 s2) t q) (λ ())
conv-pair s1 s2 t@sn-Unit = no λ q → noeq (tag≈ (sn-, s1 s2) t q) (λ ())
conv-pair s1 s2 t@sn-Level = no λ q → noeq (tag≈ (sn-, s1 s2) t q) (λ ())
conv-pair s1 s2 t@sn-ℕ = no λ q → noeq (tag≈ (sn-, s1 s2) t q) (λ ())
conv-pair s1 s2 t@sn-False = no λ q → noeq (tag≈ (sn-, s1 s2) t q) (λ ())
conv-pair s1 s2 t@sn-zero = no λ q → noeq (tag≈ (sn-, s1 s2) t q) (λ ())
conv-pair s1 s2 t@sn-Setω = no λ q → noeq (tag≈ (sn-, s1 s2) t q) (λ ())
conv-pair s1 s2 t@(sn-Setn t1) = no λ q → noeq (tag≈ (sn-, s1 s2) t q) (λ ())
conv-pair s1 s2 t@(sn-lvl t1) = no λ q → noeq (tag≈ (sn-, s1 s2) t q) (λ ())
conv-pair s1 s2 t@(sn-suc t1) = no λ q → noeq (tag≈ (sn-, s1 s2) t q) (λ ())
conv-pair s1 s2 (sn-ne t) = no λ q → noeq (subst NeuTag (sym (tag≈ (sn-, s1 s2) (sn-ne t) q)) (ne-tag t)) (λ ())

conv-eq s1 s2 (sn-⇒ r t) = step₂ r (conv-eq s1 s2 t)
conv-eq s1 s2 t@(sn-λ t1 t2) = no λ q → noeq (tag≈ (sn-≡ s1 s2) t q) (λ ())
conv-eq s1 s2 t@(sn-∀ t1 t2) = no λ q → noeq (tag≈ (sn-≡ s1 s2) t q) (λ ())
conv-eq s1 s2 t@(sn-∃ t1 t2) = no λ q → noeq (tag≈ (sn-≡ s1 s2) t q) (λ ())
conv-eq s1 s2 t@(sn-, t1 t2) = no λ q → noeq (tag≈ (sn-≡ s1 s2) t q) (λ ())
conv-eq s1 s2 t@(sn-≡ t1 t2) with conv s1 t1 | conv s2 t2
... | yes p₁ | yes p₂ = yes (≈-≡ p₁ p₂)
... | no ¬p | _ = no λ q → ¬p (comp s1 t1 (proj₁ (inj~-≡ (~→≋ (nf~ (sn-≡ s1 s2) t q)))))
... | yes _ | no ¬p = no λ q → ¬p (comp s2 t2 (proj₂ (inj~-≡ (~→≋ (nf~ (sn-≡ s1 s2) t q)))))
conv-eq s1 s2 t@sn-refl = no λ q → noeq (tag≈ (sn-≡ s1 s2) t q) (λ ())
conv-eq s1 s2 t@sn-tt = no λ q → noeq (tag≈ (sn-≡ s1 s2) t q) (λ ())
conv-eq s1 s2 t@sn-Unit = no λ q → noeq (tag≈ (sn-≡ s1 s2) t q) (λ ())
conv-eq s1 s2 t@sn-Level = no λ q → noeq (tag≈ (sn-≡ s1 s2) t q) (λ ())
conv-eq s1 s2 t@sn-ℕ = no λ q → noeq (tag≈ (sn-≡ s1 s2) t q) (λ ())
conv-eq s1 s2 t@sn-False = no λ q → noeq (tag≈ (sn-≡ s1 s2) t q) (λ ())
conv-eq s1 s2 t@sn-zero = no λ q → noeq (tag≈ (sn-≡ s1 s2) t q) (λ ())
conv-eq s1 s2 t@sn-Setω = no λ q → noeq (tag≈ (sn-≡ s1 s2) t q) (λ ())
conv-eq s1 s2 t@(sn-Setn t1) = no λ q → noeq (tag≈ (sn-≡ s1 s2) t q) (λ ())
conv-eq s1 s2 t@(sn-lvl t1) = no λ q → noeq (tag≈ (sn-≡ s1 s2) t q) (λ ())
conv-eq s1 s2 t@(sn-suc t1) = no λ q → noeq (tag≈ (sn-≡ s1 s2) t q) (λ ())
conv-eq s1 s2 (sn-ne t) = no λ q → noeq (subst NeuTag (sym (tag≈ (sn-≡ s1 s2) (sn-ne t) q)) (ne-tag t)) (λ ())

conv-refl (sn-⇒ r t) = step₂ r (conv-refl t)
conv-refl t@(sn-λ t1 t2) = no λ q → noeq (tag≈ sn-refl t q) (λ ())
conv-refl t@(sn-∀ t1 t2) = no λ q → noeq (tag≈ sn-refl t q) (λ ())
conv-refl t@(sn-∃ t1 t2) = no λ q → noeq (tag≈ sn-refl t q) (λ ())
conv-refl t@(sn-, t1 t2) = no λ q → noeq (tag≈ sn-refl t q) (λ ())
conv-refl t@(sn-≡ t1 t2) = no λ q → noeq (tag≈ sn-refl t q) (λ ())
conv-refl sn-refl = yes ≈-refl
conv-refl t@sn-tt = no λ q → noeq (tag≈ sn-refl t q) (λ ())
conv-refl t@sn-Unit = no λ q → noeq (tag≈ sn-refl t q) (λ ())
conv-refl t@sn-Level = no λ q → noeq (tag≈ sn-refl t q) (λ ())
conv-refl t@sn-ℕ = no λ q → noeq (tag≈ sn-refl t q) (λ ())
conv-refl t@sn-False = no λ q → noeq (tag≈ sn-refl t q) (λ ())
conv-refl t@sn-zero = no λ q → noeq (tag≈ sn-refl t q) (λ ())
conv-refl t@sn-Setω = no λ q → noeq (tag≈ sn-refl t q) (λ ())
conv-refl t@(sn-Setn t1) = no λ q → noeq (tag≈ sn-refl t q) (λ ())
conv-refl t@(sn-lvl t1) = no λ q → noeq (tag≈ sn-refl t q) (λ ())
conv-refl t@(sn-suc t1) = no λ q → noeq (tag≈ sn-refl t q) (λ ())
conv-refl (sn-ne t) = no λ q → noeq (subst NeuTag (sym (tag≈ sn-refl (sn-ne t) q)) (ne-tag t)) (λ ())

conv-tt (sn-⇒ r t) = step₂ r (conv-tt t)
conv-tt t@(sn-λ t1 t2) = no λ q → noeq (tag≈ sn-tt t q) (λ ())
conv-tt t@(sn-∀ t1 t2) = no λ q → noeq (tag≈ sn-tt t q) (λ ())
conv-tt t@(sn-∃ t1 t2) = no λ q → noeq (tag≈ sn-tt t q) (λ ())
conv-tt t@(sn-, t1 t2) = no λ q → noeq (tag≈ sn-tt t q) (λ ())
conv-tt t@(sn-≡ t1 t2) = no λ q → noeq (tag≈ sn-tt t q) (λ ())
conv-tt t@sn-refl = no λ q → noeq (tag≈ sn-tt t q) (λ ())
conv-tt sn-tt = yes ≈-refl
conv-tt t@sn-Unit = no λ q → noeq (tag≈ sn-tt t q) (λ ())
conv-tt t@sn-Level = no λ q → noeq (tag≈ sn-tt t q) (λ ())
conv-tt t@sn-ℕ = no λ q → noeq (tag≈ sn-tt t q) (λ ())
conv-tt t@sn-False = no λ q → noeq (tag≈ sn-tt t q) (λ ())
conv-tt t@sn-zero = no λ q → noeq (tag≈ sn-tt t q) (λ ())
conv-tt t@sn-Setω = no λ q → noeq (tag≈ sn-tt t q) (λ ())
conv-tt t@(sn-Setn t1) = no λ q → noeq (tag≈ sn-tt t q) (λ ())
conv-tt t@(sn-lvl t1) = no λ q → noeq (tag≈ sn-tt t q) (λ ())
conv-tt t@(sn-suc t1) = no λ q → noeq (tag≈ sn-tt t q) (λ ())
conv-tt (sn-ne t) = no λ q → noeq (subst NeuTag (sym (tag≈ sn-tt (sn-ne t) q)) (ne-tag t)) (λ ())

conv-unit (sn-⇒ r t) = step₂ r (conv-unit t)
conv-unit t@(sn-λ t1 t2) = no λ q → noeq (tag≈ sn-Unit t q) (λ ())
conv-unit t@(sn-∀ t1 t2) = no λ q → noeq (tag≈ sn-Unit t q) (λ ())
conv-unit t@(sn-∃ t1 t2) = no λ q → noeq (tag≈ sn-Unit t q) (λ ())
conv-unit t@(sn-, t1 t2) = no λ q → noeq (tag≈ sn-Unit t q) (λ ())
conv-unit t@(sn-≡ t1 t2) = no λ q → noeq (tag≈ sn-Unit t q) (λ ())
conv-unit t@sn-refl = no λ q → noeq (tag≈ sn-Unit t q) (λ ())
conv-unit t@sn-tt = no λ q → noeq (tag≈ sn-Unit t q) (λ ())
conv-unit sn-Unit = yes ≈-refl
conv-unit t@sn-Level = no λ q → noeq (tag≈ sn-Unit t q) (λ ())
conv-unit t@sn-ℕ = no λ q → noeq (tag≈ sn-Unit t q) (λ ())
conv-unit t@sn-False = no λ q → noeq (tag≈ sn-Unit t q) (λ ())
conv-unit t@sn-zero = no λ q → noeq (tag≈ sn-Unit t q) (λ ())
conv-unit t@sn-Setω = no λ q → noeq (tag≈ sn-Unit t q) (λ ())
conv-unit t@(sn-Setn t1) = no λ q → noeq (tag≈ sn-Unit t q) (λ ())
conv-unit t@(sn-lvl t1) = no λ q → noeq (tag≈ sn-Unit t q) (λ ())
conv-unit t@(sn-suc t1) = no λ q → noeq (tag≈ sn-Unit t q) (λ ())
conv-unit (sn-ne t) = no λ q → noeq (subst NeuTag (sym (tag≈ sn-Unit (sn-ne t) q)) (ne-tag t)) (λ ())

conv-level (sn-⇒ r t) = step₂ r (conv-level t)
conv-level t@(sn-λ t1 t2) = no λ q → noeq (tag≈ sn-Level t q) (λ ())
conv-level t@(sn-∀ t1 t2) = no λ q → noeq (tag≈ sn-Level t q) (λ ())
conv-level t@(sn-∃ t1 t2) = no λ q → noeq (tag≈ sn-Level t q) (λ ())
conv-level t@(sn-, t1 t2) = no λ q → noeq (tag≈ sn-Level t q) (λ ())
conv-level t@(sn-≡ t1 t2) = no λ q → noeq (tag≈ sn-Level t q) (λ ())
conv-level t@sn-refl = no λ q → noeq (tag≈ sn-Level t q) (λ ())
conv-level t@sn-tt = no λ q → noeq (tag≈ sn-Level t q) (λ ())
conv-level t@sn-Unit = no λ q → noeq (tag≈ sn-Level t q) (λ ())
conv-level sn-Level = yes ≈-refl
conv-level t@sn-ℕ = no λ q → noeq (tag≈ sn-Level t q) (λ ())
conv-level t@sn-False = no λ q → noeq (tag≈ sn-Level t q) (λ ())
conv-level t@sn-zero = no λ q → noeq (tag≈ sn-Level t q) (λ ())
conv-level t@sn-Setω = no λ q → noeq (tag≈ sn-Level t q) (λ ())
conv-level t@(sn-Setn t1) = no λ q → noeq (tag≈ sn-Level t q) (λ ())
conv-level t@(sn-lvl t1) = no λ q → noeq (tag≈ sn-Level t q) (λ ())
conv-level t@(sn-suc t1) = no λ q → noeq (tag≈ sn-Level t q) (λ ())
conv-level (sn-ne t) = no λ q → noeq (subst NeuTag (sym (tag≈ sn-Level (sn-ne t) q)) (ne-tag t)) (λ ())

conv-nat (sn-⇒ r t) = step₂ r (conv-nat t)
conv-nat t@(sn-λ t1 t2) = no λ q → noeq (tag≈ sn-ℕ t q) (λ ())
conv-nat t@(sn-∀ t1 t2) = no λ q → noeq (tag≈ sn-ℕ t q) (λ ())
conv-nat t@(sn-∃ t1 t2) = no λ q → noeq (tag≈ sn-ℕ t q) (λ ())
conv-nat t@(sn-, t1 t2) = no λ q → noeq (tag≈ sn-ℕ t q) (λ ())
conv-nat t@(sn-≡ t1 t2) = no λ q → noeq (tag≈ sn-ℕ t q) (λ ())
conv-nat t@sn-refl = no λ q → noeq (tag≈ sn-ℕ t q) (λ ())
conv-nat t@sn-tt = no λ q → noeq (tag≈ sn-ℕ t q) (λ ())
conv-nat t@sn-Unit = no λ q → noeq (tag≈ sn-ℕ t q) (λ ())
conv-nat t@sn-Level = no λ q → noeq (tag≈ sn-ℕ t q) (λ ())
conv-nat sn-ℕ = yes ≈-refl
conv-nat t@sn-False = no λ q → noeq (tag≈ sn-ℕ t q) (λ ())
conv-nat t@sn-zero = no λ q → noeq (tag≈ sn-ℕ t q) (λ ())
conv-nat t@sn-Setω = no λ q → noeq (tag≈ sn-ℕ t q) (λ ())
conv-nat t@(sn-Setn t1) = no λ q → noeq (tag≈ sn-ℕ t q) (λ ())
conv-nat t@(sn-lvl t1) = no λ q → noeq (tag≈ sn-ℕ t q) (λ ())
conv-nat t@(sn-suc t1) = no λ q → noeq (tag≈ sn-ℕ t q) (λ ())
conv-nat (sn-ne t) = no λ q → noeq (subst NeuTag (sym (tag≈ sn-ℕ (sn-ne t) q)) (ne-tag t)) (λ ())

conv-false (sn-⇒ r t) = step₂ r (conv-false t)
conv-false t@(sn-λ t1 t2) = no λ q → noeq (tag≈ sn-False t q) (λ ())
conv-false t@(sn-∀ t1 t2) = no λ q → noeq (tag≈ sn-False t q) (λ ())
conv-false t@(sn-∃ t1 t2) = no λ q → noeq (tag≈ sn-False t q) (λ ())
conv-false t@(sn-, t1 t2) = no λ q → noeq (tag≈ sn-False t q) (λ ())
conv-false t@(sn-≡ t1 t2) = no λ q → noeq (tag≈ sn-False t q) (λ ())
conv-false t@sn-refl = no λ q → noeq (tag≈ sn-False t q) (λ ())
conv-false t@sn-tt = no λ q → noeq (tag≈ sn-False t q) (λ ())
conv-false t@sn-Unit = no λ q → noeq (tag≈ sn-False t q) (λ ())
conv-false t@sn-Level = no λ q → noeq (tag≈ sn-False t q) (λ ())
conv-false t@sn-ℕ = no λ q → noeq (tag≈ sn-False t q) (λ ())
conv-false sn-False = yes ≈-refl
conv-false t@sn-zero = no λ q → noeq (tag≈ sn-False t q) (λ ())
conv-false t@sn-Setω = no λ q → noeq (tag≈ sn-False t q) (λ ())
conv-false t@(sn-Setn t1) = no λ q → noeq (tag≈ sn-False t q) (λ ())
conv-false t@(sn-lvl t1) = no λ q → noeq (tag≈ sn-False t q) (λ ())
conv-false t@(sn-suc t1) = no λ q → noeq (tag≈ sn-False t q) (λ ())
conv-false (sn-ne t) = no λ q → noeq (subst NeuTag (sym (tag≈ sn-False (sn-ne t) q)) (ne-tag t)) (λ ())

conv-zero (sn-⇒ r t) = step₂ r (conv-zero t)
conv-zero t@(sn-λ t1 t2) = no λ q → noeq (tag≈ sn-zero t q) (λ ())
conv-zero t@(sn-∀ t1 t2) = no λ q → noeq (tag≈ sn-zero t q) (λ ())
conv-zero t@(sn-∃ t1 t2) = no λ q → noeq (tag≈ sn-zero t q) (λ ())
conv-zero t@(sn-, t1 t2) = no λ q → noeq (tag≈ sn-zero t q) (λ ())
conv-zero t@(sn-≡ t1 t2) = no λ q → noeq (tag≈ sn-zero t q) (λ ())
conv-zero t@sn-refl = no λ q → noeq (tag≈ sn-zero t q) (λ ())
conv-zero t@sn-tt = no λ q → noeq (tag≈ sn-zero t q) (λ ())
conv-zero t@sn-Unit = no λ q → noeq (tag≈ sn-zero t q) (λ ())
conv-zero t@sn-Level = no λ q → noeq (tag≈ sn-zero t q) (λ ())
conv-zero t@sn-ℕ = no λ q → noeq (tag≈ sn-zero t q) (λ ())
conv-zero t@sn-False = no λ q → noeq (tag≈ sn-zero t q) (λ ())
conv-zero sn-zero = yes ≈-refl
conv-zero t@sn-Setω = no λ q → noeq (tag≈ sn-zero t q) (λ ())
conv-zero t@(sn-Setn t1) = no λ q → noeq (tag≈ sn-zero t q) (λ ())
conv-zero t@(sn-lvl t1) = no λ q → noeq (tag≈ sn-zero t q) (λ ())
conv-zero t@(sn-suc t1) = no λ q → noeq (tag≈ sn-zero t q) (λ ())
conv-zero (sn-ne t) = no λ q → noeq (subst NeuTag (sym (tag≈ sn-zero (sn-ne t) q)) (ne-tag t)) (λ ())

conv-setw {m = m} (sn-⇒ r t) = step₂ r (conv-setw {m = m} t)
conv-setw {m = m} t@(sn-λ t1 t2) = no λ q → noeq (tag≈ (sn-Setω {m = m}) t q) (λ ())
conv-setw {m = m} t@(sn-∀ t1 t2) = no λ q → noeq (tag≈ (sn-Setω {m = m}) t q) (λ ())
conv-setw {m = m} t@(sn-∃ t1 t2) = no λ q → noeq (tag≈ (sn-Setω {m = m}) t q) (λ ())
conv-setw {m = m} t@(sn-, t1 t2) = no λ q → noeq (tag≈ (sn-Setω {m = m}) t q) (λ ())
conv-setw {m = m} t@(sn-≡ t1 t2) = no λ q → noeq (tag≈ (sn-Setω {m = m}) t q) (λ ())
conv-setw {m = m} t@sn-refl = no λ q → noeq (tag≈ (sn-Setω {m = m}) t q) (λ ())
conv-setw {m = m} t@sn-tt = no λ q → noeq (tag≈ (sn-Setω {m = m}) t q) (λ ())
conv-setw {m = m} t@sn-Unit = no λ q → noeq (tag≈ (sn-Setω {m = m}) t q) (λ ())
conv-setw {m = m} t@sn-Level = no λ q → noeq (tag≈ (sn-Setω {m = m}) t q) (λ ())
conv-setw {m = m} t@sn-ℕ = no λ q → noeq (tag≈ (sn-Setω {m = m}) t q) (λ ())
conv-setw {m = m} t@sn-False = no λ q → noeq (tag≈ (sn-Setω {m = m}) t q) (λ ())
conv-setw {m = m} t@sn-zero = no λ q → noeq (tag≈ (sn-Setω {m = m}) t q) (λ ())
conv-setw {m = m} (sn-Setω {m = m'}) with m ℕP.≟ m'
... | yes refl = yes ≈-refl
... | no m≢m' = no λ q → m≢m' (~-Setω-inj (nf~ (sn-Setω {m = m}) (sn-Setω {m = m'}) q))
conv-setw {m = m} t@(sn-Setn t1) = no λ q → noeq (tag≈ (sn-Setω {m = m}) t q) (λ ())
conv-setw {m = m} t@(sn-lvl t1) = no λ q → noeq (tag≈ (sn-Setω {m = m}) t q) (λ ())
conv-setw {m = m} t@(sn-suc t1) = no λ q → noeq (tag≈ (sn-Setω {m = m}) t q) (λ ())
conv-setw {m = m} (sn-ne t) = no λ q → noeq (subst NeuTag (sym (tag≈ (sn-Setω {m = m}) (sn-ne t) q)) (ne-tag t)) (λ ())

conv-setn s1 (sn-⇒ r t) = step₂ r (conv-setn s1 t)
conv-setn s1 t@(sn-λ t1 t2) = no λ q → noeq (tag≈ (sn-Setn s1) t q) (λ ())
conv-setn s1 t@(sn-∀ t1 t2) = no λ q → noeq (tag≈ (sn-Setn s1) t q) (λ ())
conv-setn s1 t@(sn-∃ t1 t2) = no λ q → noeq (tag≈ (sn-Setn s1) t q) (λ ())
conv-setn s1 t@(sn-, t1 t2) = no λ q → noeq (tag≈ (sn-Setn s1) t q) (λ ())
conv-setn s1 t@(sn-≡ t1 t2) = no λ q → noeq (tag≈ (sn-Setn s1) t q) (λ ())
conv-setn s1 t@sn-refl = no λ q → noeq (tag≈ (sn-Setn s1) t q) (λ ())
conv-setn s1 t@sn-tt = no λ q → noeq (tag≈ (sn-Setn s1) t q) (λ ())
conv-setn s1 t@sn-Unit = no λ q → noeq (tag≈ (sn-Setn s1) t q) (λ ())
conv-setn s1 t@sn-Level = no λ q → noeq (tag≈ (sn-Setn s1) t q) (λ ())
conv-setn s1 t@sn-ℕ = no λ q → noeq (tag≈ (sn-Setn s1) t q) (λ ())
conv-setn s1 t@sn-False = no λ q → noeq (tag≈ (sn-Setn s1) t q) (λ ())
conv-setn s1 t@sn-zero = no λ q → noeq (tag≈ (sn-Setn s1) t q) (λ ())
conv-setn s1 t@sn-Setω = no λ q → noeq (tag≈ (sn-Setn s1) t q) (λ ())
conv-setn s1 t@(sn-Setn t1) with convLvl s1 t1
... | yes p₁ = yes (≈-Setn p₁)
... | no ¬p = no λ q → ¬p (comp s1 t1 (inj~-Setn (~→≋ (nf~ (sn-Setn s1) t q))))
conv-setn s1 t@(sn-lvl t1) = no λ q → noeq (tag≈ (sn-Setn s1) t q) (λ ())
conv-setn s1 t@(sn-suc t1) = no λ q → noeq (tag≈ (sn-Setn s1) t q) (λ ())
conv-setn s1 (sn-ne t) = no λ q → noeq (subst NeuTag (sym (tag≈ (sn-Setn s1) (sn-ne t) q)) (ne-tag t)) (λ ())

conv-lvl s1 (sn-⇒ r t) = step₂ r (conv-lvl s1 t)
conv-lvl s1 t@(sn-λ t1 t2) = no λ q → noeq (tag≈ (sn-lvl s1) t q) (λ ())
conv-lvl s1 t@(sn-∀ t1 t2) = no λ q → noeq (tag≈ (sn-lvl s1) t q) (λ ())
conv-lvl s1 t@(sn-∃ t1 t2) = no λ q → noeq (tag≈ (sn-lvl s1) t q) (λ ())
conv-lvl s1 t@(sn-, t1 t2) = no λ q → noeq (tag≈ (sn-lvl s1) t q) (λ ())
conv-lvl s1 t@(sn-≡ t1 t2) = no λ q → noeq (tag≈ (sn-lvl s1) t q) (λ ())
conv-lvl s1 t@sn-refl = no λ q → noeq (tag≈ (sn-lvl s1) t q) (λ ())
conv-lvl s1 t@sn-tt = no λ q → noeq (tag≈ (sn-lvl s1) t q) (λ ())
conv-lvl s1 t@sn-Unit = no λ q → noeq (tag≈ (sn-lvl s1) t q) (λ ())
conv-lvl s1 t@sn-Level = no λ q → noeq (tag≈ (sn-lvl s1) t q) (λ ())
conv-lvl s1 t@sn-ℕ = no λ q → noeq (tag≈ (sn-lvl s1) t q) (λ ())
conv-lvl s1 t@sn-False = no λ q → noeq (tag≈ (sn-lvl s1) t q) (λ ())
conv-lvl s1 t@sn-zero = no λ q → noeq (tag≈ (sn-lvl s1) t q) (λ ())
conv-lvl s1 t@sn-Setω = no λ q → noeq (tag≈ (sn-lvl s1) t q) (λ ())
conv-lvl s1 t@(sn-Setn t1) = no λ q → noeq (tag≈ (sn-lvl s1) t q) (λ ())
conv-lvl s1 t@(sn-lvl t1) with convLvl s1 t1
... | yes p₁ = yes (≈-lvl p₁)
... | no ¬p = no λ q → ¬p (comp s1 t1 (inj~-lvl (~→≋ (nf~ (sn-lvl s1) t q))))
conv-lvl s1 t@(sn-suc t1) = no λ q → noeq (tag≈ (sn-lvl s1) t q) (λ ())
conv-lvl s1 (sn-ne t) = no λ q → noeq (subst NeuTag (sym (tag≈ (sn-lvl s1) (sn-ne t) q)) (ne-tag t)) (λ ())

conv-suc s1 (sn-⇒ r t) = step₂ r (conv-suc s1 t)
conv-suc s1 t@(sn-λ t1 t2) = no λ q → noeq (tag≈ (sn-suc s1) t q) (λ ())
conv-suc s1 t@(sn-∀ t1 t2) = no λ q → noeq (tag≈ (sn-suc s1) t q) (λ ())
conv-suc s1 t@(sn-∃ t1 t2) = no λ q → noeq (tag≈ (sn-suc s1) t q) (λ ())
conv-suc s1 t@(sn-, t1 t2) = no λ q → noeq (tag≈ (sn-suc s1) t q) (λ ())
conv-suc s1 t@(sn-≡ t1 t2) = no λ q → noeq (tag≈ (sn-suc s1) t q) (λ ())
conv-suc s1 t@sn-refl = no λ q → noeq (tag≈ (sn-suc s1) t q) (λ ())
conv-suc s1 t@sn-tt = no λ q → noeq (tag≈ (sn-suc s1) t q) (λ ())
conv-suc s1 t@sn-Unit = no λ q → noeq (tag≈ (sn-suc s1) t q) (λ ())
conv-suc s1 t@sn-Level = no λ q → noeq (tag≈ (sn-suc s1) t q) (λ ())
conv-suc s1 t@sn-ℕ = no λ q → noeq (tag≈ (sn-suc s1) t q) (λ ())
conv-suc s1 t@sn-False = no λ q → noeq (tag≈ (sn-suc s1) t q) (λ ())
conv-suc s1 t@sn-zero = no λ q → noeq (tag≈ (sn-suc s1) t q) (λ ())
conv-suc s1 t@sn-Setω = no λ q → noeq (tag≈ (sn-suc s1) t q) (λ ())
conv-suc s1 t@(sn-Setn t1) = no λ q → noeq (tag≈ (sn-suc s1) t q) (λ ())
conv-suc s1 t@(sn-lvl t1) = no λ q → noeq (tag≈ (sn-suc s1) t q) (λ ())
conv-suc s1 t@(sn-suc t1) with conv s1 t1
... | yes p₁ = yes (≈-suc p₁)
... | no ¬p = no λ q → ¬p (comp s1 t1 (inj~-suc (~→≋ (nf~ (sn-suc s1) t q))))
conv-suc s1 (sn-ne t) = no λ q → noeq (subst NeuTag (sym (tag≈ (sn-suc s1) (sn-ne t) q)) (ne-tag t)) (λ ())

conv-ne s (sn-⇒ r t) = step₂ r (conv-ne s t)
conv-ne s (sn-ne t) = convNe s t
conv-ne s t@(sn-λ t1 t2) = no λ q → noeq (subst NeuTag (tag≈ (sn-ne s) t q) (ne-tag s)) (λ ())
conv-ne s t@(sn-∀ t1 t2) = no λ q → noeq (subst NeuTag (tag≈ (sn-ne s) t q) (ne-tag s)) (λ ())
conv-ne s t@(sn-∃ t1 t2) = no λ q → noeq (subst NeuTag (tag≈ (sn-ne s) t q) (ne-tag s)) (λ ())
conv-ne s t@(sn-, t1 t2) = no λ q → noeq (subst NeuTag (tag≈ (sn-ne s) t q) (ne-tag s)) (λ ())
conv-ne s t@(sn-≡ t1 t2) = no λ q → noeq (subst NeuTag (tag≈ (sn-ne s) t q) (ne-tag s)) (λ ())
conv-ne s t@sn-refl = no λ q → noeq (subst NeuTag (tag≈ (sn-ne s) t q) (ne-tag s)) (λ ())
conv-ne s t@sn-tt = no λ q → noeq (subst NeuTag (tag≈ (sn-ne s) t q) (ne-tag s)) (λ ())
conv-ne s t@sn-Unit = no λ q → noeq (subst NeuTag (tag≈ (sn-ne s) t q) (ne-tag s)) (λ ())
conv-ne s t@sn-Level = no λ q → noeq (subst NeuTag (tag≈ (sn-ne s) t q) (ne-tag s)) (λ ())
conv-ne s t@sn-ℕ = no λ q → noeq (subst NeuTag (tag≈ (sn-ne s) t q) (ne-tag s)) (λ ())
conv-ne s t@sn-False = no λ q → noeq (subst NeuTag (tag≈ (sn-ne s) t q) (ne-tag s)) (λ ())
conv-ne s t@sn-zero = no λ q → noeq (subst NeuTag (tag≈ (sn-ne s) t q) (ne-tag s)) (λ ())
conv-ne s t@sn-Setω = no λ q → noeq (subst NeuTag (tag≈ (sn-ne s) t q) (ne-tag s)) (λ ())
conv-ne s t@(sn-Setn t1) = no λ q → noeq (subst NeuTag (tag≈ (sn-ne s) t q) (ne-tag s)) (λ ())
conv-ne s t@(sn-lvl t1) = no λ q → noeq (subst NeuTag (tag≈ (sn-ne s) t q) (ne-tag s)) (λ ())
conv-ne s t@(sn-suc t1) = no λ q → noeq (subst NeuTag (tag≈ (sn-ne s) t q) (ne-tag s)) (λ ())

convNe (ne-` {x = x}) (ne-` {x = y}) with x FinP.≟ y
... | yes refl = yes ≈-refl
... | no x≢y = no λ q → x≢y (var-inj (nf~ₑ (ne-` {x = x}) (ne-` {x = y}) q))
convNe s@ne-` t@(ne-· t1 t2) = no λ q → noeq (tag≈ (sn-ne s) (sn-ne t) q) (λ ())
convNe s@ne-` t@(ne-proj₁ t1) = no λ q → noeq (tag≈ (sn-ne s) (sn-ne t) q) (λ ())
convNe s@ne-` t@(ne-proj₂ t1) = no λ q → noeq (tag≈ (sn-ne s) (sn-ne t) q) (λ ())
convNe s@ne-` t@(ne-subst t1 t2 t3) = no λ q → noeq (tag≈ (sn-ne s) (sn-ne t) q) (λ ())
convNe s@ne-` t@(ne-natrec t1 t2 t3 t4) = no λ q → noeq (tag≈ (sn-ne s) (sn-ne t) q) (λ ())
convNe s@ne-` t@(ne-absurd t1 t2) = no λ q → noeq (tag≈ (sn-ne s) (sn-ne t) q) (λ ())
convNe s@(ne-· s1 s2) t@ne-` = no λ q → noeq (tag≈ (sn-ne s) (sn-ne t) q) (λ ())
convNe s@(ne-· s1 s2) t@(ne-· t1 t2) with convNe s1 t1 | conv s2 t2
... | yes p1 | yes p2 = yes (≈-· p1 p2)
... | no ¬p | _ = no λ q → ¬p (compₑ s1 t1 (proj₁ (inj~-· (~→≋ (nf~ₑ s t q)))))
... | yes _ | no ¬p = no λ q → ¬p (comp s2 t2 (proj₂ (inj~-· (~→≋ (nf~ₑ s t q)))))
convNe s@(ne-· s1 s2) t@(ne-proj₁ t1) = no λ q → noeq (tag≈ (sn-ne s) (sn-ne t) q) (λ ())
convNe s@(ne-· s1 s2) t@(ne-proj₂ t1) = no λ q → noeq (tag≈ (sn-ne s) (sn-ne t) q) (λ ())
convNe s@(ne-· s1 s2) t@(ne-subst t1 t2 t3) = no λ q → noeq (tag≈ (sn-ne s) (sn-ne t) q) (λ ())
convNe s@(ne-· s1 s2) t@(ne-natrec t1 t2 t3 t4) = no λ q → noeq (tag≈ (sn-ne s) (sn-ne t) q) (λ ())
convNe s@(ne-· s1 s2) t@(ne-absurd t1 t2) = no λ q → noeq (tag≈ (sn-ne s) (sn-ne t) q) (λ ())
convNe s@(ne-proj₁ s1) t@ne-` = no λ q → noeq (tag≈ (sn-ne s) (sn-ne t) q) (λ ())
convNe s@(ne-proj₁ s1) t@(ne-· t1 t2) = no λ q → noeq (tag≈ (sn-ne s) (sn-ne t) q) (λ ())
convNe s@(ne-proj₁ s1) t@(ne-proj₁ t1) with convNe s1 t1
... | yes p1 = yes (≈-proj₁ p1)
... | no ¬p = no λ q → ¬p (compₑ s1 t1 (inj~-proj₁ (~→≋ (nf~ₑ s t q))))
convNe s@(ne-proj₁ s1) t@(ne-proj₂ t1) = no λ q → noeq (tag≈ (sn-ne s) (sn-ne t) q) (λ ())
convNe s@(ne-proj₁ s1) t@(ne-subst t1 t2 t3) = no λ q → noeq (tag≈ (sn-ne s) (sn-ne t) q) (λ ())
convNe s@(ne-proj₁ s1) t@(ne-natrec t1 t2 t3 t4) = no λ q → noeq (tag≈ (sn-ne s) (sn-ne t) q) (λ ())
convNe s@(ne-proj₁ s1) t@(ne-absurd t1 t2) = no λ q → noeq (tag≈ (sn-ne s) (sn-ne t) q) (λ ())
convNe s@(ne-proj₂ s1) t@ne-` = no λ q → noeq (tag≈ (sn-ne s) (sn-ne t) q) (λ ())
convNe s@(ne-proj₂ s1) t@(ne-· t1 t2) = no λ q → noeq (tag≈ (sn-ne s) (sn-ne t) q) (λ ())
convNe s@(ne-proj₂ s1) t@(ne-proj₁ t1) = no λ q → noeq (tag≈ (sn-ne s) (sn-ne t) q) (λ ())
convNe s@(ne-proj₂ s1) t@(ne-proj₂ t1) with convNe s1 t1
... | yes p1 = yes (≈-proj₂ p1)
... | no ¬p = no λ q → ¬p (compₑ s1 t1 (inj~-proj₂ (~→≋ (nf~ₑ s t q))))
convNe s@(ne-proj₂ s1) t@(ne-subst t1 t2 t3) = no λ q → noeq (tag≈ (sn-ne s) (sn-ne t) q) (λ ())
convNe s@(ne-proj₂ s1) t@(ne-natrec t1 t2 t3 t4) = no λ q → noeq (tag≈ (sn-ne s) (sn-ne t) q) (λ ())
convNe s@(ne-proj₂ s1) t@(ne-absurd t1 t2) = no λ q → noeq (tag≈ (sn-ne s) (sn-ne t) q) (λ ())
convNe s@(ne-subst s1 s2 s3) t@ne-` = no λ q → noeq (tag≈ (sn-ne s) (sn-ne t) q) (λ ())
convNe s@(ne-subst s1 s2 s3) t@(ne-· t1 t2) = no λ q → noeq (tag≈ (sn-ne s) (sn-ne t) q) (λ ())
convNe s@(ne-subst s1 s2 s3) t@(ne-proj₁ t1) = no λ q → noeq (tag≈ (sn-ne s) (sn-ne t) q) (λ ())
convNe s@(ne-subst s1 s2 s3) t@(ne-proj₂ t1) = no λ q → noeq (tag≈ (sn-ne s) (sn-ne t) q) (λ ())
convNe s@(ne-subst s1 s2 s3) t@(ne-subst t1 t2 t3) with conv s1 t1 | convNe s2 t2 | conv s3 t3
... | yes p1 | yes p2 | yes p3 = yes (≈-subst p1 p2 p3)
... | no ¬p | _ | _ = no λ q → ¬p (comp s1 t1 (proj₁ (inj~-subst (~→≋ (nf~ₑ s t q)))))
... | yes _ | no ¬p | _ = no λ q → ¬p (compₑ s2 t2 (proj₁ (proj₂ (inj~-subst (~→≋ (nf~ₑ s t q))))))
... | yes _ | yes _ | no ¬p = no λ q → ¬p (comp s3 t3 (proj₂ (proj₂ (inj~-subst (~→≋ (nf~ₑ s t q))))))
convNe s@(ne-subst s1 s2 s3) t@(ne-natrec t1 t2 t3 t4) = no λ q → noeq (tag≈ (sn-ne s) (sn-ne t) q) (λ ())
convNe s@(ne-subst s1 s2 s3) t@(ne-absurd t1 t2) = no λ q → noeq (tag≈ (sn-ne s) (sn-ne t) q) (λ ())
convNe s@(ne-natrec s1 s2 s3 s4) t@ne-` = no λ q → noeq (tag≈ (sn-ne s) (sn-ne t) q) (λ ())
convNe s@(ne-natrec s1 s2 s3 s4) t@(ne-· t1 t2) = no λ q → noeq (tag≈ (sn-ne s) (sn-ne t) q) (λ ())
convNe s@(ne-natrec s1 s2 s3 s4) t@(ne-proj₁ t1) = no λ q → noeq (tag≈ (sn-ne s) (sn-ne t) q) (λ ())
convNe s@(ne-natrec s1 s2 s3 s4) t@(ne-proj₂ t1) = no λ q → noeq (tag≈ (sn-ne s) (sn-ne t) q) (λ ())
convNe s@(ne-natrec s1 s2 s3 s4) t@(ne-subst t1 t2 t3) = no λ q → noeq (tag≈ (sn-ne s) (sn-ne t) q) (λ ())
convNe s@(ne-natrec s1 s2 s3 s4) t@(ne-natrec t1 t2 t3 t4) with conv s1 t1 | conv s2 t2 | conv s3 t3 | convNe s4 t4
... | yes p1 | yes p2 | yes p3 | yes p4 = yes (≈-natrec p1 p2 p3 p4)
... | no ¬p | _ | _ | _ = no λ q → ¬p (comp s1 t1 (proj₁ (inj~-natrec (~→≋ (nf~ₑ s t q)))))
... | yes _ | no ¬p | _ | _ = no λ q → ¬p (comp s2 t2 (proj₁ (proj₂ (inj~-natrec (~→≋ (nf~ₑ s t q))))))
... | yes _ | yes _ | no ¬p | _ = no λ q → ¬p (comp s3 t3 (proj₁ (proj₂ (proj₂ (inj~-natrec (~→≋ (nf~ₑ s t q)))))))
... | yes _ | yes _ | yes _ | no ¬p = no λ q → ¬p (compₑ s4 t4 (proj₂ (proj₂ (proj₂ (inj~-natrec (~→≋ (nf~ₑ s t q)))))))
convNe s@(ne-natrec s1 s2 s3 s4) t@(ne-absurd t1 t2) = no λ q → noeq (tag≈ (sn-ne s) (sn-ne t) q) (λ ())
convNe s@(ne-absurd s1 s2) t@ne-` = no λ q → noeq (tag≈ (sn-ne s) (sn-ne t) q) (λ ())
convNe s@(ne-absurd s1 s2) t@(ne-· t1 t2) = no λ q → noeq (tag≈ (sn-ne s) (sn-ne t) q) (λ ())
convNe s@(ne-absurd s1 s2) t@(ne-proj₁ t1) = no λ q → noeq (tag≈ (sn-ne s) (sn-ne t) q) (λ ())
convNe s@(ne-absurd s1 s2) t@(ne-proj₂ t1) = no λ q → noeq (tag≈ (sn-ne s) (sn-ne t) q) (λ ())
convNe s@(ne-absurd s1 s2) t@(ne-subst t1 t2 t3) = no λ q → noeq (tag≈ (sn-ne s) (sn-ne t) q) (λ ())
convNe s@(ne-absurd s1 s2) t@(ne-natrec t1 t2 t3 t4) = no λ q → noeq (tag≈ (sn-ne s) (sn-ne t) q) (λ ())
convNe s@(ne-absurd s1 s2) t@(ne-absurd t1 t2) with conv s1 t1 | convNe s2 t2
... | yes p1 | yes p2 = yes (≈-absurd p1 p2)
... | no ¬p | _ = no λ q → ¬p (comp s1 t1 (proj₁ (inj~-absurd (~→≋ (nf~ₑ s t q)))))
... | yes _ | no ¬p = no λ q → ¬p (compₑ s2 t2 (proj₂ (inj~-absurd (~→≋ (nf~ₑ s t q)))))

