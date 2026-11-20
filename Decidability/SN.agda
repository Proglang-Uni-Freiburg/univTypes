module univTypes.Decidability.SN where

open import Data.Nat using (suc)
open import Data.Fin using (Fin)
open import Data.Product using (∃-syntax; _×_) renaming (_,_ to ⟨_,_⟩)

open import univTypes.SubjectReduction.Specification
open import univTypes.SubjectReduction.ConversionProperties using (↪~*-map)

-- Strong normalisation, inductively (cf. van Raamsdonk–Severi; Abel et al.,
-- POPLMark Reloaded): neutral terms with SN arguments, introduction forms
-- with SN components, and closure under weak head expansion (with SN side
-- conditions for the parts a step discards).
--
-- The predicates are closed under level equality by an explicit clause.
-- Plain accessibility does not work modulo ~: with a ↪ a',
--   latom a' ⊔ latom a  ~  latom a' ⊔ (latom a ⊔ latom a)
--                       ↪  latom a' ⊔ (latom a' ⊔ latom a)  ~  latom a' ⊔ latom a,
-- a cycle, although every atom is SN. The clause costs nothing for
-- decidability: a derivation still yields a normal form up to ~ (nf), which
-- is all the decision procedure needs.

infix 4 _⇒_

data _⇒_ : ∀ {s n} → Tm s n → Tm s n → Set
data SNe : ∀ {n} → Term n → Set
data SN  : ∀ {s n} → Tm s n → Set

-- Weak head reduction.
data _⇒_ where
  ⇒β          : ∀ {n} {b : Term (suc n)} {a : Term n}
    → SN a → (`λ b) · a ⇒ b [ a ]
  ⇒·          : ∀ {n} {e₁ e₁' e₂ : Term n}
    → e₁ ⇒ e₁' → e₁ · e₂ ⇒ e₁' · e₂
  ⇒π₁         : ∀ {n} {a b : Term n}
    → SN b → `proj₁ (a `, b) ⇒ a
  ⇒π₂         : ∀ {n} {a b : Term n}
    → SN a → `proj₂ (a `, b) ⇒ b
  ⇒proj₁      : ∀ {n} {e e' : Term n}
    → e ⇒ e' → `proj₁ e ⇒ `proj₁ e'
  ⇒proj₂      : ∀ {n} {e e' : Term n}
    → e ⇒ e' → `proj₂ e ⇒ `proj₂ e'
  ⇒subst-refl : ∀ {n} {t : Term (suc n)} {e : Term n}
    → SN t → `subst t `refl e ⇒ e
  ⇒subst      : ∀ {n} {t : Term (suc n)} {e₁ e₁' e₂ : Term n}
    → e₁ ⇒ e₁' → `subst t e₁ e₂ ⇒ `subst t e₁' e₂
  ⇒latom      : ∀ {n} {l : Lvl n}
    → `latom (`lvl l) ⇒ l
  ⇒latom-cong : ∀ {n} {e e' : Term n}
    → e ⇒ e' → `latom e ⇒ `latom e'

-- Strongly normalising neutral terms.
data SNe where
  ne-`     : ∀ {n} {x : Fin n} → SNe (` x)
  ne-·     : ∀ {n} {e a : Term n} → SNe e → SN a → SNe (e · a)
  ne-proj₁ : ∀ {n} {e : Term n} → SNe e → SNe (`proj₁ e)
  ne-proj₂ : ∀ {n} {e : Term n} → SNe e → SNe (`proj₂ e)
  ne-subst : ∀ {n} {t : Term (suc n)} {e₁ e₂ : Term n}
    → SN t → SNe e₁ → SN e₂ → SNe (`subst t e₁ e₂)
  ne-~     : ∀ {n} {e e' : Term n} → e ~ e' → SNe e → SNe e'

-- Strongly normalising terms and level expressions.
data SN where
  sn-λ     : ∀ {n} {e : Term (suc n)} → SN e → SN (`λ e)
  sn-∀     : ∀ {n} {t₁ : Term n} {t₂ : Term (suc n)} → SN t₁ → SN t₂ → SN (∀[x⦂ t₁ ] t₂)
  sn-∃     : ∀ {n} {t₁ : Term n} {t₂ : Term (suc n)} → SN t₁ → SN t₂ → SN (∃[x⦂ t₁ ] t₂)
  sn-,     : ∀ {n} {e₁ e₂ : Term n} → SN e₁ → SN e₂ → SN (e₁ `, e₂)
  sn-≡     : ∀ {n} {e₁ e₂ : Term n} → SN e₁ → SN e₂ → SN (e₁ `≡ e₂)
  sn-refl  : ∀ {n} → SN (`refl {n})
  sn-tt    : ∀ {n} → SN (`tt {n})
  sn-Unit  : ∀ {n} → SN (`Unit {n})
  sn-Level : ∀ {n} → SN (`Level {n})
  sn-Setω  : ∀ {n m} → SN (`Setω_ {n} m)
  sn-Setn  : ∀ {n} {l : Lvl n} → SN l → SN (`Setn l)
  sn-lvl   : ∀ {n} {l : Lvl n} → SN l → SN (`lvl l)
  sn-lzero : ∀ {n} → SN (`lzero {n})
  sn-lsuc  : ∀ {n} {l : Lvl n} → SN l → SN (`lsuc l)
  sn-⊔     : ∀ {n} {l₁ l₂ : Lvl n} → SN l₁ → SN l₂ → SN (l₁ `⊔ l₂)
  sn-latom : ∀ {n} {e : Term n} → SNe e → SN (`latom e)
  sn-ne    : ∀ {n} {e : Term n} → SNe e → SN e
  sn-⇒     : ∀ {s n} {e e' : Tm s n} → e ⇒ e' → SN e' → SN e
  sn-~     : ∀ {s n} {e e' : Tm s n} → e ~ e' → SN e → SN e'

⇒→↪ : ∀ {s n} {e e' : Tm s n} → e ⇒ e' → e ↪ e'
⇒→↪ (⇒β _)          = β-λ
⇒→↪ (⇒· r)          = ξ-·₁ (⇒→↪ r)
⇒→↪ (⇒π₁ _)         = β-proj₁
⇒→↪ (⇒π₂ _)         = β-proj₂
⇒→↪ (⇒proj₁ r)      = ξ-proj₁ (⇒→↪ r)
⇒→↪ (⇒proj₂ r)      = ξ-proj₂ (⇒→↪ r)
⇒→↪ (⇒subst-refl _) = β-subst
⇒→↪ (⇒subst r)      = ξ-subst₂ (⇒→↪ r)
⇒→↪ ⇒latom          = β-latom
⇒→↪ (⇒latom-cong r) = ξ-latom (⇒→↪ r)

-- Normal forms up to level equality -------------------------------------------------

private
  -- Congruence of _↪~*_ in two arguments, one after the other.
  map₂ : ∀ {s₁ s₂ s m₁ m₂ n} (f : Tm s₁ m₁ → Tm s₂ m₂ → Tm s n)
    → (∀ {a a' b} → a ↪ a' → f a b ↪ f a' b)
    → (∀ {a b b'} → b ↪ b' → f a b ↪ f a b')
    → (∀ {a a' b b'} → a ~ a' → b ~ b' → f a b ~ f a' b')
    → ∀ {a a' b b'} → a ↪~* a' → b ↪~* b' → f a b ↪~* f a' b'
  map₂ f ξ₁ ξ₂ ~f {a' = a'} {b = b} p q =
    ↪~*-trans (↪~*-map (λ x → f x b) ξ₁ (λ r → ~f r ~-refl) p)
              (↪~*-map (f a') ξ₂ (λ r → ~f ~-refl r) q)

  back : ∀ {s n} {e e' v : Tm s n} → e ~ e' → e ↪~* v → e' ↪~* v
  back p rs = ↪~*-step (↪~-~ (~-sym p)) rs

mutual
  nf : ∀ {s n} {e : Tm s n} → SN e → ∃[ v ] e ↪~* v × Value v
  nf (sn-λ s) with nf s
  ... | ⟨ v , ⟨ rs , V ⟩ ⟩ = ⟨ `λ v , ⟨ ↪~*-map `λ_ ξ-λ ~-λ rs , val-λ V ⟩ ⟩
  nf (sn-∀ s₁ s₂) with nf s₁ | nf s₂
  ... | ⟨ v₁ , ⟨ rs₁ , V₁ ⟩ ⟩ | ⟨ v₂ , ⟨ rs₂ , V₂ ⟩ ⟩ =
    ⟨ ∀[x⦂ v₁ ] v₂ , ⟨ map₂ ∀[x⦂_]_ ξ-∀₁ ξ-∀₂ ~-∀ rs₁ rs₂ , val-∀ V₁ V₂ ⟩ ⟩
  nf (sn-∃ s₁ s₂) with nf s₁ | nf s₂
  ... | ⟨ v₁ , ⟨ rs₁ , V₁ ⟩ ⟩ | ⟨ v₂ , ⟨ rs₂ , V₂ ⟩ ⟩ =
    ⟨ ∃[x⦂ v₁ ] v₂ , ⟨ map₂ ∃[x⦂_]_ ξ-∃₁ ξ-∃₂ ~-∃ rs₁ rs₂ , val-∃ V₁ V₂ ⟩ ⟩
  nf (sn-, s₁ s₂) with nf s₁ | nf s₂
  ... | ⟨ v₁ , ⟨ rs₁ , V₁ ⟩ ⟩ | ⟨ v₂ , ⟨ rs₂ , V₂ ⟩ ⟩ =
    ⟨ v₁ `, v₂ , ⟨ map₂ _`,_ ξ-,₁ ξ-,₂ ~-, rs₁ rs₂ , val-, V₁ V₂ ⟩ ⟩
  nf (sn-≡ s₁ s₂) with nf s₁ | nf s₂
  ... | ⟨ v₁ , ⟨ rs₁ , V₁ ⟩ ⟩ | ⟨ v₂ , ⟨ rs₂ , V₂ ⟩ ⟩ =
    ⟨ v₁ `≡ v₂ , ⟨ map₂ _`≡_ ξ-≡₁ ξ-≡₂ ~-≡ rs₁ rs₂ , val-≡ V₁ V₂ ⟩ ⟩
  nf sn-refl  = ⟨ _ , ⟨ ↪~*-refl , val-refl ⟩ ⟩
  nf sn-tt    = ⟨ _ , ⟨ ↪~*-refl , val-tt ⟩ ⟩
  nf sn-Unit  = ⟨ _ , ⟨ ↪~*-refl , val-Unit ⟩ ⟩
  nf sn-Level = ⟨ _ , ⟨ ↪~*-refl , val-Level ⟩ ⟩
  nf sn-Setω  = ⟨ _ , ⟨ ↪~*-refl , val-Setω ⟩ ⟩
  nf (sn-Setn s) with nf s
  ... | ⟨ v , ⟨ rs , V ⟩ ⟩ = ⟨ `Setn v , ⟨ ↪~*-map `Setn_ ξ-Setn ~-Setn rs , val-Setn V ⟩ ⟩
  nf (sn-lvl s) with nf s
  ... | ⟨ v , ⟨ rs , V ⟩ ⟩ = ⟨ `lvl v , ⟨ ↪~*-map `lvl ξ-lvl ~-lvl rs , val-lvl V ⟩ ⟩
  nf sn-lzero = ⟨ _ , ⟨ ↪~*-refl , val-lzero ⟩ ⟩
  nf (sn-lsuc s) with nf s
  ... | ⟨ v , ⟨ rs , V ⟩ ⟩ = ⟨ `lsuc v , ⟨ ↪~*-map `lsuc ξ-lsuc ~-lsuc rs , val-lsuc V ⟩ ⟩
  nf (sn-⊔ s₁ s₂) with nf s₁ | nf s₂
  ... | ⟨ v₁ , ⟨ rs₁ , V₁ ⟩ ⟩ | ⟨ v₂ , ⟨ rs₂ , V₂ ⟩ ⟩ =
    ⟨ v₁ `⊔ v₂ , ⟨ map₂ _`⊔_ ξ-⊔₁ ξ-⊔₂ ~-⊔ rs₁ rs₂ , val-⊔ V₁ V₂ ⟩ ⟩
  nf (sn-latom s) with nfₑ s
  ... | ⟨ v , ⟨ rs , N ⟩ ⟩ = ⟨ `latom v , ⟨ ↪~*-map `latom ξ-latom ~-latom rs , val-latom N ⟩ ⟩
  nf (sn-ne s) with nfₑ s
  ... | ⟨ v , ⟨ rs , N ⟩ ⟩ = ⟨ v , ⟨ rs , val-neu N ⟩ ⟩
  nf (sn-⇒ r s) with nf s
  ... | ⟨ v , ⟨ rs , V ⟩ ⟩ = ⟨ v , ⟨ ↪~*-step (↪~-↪ (⇒→↪ r)) rs , V ⟩ ⟩
  nf (sn-~ p s) with nf s
  ... | ⟨ v , ⟨ rs , V ⟩ ⟩ = ⟨ v , ⟨ back p rs , V ⟩ ⟩

  -- Neutral terms have neutral normal forms.
  nfₑ : ∀ {n} {e : Term n} → SNe e → ∃[ v ] e ↪~* v × Neutral v
  nfₑ ne-` = ⟨ _ , ⟨ ↪~*-refl , neu-` ⟩ ⟩
  nfₑ (ne-· s₁ s₂) with nfₑ s₁ | nf s₂
  ... | ⟨ v₁ , ⟨ rs₁ , N ⟩ ⟩ | ⟨ v₂ , ⟨ rs₂ , V ⟩ ⟩ =
    ⟨ v₁ · v₂ , ⟨ map₂ _·_ ξ-·₁ ξ-·₂ ~-· rs₁ rs₂ , neu-· N V ⟩ ⟩
  nfₑ (ne-proj₁ s) with nfₑ s
  ... | ⟨ v , ⟨ rs , N ⟩ ⟩ = ⟨ `proj₁ v , ⟨ ↪~*-map `proj₁ ξ-proj₁ ~-proj₁ rs , neu-proj₁ N ⟩ ⟩
  nfₑ (ne-proj₂ s) with nfₑ s
  ... | ⟨ v , ⟨ rs , N ⟩ ⟩ = ⟨ `proj₂ v , ⟨ ↪~*-map `proj₂ ξ-proj₂ ~-proj₂ rs , neu-proj₂ N ⟩ ⟩
  nfₑ (ne-subst {t = t} {e₂ = e₂} s₁ s₂ s₃) with nf s₁ | nfₑ s₂ | nf s₃
  ... | ⟨ v₁ , ⟨ rs₁ , V₁ ⟩ ⟩ | ⟨ v₂ , ⟨ rs₂ , N ⟩ ⟩ | ⟨ v₃ , ⟨ rs₃ , V₃ ⟩ ⟩ =
    ⟨ `subst v₁ v₂ v₃
    , ⟨ ↪~*-trans (↪~*-map (λ x → `subst x _ e₂) ξ-subst₁ (λ p → ~-subst p ~-refl ~-refl) rs₁)
                  (map₂ (`subst v₁) ξ-subst₂ ξ-subst₃ (~-subst ~-refl) rs₂ rs₃)
      , neu-subst V₁ N V₃ ⟩ ⟩
  nfₑ (ne-~ p s) with nfₑ s
  ... | ⟨ v , ⟨ rs , N ⟩ ⟩ = ⟨ v , ⟨ back p rs , N ⟩ ⟩
