module univTypes.Normalisation.NormalForms where

open import Data.Empty using (⊥-elim)

open import univTypes.Specification
open import univTypes.Metatheory.Typing.Progress using (value-normal)

-- Normal forms are rigid: level equality maps normal forms to normal forms,
-- and a normal form only reaches ~-equal terms under _↪~*_. So convertible
-- normal forms are ~-equal.

-- ~ preserves normal forms --------------------------------------------------------

-- Both directions at once, since ~-sym swaps them.
mutual
  ~-Value : ∀ {s n} {e e' : Tm s n} → e ~ e' → Value e → Value e'
  ~-Value ~-refl          v                       = v
  ~-Value (~-sym p)       v                       = ~-Value⁻ p v
  ~-Value (~-trans p q)   v                       = ~-Value q (~-Value p v)
  ~-Value ⊔-assoc         (val-⊔ (val-⊔ a b) c)   = val-⊔ a (val-⊔ b c)
  ~-Value ⊔-comm          (val-⊔ a b)             = val-⊔ b a
  ~-Value ⊔-idem          (val-⊔ a _)             = a
  ~-Value ⊔-lzero         (val-⊔ a _)             = a
  ~-Value lsuc-⊔          (val-lsuc (val-⊔ a b))  = val-⊔ (val-lsuc a) (val-lsuc b)
  ~-Value ⊔-lsuc          (val-⊔ _ b)             = b
  ~-Value (~-λ q p)       (val-λ a v)             = val-λ (~-Value q a) (~-Value p v)
  ~-Value (~-λ q p)       (val-neu ())
  ~-Value (~-· p q)       (val-neu n)             = val-neu (~-Neutral (~-· p q) n)
  ~-Value (~-∀ p q)       (val-∀ a b)             = val-∀ (~-Value p a) (~-Value q b)
  ~-Value (~-∀ p q)       (val-neu ())
  ~-Value (~-Setn p)      (val-Setn v)            = val-Setn (~-Value p v)
  ~-Value (~-Setn p)      (val-neu ())
  ~-Value (~-lvl p)       (val-lvl v)             = val-lvl (~-Value p v)
  ~-Value (~-lvl p)       (val-neu ())
  ~-Value (~-latom p)     (val-latom n)           = val-latom (~-Neutral p n)
  ~-Value (~-lsuc p)      (val-lsuc v)            = val-lsuc (~-Value p v)
  ~-Value (~-⊔ p q)       (val-⊔ a b)             = val-⊔ (~-Value p a) (~-Value q b)
  ~-Value (~-∃ p q)       (val-∃ a b)             = val-∃ (~-Value p a) (~-Value q b)
  ~-Value (~-∃ p q)       (val-neu ())
  ~-Value (~-, p q)       (val-, a b)             = val-, (~-Value p a) (~-Value q b)
  ~-Value (~-, p q)       (val-neu ())
  ~-Value (~-proj₁ p)     (val-neu n)             = val-neu (~-Neutral (~-proj₁ p) n)
  ~-Value (~-proj₂ p)     (val-neu n)             = val-neu (~-Neutral (~-proj₂ p) n)
  ~-Value (~-≡ p q)       (val-≡ a b)             = val-≡ (~-Value p a) (~-Value q b)
  ~-Value (~-≡ p q)       (val-neu ())
  ~-Value (~-subst p q r) (val-neu n)             = val-neu (~-Neutral (~-subst p q r) n)
  ~-Value (~-suc p)       (val-suc v)             = val-suc (~-Value p v)
  ~-Value (~-suc p)       (val-neu ())
  ~-Value (~-natrec a b c d) (val-neu n)          = val-neu (~-Neutral (~-natrec a b c d) n)
  ~-Value (~-absurd a b) (val-neu n)             = val-neu (~-Neutral (~-absurd a b) n)

  ~-Value⁻ : ∀ {s n} {e e' : Tm s n} → e ~ e' → Value e' → Value e
  ~-Value⁻ ~-refl          v                                 = v
  ~-Value⁻ (~-sym p)       v                                 = ~-Value p v
  ~-Value⁻ (~-trans p q)   v                                 = ~-Value⁻ p (~-Value⁻ q v)
  ~-Value⁻ ⊔-assoc         (val-⊔ a (val-⊔ b c))             = val-⊔ (val-⊔ a b) c
  ~-Value⁻ ⊔-comm          (val-⊔ b a)                       = val-⊔ a b
  ~-Value⁻ ⊔-idem          a                                 = val-⊔ a a
  ~-Value⁻ ⊔-lzero         a                                 = val-⊔ a val-lzero
  ~-Value⁻ lsuc-⊔          (val-⊔ (val-lsuc a) (val-lsuc b)) = val-lsuc (val-⊔ a b)
  ~-Value⁻ ⊔-lsuc          (val-lsuc b)                      = val-⊔ b (val-lsuc b)
  ~-Value⁻ (~-λ q p)       (val-λ a v)                       = val-λ (~-Value⁻ q a) (~-Value⁻ p v)
  ~-Value⁻ (~-λ q p)       (val-neu ())
  ~-Value⁻ (~-· p q)       (val-neu n)                       = val-neu (~-Neutral⁻ (~-· p q) n)
  ~-Value⁻ (~-∀ p q)       (val-∀ a b)                       = val-∀ (~-Value⁻ p a) (~-Value⁻ q b)
  ~-Value⁻ (~-∀ p q)       (val-neu ())
  ~-Value⁻ (~-Setn p)      (val-Setn v)                      = val-Setn (~-Value⁻ p v)
  ~-Value⁻ (~-Setn p)      (val-neu ())
  ~-Value⁻ (~-lvl p)       (val-lvl v)                       = val-lvl (~-Value⁻ p v)
  ~-Value⁻ (~-lvl p)       (val-neu ())
  ~-Value⁻ (~-latom p)     (val-latom n)                     = val-latom (~-Neutral⁻ p n)
  ~-Value⁻ (~-lsuc p)      (val-lsuc v)                      = val-lsuc (~-Value⁻ p v)
  ~-Value⁻ (~-⊔ p q)       (val-⊔ a b)                       = val-⊔ (~-Value⁻ p a) (~-Value⁻ q b)
  ~-Value⁻ (~-∃ p q)       (val-∃ a b)                       = val-∃ (~-Value⁻ p a) (~-Value⁻ q b)
  ~-Value⁻ (~-∃ p q)       (val-neu ())
  ~-Value⁻ (~-, p q)       (val-, a b)                       = val-, (~-Value⁻ p a) (~-Value⁻ q b)
  ~-Value⁻ (~-, p q)       (val-neu ())
  ~-Value⁻ (~-proj₁ p)     (val-neu n)                       = val-neu (~-Neutral⁻ (~-proj₁ p) n)
  ~-Value⁻ (~-proj₂ p)     (val-neu n)                       = val-neu (~-Neutral⁻ (~-proj₂ p) n)
  ~-Value⁻ (~-≡ p q)       (val-≡ a b)                       = val-≡ (~-Value⁻ p a) (~-Value⁻ q b)
  ~-Value⁻ (~-≡ p q)       (val-neu ())
  ~-Value⁻ (~-subst p q r) (val-neu n)                       = val-neu (~-Neutral⁻ (~-subst p q r) n)
  ~-Value⁻ (~-suc p)       (val-suc v)                       = val-suc (~-Value⁻ p v)
  ~-Value⁻ (~-suc p)       (val-neu ())
  ~-Value⁻ (~-natrec a b c d) (val-neu n)                    = val-neu (~-Neutral⁻ (~-natrec a b c d) n)
  ~-Value⁻ (~-absurd a b) (val-neu n)                        = val-neu (~-Neutral⁻ (~-absurd a b) n)

  ~-Neutral : ∀ {n} {e e' : Term n} → e ~ e' → Neutral e → Neutral e'
  ~-Neutral ~-refl          n                 = n
  ~-Neutral (~-sym p)       n                 = ~-Neutral⁻ p n
  ~-Neutral (~-trans p q)   n                 = ~-Neutral q (~-Neutral p n)
  ~-Neutral (~-· p q)       (neu-· n v)       = neu-· (~-Neutral p n) (~-Value q v)
  ~-Neutral (~-proj₁ p)     (neu-proj₁ n)     = neu-proj₁ (~-Neutral p n)
  ~-Neutral (~-proj₂ p)     (neu-proj₂ n)     = neu-proj₂ (~-Neutral p n)
  ~-Neutral (~-subst p q r) (neu-subst v n w) = neu-subst (~-Value p v) (~-Neutral q n) (~-Value r w)
  ~-Neutral (~-λ _ _)       ()
  ~-Neutral (~-∀ _ _)       ()
  ~-Neutral (~-Setn _)      ()
  ~-Neutral (~-lvl _)       ()
  ~-Neutral (~-∃ _ _)       ()
  ~-Neutral (~-, _ _)       ()
  ~-Neutral (~-≡ _ _)       ()
  ~-Neutral (~-suc _)       ()
  ~-Neutral (~-natrec a b c d) (neu-natrec vP vz vs n) =
    neu-natrec (~-Value a vP) (~-Value b vz) (~-Value c vs) (~-Neutral d n)
  ~-Neutral (~-absurd a b) (neu-absurd vP n) = neu-absurd (~-Value a vP) (~-Neutral b n)

  ~-Neutral⁻ : ∀ {n} {e e' : Term n} → e ~ e' → Neutral e' → Neutral e
  ~-Neutral⁻ ~-refl          n                 = n
  ~-Neutral⁻ (~-sym p)       n                 = ~-Neutral p n
  ~-Neutral⁻ (~-trans p q)   n                 = ~-Neutral⁻ p (~-Neutral⁻ q n)
  ~-Neutral⁻ (~-· p q)       (neu-· n v)       = neu-· (~-Neutral⁻ p n) (~-Value⁻ q v)
  ~-Neutral⁻ (~-proj₁ p)     (neu-proj₁ n)     = neu-proj₁ (~-Neutral⁻ p n)
  ~-Neutral⁻ (~-proj₂ p)     (neu-proj₂ n)     = neu-proj₂ (~-Neutral⁻ p n)
  ~-Neutral⁻ (~-subst p q r) (neu-subst v n w) = neu-subst (~-Value⁻ p v) (~-Neutral⁻ q n) (~-Value⁻ r w)
  ~-Neutral⁻ (~-λ _ _)       ()
  ~-Neutral⁻ (~-∀ _ _)       ()
  ~-Neutral⁻ (~-Setn _)      ()
  ~-Neutral⁻ (~-lvl _)       ()
  ~-Neutral⁻ (~-∃ _ _)       ()
  ~-Neutral⁻ (~-, _ _)       ()
  ~-Neutral⁻ (~-≡ _ _)       ()
  ~-Neutral⁻ (~-suc _)       ()
  ~-Neutral⁻ (~-natrec a b c d) (neu-natrec vP vz vs n) =
    neu-natrec (~-Value⁻ a vP) (~-Value⁻ b vz) (~-Value⁻ c vs) (~-Neutral⁻ d n)
  ~-Neutral⁻ (~-absurd a b) (neu-absurd vP n) = neu-absurd (~-Value⁻ a vP) (~-Neutral⁻ b n)

-- Convertible normal forms are ~-equal ------------------------------------------------

-- A normal form does not reduce, so under _↪~*_ it only takes ~ steps.
Value-↪~* : ∀ {s n} {v u : Tm s n} → Value v → v ↪~* u → v ~ u
Value-↪~* _ ↪~*-refl                = ~-refl
Value-↪~* V (↪~*-step (↪~-↪ r) _)  = ⊥-elim (value-normal V r)
Value-↪~* V (↪~*-step (↪~-~ p) rs) = ~-trans p (Value-↪~* (~-Value p V) rs)

≈-Value : ∀ {s n} {v₁ v₂ : Tm s n} → Value v₁ → Value v₂ → v₁ ≈ v₂ → v₁ ~ v₂
≈-Value V₁ V₂ (mk-≈ _ p q) = ~-trans (Value-↪~* V₁ p) (~-sym (Value-↪~* V₂ q))
