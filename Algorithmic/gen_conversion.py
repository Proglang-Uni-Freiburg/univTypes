#!/usr/bin/env python3
# Generates Algorithmic/Conversion.agda.

# Introduction forms of SN on terms: (key, SN pattern with vars, comps, tag, congruence, ≋ constructor)
# comps: list of (kind, var1, var2) with kind in 'tm' (conv), 'lv' (convLvl)
intros = [
  ("λ",     "sn-λ",     2, [("tm",), ("tm",)], "tλ",     "≈-λ",  "≋-λ"),
  ("∀",     "sn-∀",     2, [("tm",), ("tm",)], "t∀",     "≈-∀",  "≋-∀"),
  ("∃",     "sn-∃",     2, [("tm",), ("tm",)], "t∃",     "≈-∃",  "≋-∃"),
  (",",     "sn-,",     2, [("tm",), ("tm",)], "t,",     "≈-,",  "≋-,"),
  ("≡",     "sn-≡",     2, [("tm",), ("tm",)], "t≡",     "≈-≡",  "≋-≡"),
  ("refl",  "sn-refl",  0, [], "trefl",  None, None),
  ("tt",    "sn-tt",    0, [], "ttt",    None, None),
  ("Unit",  "sn-Unit",  0, [], "tUnit",  None, None),
  ("Level", "sn-Level", 0, [], "tLevel", None, None),
  ("ℕ",     "sn-ℕ",     0, [], "tℕ",     None, None),
  ("False", "sn-False", 0, [], "tFalse", None, None),
  ("zero",  "sn-zero",  0, [], "tzero",  None, None),
  ("Setω",  "sn-Setω",  0, [], "tSetω",  None, None),
  ("Setn",  "sn-Setn",  1, [("lv",)], "tSetn", "≈-Setn", "≋-Setn"),
  ("lvl",   "sn-lvl",   1, [("lv",)], "tlvl",  "≈-lvl",  "≋-lvl"),
  ("suc",   "sn-suc",   1, [("tm",)], "tsuc",  "≈-suc",  "≋-suc"),
]
# Neutral forms of SNe: (key, constructor, comps kinds), comps kinds: 'tm' (conv), 'ne' (convNe)
neus = [
  ("var",    "ne-`",      [], "tvar"),
  ("·",      "ne-·",      ["ne", "tm"], "t·"),
  ("proj₁",  "ne-proj₁",  ["ne"], "tproj₁"),
  ("proj₂",  "ne-proj₂",  ["ne"], "tproj₂"),
  ("subst",  "ne-subst",  ["tm", "ne", "tm"], "tsubst"),
  ("natrec", "ne-natrec", ["tm", "tm", "tm", "ne"], "tnatrec"),
  ("absurd", "ne-absurd", ["tm", "ne"], "tabsurd"),
]
neu_cong = {"·": "≈-·", "proj₁": "≈-proj₁", "proj₂": "≈-proj₂", "subst": "≈-subst",
            "natrec": "≈-natrec", "absurd": "≈-absurd"}
neu_eq = {"·": "≋-·", "proj₁": "≋-proj₁", "proj₂": "≋-proj₂", "subst": "≋-subst",
          "natrec": "≋-natrec", "absurd": "≋-absurd"}

injname = {'λ': 'inj~-λ', '∀': 'inj~-∀', '∃': 'inj~-∃', ',': 'inj~-,', '≡': 'inj~-≡', 'Setn': 'inj~-Setn', 'lvl': 'inj~-lvl', 'suc': 'inj~-suc'}

def fname(key):
    return "conv-" + {"λ": "lam", "∀": "pi", "∃": "sig", ",": "pair", "≡": "eq", "refl": "refl",
                      "tt": "tt", "Unit": "unit", "Level": "level", "ℕ": "nat", "False": "false",
                      "zero": "zero", "Setω": "setw", "Setn": "setn", "lvl": "lvl", "suc": "suc"}[key]

def pat(con, n, prefix):
    if n == 0:
        return con
    return "(" + con + " " + " ".join(f"{prefix}{i+1}" for i in range(n)) + ")"

L = []
w = L.append

w("""module univTypes.Algorithmic.Conversion where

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
""")

# Per introduction form: implicit binders, the term, and the component types.
sig = {
  "λ":     ("{A : Term n} {b : Term (suc n)}", "`λ[x⦂ A ] b", ["SN A", "SN b"]),
  "∀":     ("{A : Term n} {B : Term (suc n)}", "∀[x⦂ A ] B", ["SN A", "SN B"]),
  "∃":     ("{A : Term n} {B : Term (suc n)}", "∃[x⦂ A ] B", ["SN A", "SN B"]),
  ",":     ("{a b : Term n}", "(a `, b)", ["SN a", "SN b"]),
  "≡":     ("{a b : Term n}", "(a `≡ b)", ["SN a", "SN b"]),
  "refl":  ("", "`refl", []),
  "tt":    ("", "`tt", []),
  "Unit":  ("", "`Unit", []),
  "Level": ("", "`Level", []),
  "ℕ":     ("", "`ℕ", []),
  "False": ("", "`False", []),
  "zero":  ("", "`zero", []),
  "Setω":  ("{m : ℕ}", "`Setω m", []),
  "Setn":  ("{l : Lvl n}", "`Setn l", ["SN l"]),
  "lvl":   ("{l : Lvl n}", "`lvl l", ["SN l"]),
  "suc":   ("{k : Term n}", "`suc k", ["SN k"]),
}
for key, con, n, comps, tg, cong, eqc in intros:
    fn = fname(key)
    imp, term, cts = sig[key]
    args = "".join(c + " → " for c in cts)
    w(f"{fn} : ∀ {{n}} {imp} {{t : Term n}} → {args}SN t → Dec ({term} ≈ t)")
w("conv-ne : ∀ {n} {a b : Term n} → SNe a → SN b → Dec (a ≈ b)")
w("")

# conv dispatch on first argument
w("conv (sn-⇒ r s) t = step₁ r (conv s t)")
w("conv (sn-ne s) t = conv-ne s t")
for key, con, n, comps, tg, cong, eqc in intros:
    svars = " ".join(f"s{i+1}" for i in range(n))
    if key == "Setω":
        w(f"conv (sn-Setω {{m = m}}) t = conv-setw {{m = m}} t")
    else:
        w(f"conv {pat(con, n, 's')} t = {fname(key)} {svars + ' ' if svars else ''}t")
w("")

# per-introduction function: match second argument
for key, con, n, comps, tg, cong, eqc in intros:
    fn = fname(key)
    svars = " ".join(f"s{i+1}" for i in range(n))
    sargs = (svars + " ") if svars else ""
    S = pat(con, n, 's')          # the first derivation, rebuilt
    if key == "Setω":
        S = "(sn-Setω {m = m})"
        sargs = "{m = m} "
    w(f"{fn} {sargs}(sn-⇒ r t) = step₂ r ({fn} {sargs}t)")
    for key2, con2, n2, comps2, tg2, _, _ in intros:
        tp = pat(con2, n2, 't')
        if key2 != key:
            w(f"{fn} {sargs}t@{tp} = no λ q → noeq (tag≈ {S} t q) (λ ())")
            continue
        if key == "Setω":
            w(f"{fn} {{m = m}} (sn-Setω {{m = m'}}) with m ℕP.≟ m'")
            w(f"... | yes refl = yes ≈-refl")
            w(f"... | no m≢m' = no λ q → m≢m' (~-Setω-inj (nf~ (sn-Setω {{m = m}}) (sn-Setω {{m = m'}}) q))")
            continue
        if n == 0:
            w(f"{fn} {tp} = yes ≈-refl")
            continue
        calls = []
        for i, (kind,) in enumerate(comps):
            fc = "conv" if kind == "tm" else "convLvl"
            calls.append(f"{fc} s{i+1} t{i+1}")
        w(f"{fn} {sargs}t@{tp} with " + " | ".join(calls))
        X = f"{injname[key]} (~→≋ (nf~ {S} t q))"
        if n == 1:
            w(f"... | yes p₁ = yes ({cong} p₁)")
            w(f"... | no ¬p = no λ q → ¬p (comp s1 t1 ({X}))")
        else:
            w(f"... | yes p₁ | yes p₂ = yes ({cong} p₁ p₂)")
            w(f"... | no ¬p | _ = no λ q → ¬p (comp s1 t1 (proj₁ ({X})))")
            w(f"... | yes _ | no ¬p = no λ q → ¬p (comp s2 t2 (proj₂ ({X})))")
    w(f"{fn} {sargs}(sn-ne t) = no λ q → noeq (subst NeuTag (sym (tag≈ {S} (sn-ne t) q)) (ne-tag t)) (λ ())")
    w("")

# neutral vs anything
w("conv-ne s (sn-⇒ r t) = step₂ r (conv-ne s t)")
w("conv-ne s (sn-ne t) = convNe s t")
for key2, con2, n2, comps2, tg2, _, _ in intros:
    tp = pat(con2, n2, 't')
    w(f"conv-ne s t@{tp} = no λ q → noeq (subst NeuTag (tag≈ (sn-ne s) t q) (ne-tag s)) (λ ())")
w("")

# neutral vs neutral
def nepat(con, kinds, prefix):
    if not kinds:
        return con
    return "(" + con + " " + " ".join(f"{prefix}{i+1}" for i in range(len(kinds))) + ")"
for key, con, kinds, tg in neus:
    for key2, con2, kinds2, tg2 in neus:
        sp = nepat(con, kinds, 's')
        tp = nepat(con2, kinds2, 't')
        if key2 != key:
            w(f"convNe s@{sp} t@{tp} = no λ q → noeq (tag≈ (sn-ne s) (sn-ne t) q) (λ ())")
            continue
        if key == "var":
            w(f"convNe (ne-` {{x = x}}) (ne-` {{x = y}}) with x FinP.≟ y")
            w(f"... | yes refl = yes ≈-refl")
            w(f"... | no x≢y = no λ q → x≢y (var-inj (nf~ₑ (ne-` {{x = x}}) (ne-` {{x = y}}) q))")
            continue
        calls = []
        for i, kind in enumerate(kinds):
            f = "conv" if kind == "tm" else "convNe"
            calls.append(f"{f} s{i+1} t{i+1}")
        w(f"convNe s@{sp} t@{tp} with " + " | ".join(calls))
        k = len(kinds)
        cg = neu_cong[key]
        ys = " | ".join(f"yes p{i+1}" for i in range(k))
        w(f"... | {ys} = yes ({cg} " + " ".join(f"p{i+1}" for i in range(k)) + ")")
        for j in range(k):
            pre = " | ".join(["yes _"] * j + ["no ¬p"] + ["_"] * (k - j - 1))
            X = f"inj~-{key} (~→≋ (nf~ₑ s t q))"
            if k == 1:
                proj = X
            elif j < k - 1:
                proj = "proj₁ (" + "proj₂ (" * j + X + ")" * j + ")"
            else:
                proj = "proj₂ (" * j + X + ")" * j
            cmp = "compₑ" if kinds[j] == "ne" else "comp"
            w(f"... | {pre} = no λ q → ¬p ({cmp} s{j+1} t{j+1} ({proj}))")
w("")

print('\n'.join(L))
