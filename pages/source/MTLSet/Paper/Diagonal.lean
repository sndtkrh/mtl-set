import MTLSet.Paper.Prelinearity

/-!
# §§4–5. Diagonalization and the role of a parameter

In Proposition 4.1 both branches use the same formula. In Theorem 5.7
they use two instances of σ-invariance, with parameters 𝐪 and z⁺.
-/
namespace MTLSet.Paper

variable {X A B : Fm} {m : Nat}

/-- Each step replaces one copy of A by the context of its derivation. -/
private def cutCopiesAt (s : [X]₍m₎ ⇒ A) (k : Nat) {Γ : Context}
    (d : ([A]₍k₎ ++ Γ) ⇒ B) : ([X]₍k * m₎ ++ Γ) ⇒ B := by
  induction k generalizing Γ with
  | zero => simpa using d
  | succ k ih =>
    cases k with
    | zero =>
      rw [Nat.one_mul]
      exact .cut s d
    | succ k =>
      rw [List.replicate_succ', List.append_assoc] at d
      have rest := ih (Γ := A :: Γ) d
      rw [Nat.succ_mul, Nat.add_comm, ← List.replicate_append_replicate, List.append_assoc]
      exact .cut s (.ex List.perm_middle rest)

/-- Cut k times. If X ⊩ A uses m copies of X, the conclusion uses k · m. -/
def cutCopies (s : X ⊩ A) (k : Nat) (d : [A]₍k₎ ⇒ B) : X ⊩ B :=
  ⟨k * s.count, by
    simpa only [List.append_nil] using
      cutCopiesAt s.derivation k (Γ := []) (B := B) (by simpa only [List.append_nil] using d)⟩

/-- Discharge every occurrence of A with a closed derivation. -/
def discharge (s : [] ⇒ A) : (k : Nat) → ([A]₍k₎ ⇒ B) → ([] ⇒ B)
  | 0, d => d
  | k + 1, d => discharge s k (.cut s d)

/-- Proposition 4.1. Diagonalization without a parameter.
For Iᵥ = I[v] take d = {v | L(Iᵥ)}. No quantifier rule is needed. -/
def withoutParameter (I : Body)
    (condition1 : ∀ v, [I.instantiate v] ⇒ H (v ∈ v))
    (condition2 : ∀ v, H (I.instantiate v) ⊩ I.instantiate v)
    (condition3 : ∀ v, v ∈ v ⊩ I.instantiate v) : [] ⇒ 0 :=
  let d : Tm := .set (L I)
  let I_d := I.instantiate d
  let pair : [d ∈ d, I_d, I_d] ⇒ 0 := .memL (L I) d (lowZero I_d)
  let five : [I_d]₍5₎ ⇒ 0 := .cut (condition1 d) (liftZero pair)
  let zero : d ∈ d ⊩ 0 := cutCopies (condition3 d) 5 five
  let self : [] ⇒ d ∈ d := .memR (L I) d (lowOfHigh (cutCopies (condition2 d) 5 five))
  discharge self zero.count zero.derivation

/-! ## 5.1. The three conditions for σ-invariance -/

/-- The term p⁺ can depend on p alone. The term q is fixed once for all v.
The witnesses to ⊩ may depend on the terms in the corresponding sequent. -/
structure Conditions (σInv : Tm → Tm → Fm) where
  condition1 : ∀ v p, [σInv v p] ⇒ H (v ∈ v)
  plus : Tm → Tm
  condition2 : ∀ p v, H (σInv v p) ⊩ σInv v (plus p)
  q : Tm
  condition3 : ∀ v, v ∈ v ⊩ σInv v q

/-- Definition 5.1. The two substitution equations for the diagonal set
d = {v | ∀p L(σInvᵥ(p))}. The variable z is fresh for the universal formula. -/
structure Diagonal (σInv : Tm → Tm → Fm) where
  body : Body
  test : Body
  unroll : body.instantiate (.set body) = .all test
  specialize : ∀ p, test.instantiate p = L (σInv (.set body) p)
  z : Nat
  fresh : eigenOK z [] test = true

variable {σInv : Tm → Tm → Fm}

namespace Diagonal

variable (D : Diagonal σInv)

def d : Tm := .set D.body

/-- Lemma 5.2. Corollary 3.3 leaves the context empty, so ∀R can bind z. -/
def selfMembershipOfHigh (h : H (σInv D.d (.free D.z)) ⊩ 0) :
    [] ⇒ D.d ∈ D.d := by
  apply Derivation.memR D.body D.d
  rw [d, D.unroll]
  apply Derivation.allR D.test D.z D.fresh
  rw [D.specialize]
  exact lowOfHigh h

/-- Lemma 5.3. Instantiate the universal formula at any term p.
When p is the open abstraction term z⁺ in Lemma 5.6, ∀L is unavailable in Ł_set⁻. -/
def zeroOfTwo (p : Tm) : [D.d ∈ D.d, σInv D.d p, σInv D.d p] ⇒ 0 := by
  apply Derivation.memL D.body D.d
  rw [d, D.unroll]
  apply Derivation.allL D.test p
  rw [D.specialize]
  exact lowZero _

/-- Lemma 5.4. Lemma 3.4 (2) doubles the two copies of σInv. Condition 1
supplies H(d ∈ d) at the cost of one more copy. -/
def zeroOfFive (p : Tm) (condition1 : [σInv D.d p] ⇒ H (D.d ∈ D.d)) :
    [σInv D.d p]₍5₎ ⇒ 0 :=
  .cut condition1 (liftZero (D.zeroOfTwo p))

/-- Lemma 5.5. At q, the five cuts with Condition 3 leave 5n copies of d ∈ d. -/
def zeroOfSelfMembership (C : Conditions σInv) : D.d ∈ D.d ⊩ 0 :=
  cutCopies (C.condition3 D.d) 5 (D.zeroOfFive C.q (C.condition1 D.d C.q))

/-- Lemma 5.6. At z⁺, the five cuts with Condition 2 leave 5m copies of
H(σInv_d(z)). Apply Lemma 5.2 at z. -/
def selfMembership (C : Conditions σInv) : [] ⇒ D.d ∈ D.d :=
  let z := Term.free D.z
  let five := D.zeroOfFive (C.plus z) (C.condition1 D.d (C.plus z))
  D.selfMembershipOfHigh (cutCopies (C.condition2 z D.d) 5 five)

end Diagonal

/-- Theorem 5.7. Cut Lemma 5.6 against each assumption in Lemma 5.5. -/
def diagonalArgument (D : Diagonal σInv) (C : Conditions σInv) : [] ⇒ 0 :=
  let zero := D.zeroOfSelfMembership C
  discharge (D.selfMembership C) zero.count zero.derivation

end MTLSet.Paper
