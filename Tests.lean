import MTLSet

/-! 構文操作、推論規則、導出木の結論と公理依存を検査する。 -/
open MTLSet
namespace MTLSet.Tests

-- C(y) = {w | y ∈ w}。名前 0 は添字 0 と区別される。
private def c (y : Nat) : Tm := .set (.mem (.free y) (.bound 0))

#guard Term.setOf 0 (.mem (.free 1) (.free 0) : Fm) == c 1
#guard (c 1).subst (.replace 1 (.free 0)) == c 0
#guard (c 0).fresh 1
#guard !(c 0).fresh 0

-- x ↦ ∀y (x ∈ {z | y ∈ z ∧ x ∈ z})。両方の束縛子を越えて C(0) を入れる。
private def nested : Body :=
  .all (.mem (.bound 1)
    (.set (.meet (.mem (.bound 1) (.bound 0)) (.mem (.bound 2) (.bound 0)))))

private def expected : Fm :=
  .all (.mem (.set (.mem (.free 0) (.bound 0)))
    (.set (.meet (.mem (.bound 1) (.bound 0))
                 (.mem (.set (.mem (.free 0) (.bound 0))) (.bound 0)))))

#guard nested.instantiate (c 0) == expected
#guard Formula.forallVar 3 (nested.instantiate (.free 3)) == .all nested

-- 深さ 1 の外側の変数を代入する。内側の ∀ に捕獲されず、添字が 1 になる。
private def inner : Formula 2 := .all (.mem (.bound 1) (.bound 0))
#guard inner.instantiate (.bound 0) == .all (.mem (.bound 1) (.bound 0))

-- ∀R の結論の左右それぞれで、内包内部まで固有変数条件を調べる。
private def paramBody : Body :=
  .mem (.bound 0) (.set (.mem (.free 7) (.bound 0)))

#guard eigenOK 0 [] paramBody
#guard !(eigenOK 7 [] paramBody)
#guard !(eigenOK 0 [.one, expected] paramBody)
#guard eigenOK 1 [.one, expected] paramBody

-- 右辺の空と 0、二種類の連言が使う文脈、開いた項・式に対する規則の型。
#guard (none : Succedent) != some .zero
example (Γ Δ : Context) (A B : Fm) :
    Derivation Γ (some A) → Derivation Δ (some B) →
    Derivation (Γ ++ Δ) (some (.mul A B)) := Derivation.mulR

example (Γ : Context) (A B : Fm) :
    Derivation Γ (some A) → Derivation Γ (some B) →
    Derivation Γ (some (.meet A B)) := Derivation.meetR

example (Γ : Context) (π : Succedent) :
    Derivation (expected :: Γ) π → Derivation (.all nested :: Γ) π :=
  Derivation.allL nested (c 0)

example (Γ : Context) :
    Derivation Γ (some expected) →
    Derivation Γ (some (.mem (c 0) (.set nested))) :=
  Derivation.memR nested (c 0)

example (A B : Fm) :
    Derivation [] (some (.join (.imp A B) (.imp B A))) := Derivation.pl A B

open MTLSet.Paper

-- The notation in §2 expands to the corresponding expressions of the calculus.
example (A B : Fm) : (A ⋅ B) = Formula.mul A B := rfl
example (A : Fm) : H A = ((A ⟶ 0) ⟶ A) := rfl
example (A : Fm) : L A = (A ⟶ (A ⟶ 0)) := rfl
example (A : Fm) : [A]₍0₎ = ([] : Context) := rfl
example (A : Fm) : [A]₍2₎ = [A, A] := rfl

-- Proposition 3.2 and Corollary 3.3.
example (A B : Fm) (h : H A ⊩ B) : [A, A] ⇒ B := twoCopies h
example (A : Fm) (h : H A ⊩ 0) : [] ⇒ L A := lowOfHigh h

-- Proposition 4.2 concerns propositional MTL.
open PropMTL in
example (v : Tm) (Iᵥ : Fm) (p : [Iᵥ] ⇒ₚ H (v ∈ v))
    (s : H Iᵥ ⊩ₚ Iᵥ) (b : v ∈ v ⊩ₚ Iᵥ) : False :=
  noPropositionalInvariant v ⟨Iᵥ, p, s, b⟩

-- The three conditions in §5.1 and their exact multiplicities in §6.
example (v p : Tm) : [σInv v p] ⇒ H (v ∈ v) := condition1 v p
example (v p : Tm) : [H (σInv v p)]₍3₎ ⇒ σInv v p⁺ := condition2 v p
example (v : Tm) : [v ∈ v]₍4₎ ⇒ σInv v 𝐪 := condition3 v

-- Definition 6.1 squares before applying H. Definition 6.9 squares afterwards.
example (v : Tm) : (sigmaBody v).instantiate v = H ((v ∈ v)²) := instSigma v v
example (p t : Tm) : (plusBody p).instantiate t = (H (σ t ∈∗ p))² := instPlus p t
example (p t : Tm) : (t ∈∗ p) = ((t ∈ p) ∧ H (t ∈ t)) := rfl
example (v p : Tm) : σInv v p = ((v ∈∗ p) ∧ (σCl p)²) := rfl
#guard !((.free 0 : Tm)⁺).fresh 0
#guard !(σ (.free 1 : Tm)).fresh 1

-- Check both branches of Theorem 5.7 before the final cuts.
example : [𝐝 ∈ 𝐝]₍20₎ ⇒ 0 := (diagonal.zeroOfSelfMembership conditions).derivation
example : [] ⇒ 𝐝 ∈ 𝐝 := diagonal.selfMembership conditions
example (z : Tm) : [H (σInv 𝐝 z)]₍15₎ ⇒ 0 :=
  (cutCopies (conditions.condition2 z 𝐝) 5
    (diagonal.zeroOfFive z⁺ (condition1 𝐝 z⁺))).derivation

example : [] ⇒ 0 := contradictionTree
example : Nonempty (Derivation [] (some .zero)) := MTLSet.contradiction

-- 代入で用いる Fin.cases は propext に依存する。導出で新たな公理を使わない。
/-- info: 'MTLSet.Derivation' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MTLSet.Derivation

/-- info: 'MTLSet.contradiction' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MTLSet.contradiction

end MTLSet.Tests
