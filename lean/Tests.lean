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

-- 反駁の結論を対象言語の型で確認する。
example : Derivation [] (some .zero) := contradictionTree
example : Derivation [] none := emptyTree
example : Nonempty (Derivation [] (some .zero)) := MTLSet.contradiction
example (A : Fm) : Nonempty (Derivation [] (some A)) := explosion A

-- 代入で用いる Fin.cases は propext に依存する。導出で新たな公理を使わない。
/-- info: 'MTLSet.Derivation' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MTLSet.Derivation

/-- info: 'MTLSet.contradiction' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MTLSet.contradiction

/-- info: 'MTLSet.explosion' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MTLSet.explosion

end MTLSet.Tests
