import MTLSet.Calculus

/-!
# §2. Notation for MTL_set

Open `MTLSet.Paper` to use these symbols. A formula is syntax in the object
language. In particular `t ∈ p` is a formula, and `Γ ⇒ A` is the type of
derivation trees with conclusion Γ ⇒ A. The empty succedent is still
represented by `Derivation Γ none`.
-/
namespace MTLSet.Paper

scoped instance {n} : OfNat (Formula n) 0 := ⟨.zero⟩
scoped instance {n} : OfNat (Formula n) 1 := ⟨.one⟩
scoped infix:50 " ∈ " => Formula.mem
scoped prefix:75 "¬" => Formula.neg
scoped infixl:70 " ⋅ " => Formula.mul
scoped infixr:40 " ∧ " => Formula.meet
scoped infixr:38 " ∨ " => Formula.join
scoped infixr:35 " ⟶ " => Formula.imp
scoped notation:25 Γ:26 " ⇒ " A:26 => Derivation Γ (some A)
scoped notation:max "[" A "]₍" n "₎" => List.replicate n A

/-- X ⊩ Y carries a witness n and a derivation of [X]ₙ ⇒ Y. Keeping n
allows us to perform exactly n cuts when we substitute a proof for X. -/
structure Entailment (X Y : Fm) where
  count : Nat
  derivation : [X]₍count₎ ⇒ Y

scoped infix:25 " ⊩ " => Entailment

/-- The multiplicative powers used in §§3–6 have fixed bracketing. -/
def square {n} (A : Formula n) := A ⋅ A
scoped postfix:max "²" => square
def fourth {n} (A : Formula n) := (A²)²
scoped postfix:max "⁴" => fourth

/-- High. In the standard Łukasiewicz semantics H(A) is true at and above 1/2. -/
def H {n} (A : Formula n) := ¬A ⟶ A

/-- Low. In the same semantics L(A) is true at and below 1/2. -/
def L {n} (A : Formula n) := A ⟶ ¬A

/-- H⁰(A) = A and Hᵐ⁺¹(A) = H(Hᵐ(A)). -/
def iterateH (m : Nat) (A : Fm) : Fm :=
  match m with
  | 0 => A
  | k + 1 => H (iterateH k A)

end MTLSet.Paper
