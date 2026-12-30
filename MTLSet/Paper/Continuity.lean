import MTLSet.Paper.Propositional

/-!
# A discrete continuity estimate for Proposition 4.2

Fix the candidate formula Iᵥ. When the truth value assigned to v ∈ v
moves from a/N to (a + 1)/N, its truth function i changes by at most
the number of atomic occurrences in Iᵥ divided by N. In units of 1/N
the same estimate bounds the change in deficit independently of N.
-/
namespace MTLSet.Paper.PropMTL

/-- Count atomic occurrences in the propositional part of a formula.
As in `cost`, a quantified subformula contributes a constant. -/
def occurrences : Fm → Nat
  | .zero | .one | .all _ => 0
  | .mem _ _ => 1
  | .mul A B | .meet A B | .join A B | .imp A B => occurrences A + occurrences B

/-- The one-step change in either direction is bounded by `occurrences A`. -/
theorem adjacent (N a : Nat) (A : Fm) :
    cost N a A ≤ cost N (a + 1) A + occurrences A ∧
    cost N (a + 1) A ≤ cost N a A + occurrences A :=
  match A with
  | .zero | .one | .all _ | .mem _ _ => by
    simp only [cost, occurrences]
    omega
  | .mul B C | .meet B C | .join B C | .imp B C => by
    have hB := adjacent N a B
    have hC := adjacent N a C
    simp only [cost, occurrences]
    omega

end MTLSet.Paper.PropMTL
