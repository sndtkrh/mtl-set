import MTLSet.Paper.Diagonal
import MTLSet.Paper.Invariance

/-! # §6.5. Verification of the three conditions and diagonalization -/
namespace MTLSet
namespace Paper

/-- The formula L(σInvᵥ(p)) under the quantifier ∀p in Definition 5.1. -/
def testAt {n} (v : Term n) := L (σInv (v.rename Fin.succ) (.bound 0))
def diagonalBody : Body := .all (testAt (.bound 0))

/-- Definition 5.1. The diagonal set 𝐝 = {v | ∀p L(σInvᵥ(p))}.
The eigenvariable z in Lemma 5.6 is free variable 0. -/
def diagonal : Diagonal σInv where
  body := diagonalBody
  test := testAt (.set diagonalBody)
  unroll := rfl
  specialize := fun _ => rfl
  z := 0
  fresh := rfl

scoped notation "𝐝" => diagonal.d

/-- Propositions 6.3, 6.11 and 6.7, in the order of the three conditions.
The same p⁺ works for every v. The fourfold self-membership set 𝐪 is fixed. -/
def conditions : Conditions σInv where
  condition1 := condition1
  plus p := p⁺
  condition2 p v := ⟨3, condition2 v p⟩
  q := 𝐪
  condition3 v := ⟨4, condition3 v⟩

end Paper
open Paper

/-- Theorem 6.12. Apply Theorem 5.7 to σInv. The two branches use
5 · 3 copies of H(σInv_d(z)) and 5 · 4 copies of 𝐝 ∈ 𝐝, respectively. -/
def contradictionTree : [] ⇒ 0 := diagonalArgument diagonal conditions

/-- MTL_set is inconsistent. -/
theorem contradiction : Provable 0 := ⟨contradictionTree⟩

end MTLSet
