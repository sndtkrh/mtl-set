import MTLSet.Paper.Continuity

/-!
# The three conditions in propositional MTL (Proposition 4.2)

The paper uses continuity and the intermediate value theorem to find a
truth value of 1/2 for Iᵥ. Any value in [1/2, 1) suffices, since H(Iᵥ)
then has value 1 while Iᵥ has value less than 1. For N = 2k this amounts
to finding a deficit in (0, k]. We choose k after fixing Iᵥ so that the
one-step estimate in `adjacent` guarantees such a point on the grid.
-/
namespace MTLSet.Paper.PropMTL

open scoped MTLSet.Paper

/-- A step of size strictly less than k cannot jump from above k to zero. -/
private theorem crossing {k : Nat} (f : Nat → Nat) (start : k < f 0)
    (step : ∀ a, f a < f (a + 1) + k) (n : Nat) (stop : f n ≤ k) :
    ∃ a, a ≤ n ∧ 0 < f a ∧ f a ≤ k := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : f n ≤ k
    · obtain ⟨a, ha, pos, le⟩ := ih h
      exact ⟨a, Nat.le.step ha, pos, le⟩
    · have := step n
      exact ⟨n + 1, Nat.le_refl _, by omega, stop⟩

/-- Any number of true assumptions has total deficit zero, including none. -/
private theorem trueCopies {X B : Fm} {N a : Nat}
    (h : X ⊩ₚ B) (hx : cost N a X = 0) : cost N a B = 0 := by
  obtain ⟨_, p⟩ := h
  have h := sound p N a
  simpa [List.map_replicate, hx] using h

/-- Proposition 4.2. No formula built from the atom v ∈ v and the constants
0, 1 using only propositional connectives satisfies the three conditions.
The same proof allows additional atoms, since we can give them the same
value as v ∈ v. All three derivations must be in propositional MTL. -/
theorem noPropositionalInvariant (v : Tm) :
    ¬ ∃ Iᵥ : Fm,
      ([Iᵥ] ⇒ₚ H (v ∈ v)) ∧
      (H Iᵥ ⊩ₚ Iᵥ) ∧
      (v ∈ v ⊩ₚ Iᵥ) := by
  rintro ⟨Iᵥ, condition1, condition2, condition3⟩
  let k := occurrences Iᵥ + 1
  let N := 2 * k
  -- Conditions 1 and 3 give i(0) = 0 and i(1) = 1.
  have start : cost N 0 Iᵥ = N := by
    have h := sound condition1 N 0
    simp [H, Formula.neg, cost] at h
    exact Nat.le_antisymm (cost_le N 0 Iᵥ) h
  have finish : cost N N Iᵥ = 0 := trueCopies condition3 (by simp [cost])
  -- Find a grid point with 1/2 ≤ i(a/N) < 1.
  have step (a : Nat) : cost N a Iᵥ < cost N (a + 1) Iᵥ + k := by
    have := (adjacent N a Iᵥ).1
    omega
  obtain ⟨a, _, pos, le⟩ :=
    crossing (k := k) (fun a => cost N a Iᵥ) (by omega) step N (by simp [finish])
  -- Condition 2 forces i(a/N) = 1 at that same point.
  have high : cost N a (H Iᵥ) = 0 := by
    simp only [H, Formula.neg, cost]
    omega
  exact (Nat.ne_of_gt pos) (trueCopies condition2 high)

end MTLSet.Paper.PropMTL
