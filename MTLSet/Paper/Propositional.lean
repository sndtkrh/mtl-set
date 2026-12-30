import MTLSet.Paper.Notation

/-!
# Soundness of propositional MTL on finite Łukasiewicz chains (Proposition 4.2)

Treat v ∈ v as a single atomic proposition. The subscript p on ⇒ₚ and ⊩ₚ
restricts the derivations of §2 to the rules of propositional MTL.

On the grid 0, 1/N, …, 1, let a/N be the truth value of v ∈ v.
We work with integers throughout. A formula of truth value i(a/N) has
deficit N · (1 − i(a/N)). The sum of the deficits of the assumptions
bounds the deficit of the succedent. Since that deficit is at most N,
there is no need to truncate the sum.
-/
namespace MTLSet.Paper.PropMTL

/-- Give every membership atom the same value as v ∈ v. Quantified
subformulas are opaque to propositional rules and receive full truth. -/
def cost (N a : Nat) : Fm → Nat
  | .zero => N
  | .one => 0
  | .mem _ _ => N - a
  | .all _ => 0
  | .mul A B => min N (cost N a A + cost N a B)
  | .meet A B => max (cost N a A) (cost N a B)
  | .join A B => min (cost N a A) (cost N a B)
  | .imp A B => cost N a B - cost N a A

theorem cost_le (N a : Nat) (A : Fm) : cost N a A ≤ N := by
  fun_induction cost N a A <;> omega

/-- Allow prelinearity but exclude ∀L, ∀R, ∈L and ∈R at every node. -/
def Pure {Γ : Context} {π : Succedent} : Derivation Γ π → Prop
  | .id _ | .pl _ _ | .zeroL | .oneR => True
  | .ex _ d | .wl _ d | .wr _ d | .zeroR d | .oneL d | .mulL d | .impR d
  | .meetL₁ _ d | .meetL₂ _ d | .joinR₁ _ d | .joinR₂ _ d => Pure d
  | .cut d e | .mulR d e | .impL d e | .meetR d e | .joinL d e => Pure d ∧ Pure e
  | .allL _ _ _ | .allR _ _ _ _ | .memL _ _ _ | .memR _ _ _ => False

/-- Derivability in the propositional fragment of the calculus in §2. -/
def Proves (Γ : Context) (A : Fm) : Prop := ∃ d : (Γ ⇒ A), Pure d

scoped infix:25 " ⇒ₚ " => Proves

/-- X ⊩ₚ B means that [X]ₘ ⇒ₚ B for some natural number m (§2). -/
def Entails (X B : Fm) : Prop := ∃ m, [X]₍m₎ ⇒ₚ B

scoped infix:25 " ⊩ₚ " => Entails

private def rightCost (N a : Nat) : Succedent → Nat
  | none => N
  | some A => cost N a A

private theorem rightCost_le (N a : Nat) (π : Succedent) : rightCost N a π ≤ N := by
  cases π with
  | none => exact Nat.le_refl N
  | some A => exact cost_le N a A

private theorem sumPerm {xs ys : List Nat} (p : xs.Perm ys) : xs.sum = ys.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [List.sum_cons, ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem soundDerivation {Γ : Context} {π : Succedent} (N a : Nat)
    (d : Derivation Γ π) (h : Pure d) :
    rightCost N a π ≤ (Γ.map (cost N a)).sum := by
  induction d <;> simp only [Pure] at h
  case ex perm _ ih =>
    rw [← sumPerm (perm.map (cost N a))]
    exact ih h
  case wr B _ _ ih => exact Nat.le_trans (cost_le N a B) (ih h)
  case mulL =>
    rename_i Γ π A B d ih
    have hn := rightCost_le N a π
    specialize ih h
    simp only [List.map_cons, List.sum_cons, cost] at *
    omega
  case id | zeroL | oneR | pl => simp [rightCost, Formula.prelinearity, cost] <;> omega
  case wl | zeroR | oneL | impR | meetL₁ | meetL₂ | joinR₁ | joinR₂ =>
    rename_i ih
    specialize ih h
    simp only [rightCost, List.map_append, List.sum_append, List.map_cons, List.sum_cons, cost] at *
    omega
  case cut | mulR | impL | meetR | joinL =>
    rename_i ih₁ ih₂
    specialize ih₁ h.1
    specialize ih₂ h.2
    simp only [rightCost, List.map_append, List.sum_append, List.map_cons, List.sum_cons, cost] at *
    omega

/-- Soundness for the valuation used in Proposition 4.2. -/
theorem sound {Γ : Context} {A : Fm} (h : Γ ⇒ₚ A) (N a : Nat) :
    cost N a A ≤ (Γ.map (cost N a)).sum := by
  obtain ⟨d, hd⟩ := h
  exact soundDerivation N a d hd

end MTLSet.Paper.PropMTL
