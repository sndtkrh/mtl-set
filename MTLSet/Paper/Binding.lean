import MTLSet.Calculus

/-!
# Substitution and eigenvariables for arbitrary open terms

Two facts used in §6. Instantiation undoes the shift of an unrelated
parameter under a binder. Also, a sequent admits an effectively chosen
fresh name, even when its terms contain further comprehension terms.
-/
namespace MTLSet.Paper

private def liftIndex {m n : Nat} (ρ : Fin m → Fin n) : Fin (m + 1) → Fin (n + 1) :=
  Fin.cases 0 (fun i => (ρ i).succ)

private structure Cancels {m n : Nat} (ρ : Fin m → Fin n) (s : Subst n m) : Prop where
  free : ∀ i, s.free i = .free i
  bound : ∀ i, s.bound (ρ i) = .bound i

private theorem Cancels.lift {m n : Nat} {ρ : Fin m → Fin n} {s : Subst n m}
    (h : Cancels ρ s) : Cancels (liftIndex ρ) s.lift where
  free i := by change (s.free i).rename Fin.succ = _; rw [h.free]; rfl
  bound i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · change (s.bound (ρ j)).rename Fin.succ = _
      rw [h.bound]
      rfl

mutual
  private theorem cancelTerm {m n : Nat} {ρ : Fin m → Fin n} {s : Subst n m}
      (h : Cancels ρ s) (t : Term m) : (t.rename ρ).subst s = t :=
    match t with
    | .free i => h.free i
    | .bound i => h.bound i
    | .set a => congrArg Term.set (cancelFormula h.lift a)

  private theorem cancelFormula {m n : Nat} {ρ : Fin m → Fin n} {s : Subst n m}
      (h : Cancels ρ s) (a : Formula m) : (a.rename ρ).subst s = a :=
    match a with
    | .zero | .one => rfl
    | .mem t u => congr (congrArg Formula.mem (cancelTerm h t)) (cancelTerm h u)
    | .all b => congrArg Formula.all (cancelFormula h.lift b)
    | .mul a b => congr (congrArg Formula.mul (cancelFormula h a)) (cancelFormula h b)
    | .meet a b => congr (congrArg Formula.meet (cancelFormula h a)) (cancelFormula h b)
    | .join a b => congr (congrArg Formula.join (cancelFormula h a)) (cancelFormula h b)
    | .imp a b => congr (congrArg Formula.imp (cancelFormula h a)) (cancelFormula h b)
end

theorem instantiateShift {n} (p t : Term n) :
    (p.rename Fin.succ).subst (.single t) = p :=
  cancelTerm ⟨fun _ => rfl, fun _ => rfl⟩ p

mutual
  private def termBound {n} : Term n → Nat
    | .free k => k + 1
    | .bound _ => 0
    | .set a => formulaBound a
  private def formulaBound {n} : Formula n → Nat
    | .mem t u => max (termBound t) (termBound u)
    | .zero | .one => 0
    | .mul a b | .meet a b | .join a b | .imp a b => max (formulaBound a) (formulaBound b)
    | .all a => formulaBound a
end

mutual
  private theorem termFresh {n k} (t : Term n) (h : termBound t ≤ k) :
      t.fresh k = true :=
    match t with
    | .free i => by
      change (!decide (k = i)) = true
      rw [decide_eq_false (Nat.ne_of_gt h)]
      rfl
    | .bound _ => rfl
    | .set a => formulaFresh a h

  private theorem formulaFresh {n k} (a : Formula n) (h : formulaBound a ≤ k) :
      a.fresh k = true :=
    match a with
    | .zero | .one => rfl
    | .all b => formulaFresh b h
    | .mem t u =>
      Bool.and_eq_true_iff.mpr ⟨termFresh t (Nat.le_trans (Nat.le_max_left _ _) h),
        termFresh u (Nat.le_trans (Nat.le_max_right _ _) h)⟩
    | .mul a b | .meet a b | .join a b | .imp a b =>
      Bool.and_eq_true_iff.mpr ⟨formulaFresh a (Nat.le_trans (Nat.le_max_left _ _) h),
        formulaFresh b (Nat.le_trans (Nat.le_max_right _ _) h)⟩
end

private def contextBound (Γ : Context) : Nat :=
  Γ.foldr (fun a k => max (formulaBound a) k) 0

private theorem contextFresh {k} (Γ : Context) (h : contextBound Γ ≤ k) :
    Γ.all (Formula.fresh k) = true := by
  induction Γ with
  | nil => rfl
  | cons a Γ ih =>
    exact Bool.and_eq_true_iff.mpr ⟨formulaFresh a (Nat.le_trans (Nat.le_max_left _ _) h),
      ih (Nat.le_trans (Nat.le_max_right _ _) h)⟩

/-- Choose a name above all free names on both sides of the conclusion of ∀R. -/
def freshEigen (Γ : Context) (b : Body) : {k : Nat // eigenOK k Γ b = true} :=
  ⟨max (contextBound Γ) (formulaBound b),
    Bool.and_eq_true_iff.mpr ⟨contextFresh Γ (Nat.le_max_left _ _), formulaFresh b (Nat.le_max_right _ _)⟩⟩

end MTLSet.Paper
