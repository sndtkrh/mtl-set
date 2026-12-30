import MTLSet.Syntax

/-!
# Capture-avoiding substitution

Under a new binder, keep index 0 fixed and increase the indices of outer variables by one.
If the substituted term contains an abstraction, preserve the indices bound within that abstraction.
-/
namespace MTLSet

variable {m n : Nat}

private def underBinder (ρ : Fin m → Fin n) : Fin (m + 1) → Fin (n + 1) :=
  Fin.cases 0 (fun i => (ρ i).succ)

mutual
  /-- Rename references to enclosing binders. -/
  def Term.rename {m n : Nat} (ρ : Fin m → Fin n) : Term m → Term n
    | .free x => .free x
    | .bound i => .bound (ρ i)
    | .set A => .set (A.rename (underBinder ρ))

  def Formula.rename {m n : Nat} (ρ : Fin m → Fin n) : Formula m → Formula n
    | .mem t u => .mem (t.rename ρ) (u.rename ρ)
    | .zero => .zero
    | .one => .one
    | .mul A B => .mul (A.rename ρ) (B.rename ρ)
    | .meet A B => .meet (A.rename ρ) (B.rename ρ)
    | .join A B => .join (A.rename ρ) (B.rename ρ)
    | .imp A B => .imp (A.rename ρ) (B.rename ρ)
    | .all A => .all (A.rename (underBinder ρ))
end

/-- A simultaneous substitution of terms at depth n for variables at depth m. -/
structure Subst (m n : Nat) where
  free  : Nat → Term n
  bound : Fin m → Term n

/-- Lift the substitution under a universal quantifier or an abstraction. -/
def Subst.lift (σ : Subst m n) : Subst (m + 1) (n + 1) where
  free x := (σ.free x).rename Fin.succ
  bound := Fin.cases (.bound 0) (fun i => (σ.bound i).rename Fin.succ)

mutual
  def Term.subst {m n : Nat} (σ : Subst m n) : Term m → Term n
    | .free x => σ.free x
    | .bound i => σ.bound i
    | .set A => .set (A.subst σ.lift)

  def Formula.subst {m n : Nat} (σ : Subst m n) : Formula m → Formula n
    | .mem t u => .mem (t.subst σ) (u.subst σ)
    | .zero => .zero
    | .one => .one
    | .mul A B => .mul (A.subst σ) (B.subst σ)
    | .meet A B => .meet (A.subst σ) (B.subst σ)
    | .join A B => .join (A.subst σ) (B.subst σ)
    | .imp A B => .imp (A.subst σ) (B.subst σ)
    | .all A => .all (A.subst σ.lift)
end

/-- Remove the innermost binder and replace its variable by t. -/
def Subst.single (t : Term n) : Subst (n + 1) n where
  free := .free
  bound := Fin.cases t Term.bound

/-- The substitution A[t/x] used by ∀L, ∀R, ∈L and ∈R. -/
def Formula.instantiate (A : Formula (n + 1)) (t : Term n) : Formula n :=
  A.subst (.single t)

/-- Replace only the free occurrences of x by t. -/
def Subst.replace (x : Nat) (t : Term n) : Subst n n where
  free y := if y = x then t else .free y
  bound := .bound

/-- Make the free occurrences of x refer to the new binder. -/
def Subst.bindFree (x : Nat) : Subst n (n + 1) where
  free y := if y = x then .bound 0 else .free y
  bound i := .bound i.succ

/-- Form ∀x A by binding the variable named x. -/
def Formula.forallVar (x : Nat) (A : Formula n) : Formula n :=
  .all (A.subst (.bindFree x))

/-- Form the abstraction term {x | A} by binding the variable named x. -/
def Term.setOf (x : Nat) (A : Formula n) : Term n :=
  .set (A.subst (.bindFree x))

end MTLSet
