/-!
# Syntax of MTL_set

`n` counts the enclosing binders. Free variables have names and bound variables have indices.
Universal quantification and abstraction each bind one variable. Index 0 refers to the innermost binder.
-/
namespace MTLSet

mutual
  /-- Set terms. The body of an abstraction term may be any formula. -/
  inductive Term : Nat → Type where
    | free  {n} : Nat → Term n
    | bound {n} : Fin n → Term n
    | set   {n} : Formula (n + 1) → Term n
    deriving Repr, DecidableEq

  /-- Membership is the only predicate symbol in the language of sets. -/
  inductive Formula : Nat → Type where
    | mem  {n} : Term n → Term n → Formula n
    | zero {n} : Formula n
    | one  {n} : Formula n
    | mul  {n} : Formula n → Formula n → Formula n  -- ·
    | meet {n} : Formula n → Formula n → Formula n  -- ∧
    | join {n} : Formula n → Formula n → Formula n  -- ∨
    | imp  {n} : Formula n → Formula n → Formula n  -- →
    | all  {n} : Formula (n + 1) → Formula n
    deriving Repr, DecidableEq
end

/-- A top-level term, possibly with free variables. -/
abbrev Tm := Term 0
/-- A formula that can appear in a sequent, possibly with free variables. -/
abbrev Fm := Formula 0
/-- The body of a top-level universal formula or abstraction term. -/
abbrev Body := Formula 1

def Formula.neg {n} (A : Formula n) : Formula n := .imp A .zero

def Formula.equiv {n} (A B : Formula n) : Formula n :=
  .meet (.imp A B) (.imp B A)

def Formula.prelinearity {n} (A B : Formula n) : Formula n :=
  .join (.imp A B) (.imp B A)

mutual
  /-- Check that x does not occur free in the term, including in the bodies of abstractions. -/
  def Term.fresh {n} (x : Nat) : Term n → Bool
    | .free y => x != y
    | .bound _ => true
    | .set A => A.fresh x

  /-- Check that x does not occur free in the formula. Bound indices cannot clash with the name x. -/
  def Formula.fresh {n} (x : Nat) : Formula n → Bool
    | .mem t u => t.fresh x && u.fresh x
    | .zero | .one => true
    | .mul A B | .meet A B | .join A B | .imp A B => A.fresh x && B.fresh x
    | .all A => A.fresh x
end

end MTLSet
