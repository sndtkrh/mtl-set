import MTLSet.Paper.Notation
import MTLSet.Paper.Binding

/-!
# §6. The formulas and terms for σ-invariance

In an abstraction or a universal formula, `.bound 0` is the variable just
bound. The shift `rename Fin.succ` keeps the parameters free of that binder.
-/
namespace MTLSet.Paper

variable {n : Nat}

/-- Definition 6.1. σ(t) = {w | H((t ∈ t)²)} with w fresh for t. -/
def sigmaBody (t : Term n) :=
  let v := t.rename Fin.succ
  H ((v ∈ v)²)

def σ (t : Term n) := Term.set (sigmaBody t)

def iterateSigma (v : Tm) : Nat → Tm
  | 0 => v
  | k + 1 => σ (iterateSigma v k)

/-- Definition 6.2. H-guarded membership adds H-self-membership to t ∈ p. -/
def guardedMem (t p : Term n) := (t ∈ p) ∧ H (t ∈ t)
scoped infix:50 " ∈∗ " => guardedMem

def stepAt (p t : Term n) := (t ∈∗ p) ⟶ (σ t ∈∗ p)²
def stepIn (p : Term n) := stepAt (p.rename Fin.succ) (.bound 0)

/-- σ-closure of p. The variable u in ∀u (u ∈∗ p ⟶ (σ(u) ∈∗ p)²) is bound. -/
def σCl (p : Term n) := Formula.all (stepIn p)

/-- σ-invariance of v in p combines the initial point with σ-closure. -/
def σInv (v p : Term n) := (v ∈∗ p) ∧ (σCl p)²

/-- Definition 6.4. The fourfold self-membership set 𝐪 = {u | (u ∈ u)⁴}. -/
def quadrBody : Body :=
  let u : Term 1 := .bound 0
  (u ∈ u)⁴
def quadr : Tm := .set quadrBody
scoped notation "𝐪" => quadr

/-- Definition 6.9. p⁺ = {u | H(σ(u) ∈∗ p)²}. Here we square after applying H. -/
def plusBody (p : Term n) := (H (σ (.bound 0) ∈∗ p.rename Fin.succ))²
def plus (p : Term n) := Term.set (plusBody p)
scoped postfix:max "⁺" => plus

/-! Substitution equations for the rules ∈L, ∈R, ∀L and ∀R. -/
theorem instSigma (t u : Tm) : (sigmaBody t).instantiate u = H ((t ∈ t)²) := by
  let t' := (t.rename Fin.succ).subst (.single u)
  change H ((t' ∈ t')²) = _
  simp only [t', instantiateShift]

theorem instStep (p t : Tm) : (stepIn p).instantiate t = stepAt p t := by
  change stepAt ((p.rename Fin.succ).subst (.single t)) t = _
  rw [instantiateShift]

theorem instQuadr (t : Tm) : quadrBody.instantiate t = (t ∈ t)⁴ := rfl

theorem instPlus (p t : Tm) :
    (plusBody p).instantiate t = (H (σ t ∈∗ p))² := by
  change (H (σ t ∈∗ (p.rename Fin.succ).subst (.single t)))² = _
  rw [instantiateShift]

end MTLSet.Paper
