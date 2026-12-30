import MTLSet.Paper.Notation

/-! # §3. Prelinearity as a partial substitute for contraction -/
namespace MTLSet.Paper

variable {A B C X Y Z : Fm} {Γ : Context}

def swap (d : (A :: B :: Γ) ⇒ C) : (B :: A :: Γ) ⇒ C :=
  .ex (.swap _ _ _) d

def cutOne (d : Γ ⇒ A) (e : [A] ⇒ B) : Γ ⇒ B :=
  by simpa only [List.append_nil] using Derivation.cut d e

def andLeft (A B : Fm) : [A ∧ B] ⇒ A := .meetL₁ B (.id A)

def ofSquare (A : Fm) : [A²] ⇒ A := .mulL (.wl [A] (.id A))

def squareRight (d : Γ ⇒ A) : (Γ ++ Γ) ⇒ A² := .mulR d d

/-- Lemma 3.1. Proof by cases with a common context Γ. In each branch
one copy moves into Γ. The other premise acquires it by left weakening. -/
def removeCopies (n m : Nat) (s : [] ⇒ X ∨ Y)
    (dx : ([X]₍n₎ ++ Γ) ⇒ Z)
    (dy : ([Y]₍m₎ ++ Γ) ⇒ Z) : Γ ⇒ Z := by
  induction n generalizing m Γ with
  | zero => exact dx
  | succ n ihX =>
    induction m generalizing Γ with
    | zero => exact dy
    | succ m ihY =>
      have x : (X :: Γ) ⇒ Z :=
        ihX (m + 1)
          (by rw [List.replicate_succ', List.append_assoc] at dx; exact dx)
          (.ex List.perm_middle.symm (.wl [X] dy))
      have y : (Y :: Γ) ⇒ Z :=
        ihY (.ex List.perm_middle.symm (.wl [Y] dx))
          (by rw [List.replicate_succ', List.append_assoc] at dy; exact dy)
      exact .cut s (.joinL x y)

/-- The L(A) branch of Proposition 3.2 uses both copies of A. -/
def lowZero (A : Fm) : [L A, A, A] ⇒ 0 :=
  .impL (Γ := [A]) (Δ := [A]) (.id A) (.impL (.id A) (.id 0))

/-- Proposition 3.2. Prelinearity as a partial substitute for contraction. -/
def twoCopies (h : H A ⊩ B) : [A, A] ⇒ B :=
  removeCopies h.count 1 (.pl (¬A) A)
    (.ex List.perm_append_comm (.wl [A, A] h.derivation))
    (cutOne (lowZero A) (.wr B .zeroL))

/-- Corollary 3.3. Two applications of →R discharge the two copies of A. -/
def lowOfHigh (h : H A ⊩ 0) : [] ⇒ L A :=
  .impR (.impR (twoCopies h))

/-- Lemma 3.4 (1). Applying H on both sides doubles the remaining context. -/
def liftH (d : (A :: Γ) ⇒ B) : (H A :: (Γ ++ Γ)) ⇒ H B :=
  let contra : ((¬B) :: Γ) ⇒ ¬A :=
    .impR (swap (by simpa only [List.append_nil, Formula.neg] using
      Derivation.impL d (.id .zero)))
  .impR (swap (.impL contra d))

/-- Monotonicity of H is the empty-context case of (1). -/
def monoH (d : [A] ⇒ B) : [H A] ⇒ H B := liftH d

/-- Lemma 3.4 (2). When the conclusion is 0 it can remain unchanged. -/
def liftZero (d : (A :: Γ) ⇒ 0) : (H A :: (Γ ++ Γ)) ⇒ 0 :=
  .impL (.impR d) d

/-- The L(A) branch of Proposition 3.5 uses exactly 2^m copies of L(A). -/
def iteratedLow (m : Nat) (A : Fm) :
    (iterateH m A² :: [L A]₍2 ^ m₎) ⇒ 0 :=
  match m with
  | 0 => .mulL (.ex (List.perm_middle (l₁ := [A, A]) (l₂ := [])).symm (lowZero A))
  | k + 1 => by
    rw [Nat.pow_succ, Nat.mul_two, ← List.replicate_append_replicate]
    exact liftZero (iteratedLow k A)

/-- Proposition 3.5. Extend Proposition 3.2 to Hᵐ(A²) for every m. -/
def powerOfHigh (m : Nat) (h : H A ⊩ B) : [iterateH m A²] ⇒ B :=
  removeCopies h.count (2 ^ m) (.pl (¬A) A)
    (.ex List.perm_append_comm (.wl [iterateH m A²] h.derivation))
    (.ex List.perm_append_comm (cutOne (iteratedLow m A) (.wr B .zeroL)))

end MTLSet.Paper
