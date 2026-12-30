import MTLSet.Paper.Definitions
import MTLSet.Paper.Prelinearity

/-!
# §6. Constructing a formula for σ-invariance

The three conditions hold for arbitrary terms. Condition 3 uses a fixed
set 𝐪. In Condition 2 the term p⁺ depends only on the parameter p.
-/
namespace MTLSet.Paper

/-! ## 6.1. The initial point and closure (Condition 1) -/

/-- Definition 6.1. Taking u = σ(t) gives the first sequent in (5). -/
def ofMemSigma (t u : Tm) : [u ∈ σ t] ⇒ H ((t ∈ t)²) :=
  .memL (sigmaBody t) u (by rw [instSigma]; exact .id _)

/-- The converse sequent in (5), again for any u. -/
def memSigma (t u : Tm) : [H ((t ∈ t)²)] ⇒ u ∈ σ t :=
  .memR (sigmaBody t) u (by rw [instSigma]; exact .id _)

/-- Proposition 6.3. The initial point gives H-self-membership. -/
def condition1 (v p : Tm) : [σInv v p] ⇒ H (v ∈ v) :=
  .meetL₁ _ (.meetL₂ _ (.id _))

/-- Equation (6). Instantiate σ-closure at t. In Proposition 6.11 the term
t = σ(u) contains a free variable and cannot be used in Ł_set⁻. -/
def closureStep (p t : Tm) : [σCl p, t ∈∗ p] ⇒ (σ t ∈∗ p)² :=
  .allL (stepIn p) t (by rw [instStep]; exact .impL (.id (t ∈∗ p)) (.id _))

/-- One more copy of σInv supplies σ-closure for the next term. -/
def guardedMemIterate (v p : Tm) : (n : Nat) →
    [σInv v p]₍n + 1₎ ⇒ iterateSigma v n ∈∗ p
  | 0 => andLeft _ _
  | n + 1 => by
    let closed : [σInv v p] ⇒ σCl p := .meetL₂ _ (ofSquare _)
    let step := Derivation.cut closed (closureStep p (iterateSigma v n))
    rw [List.replicate_succ']
    exact cutOne (.cut (guardedMemIterate v p n) (swap step)) (ofSquare _)

/-- Each term σⁿ(v) of the sequence belongs to p. For a variable v, the
second and later steps require instances of ∀L unavailable in Ł_set⁻. -/
def memIterate (v p : Tm) (n : Nat) : [σInv v p]₍n + 1₎ ⇒ iterateSigma v n ∈ p :=
  cutOne (guardedMemIterate v p n) (andLeft _ _)

/-! ## 6.2. The fourfold self-membership set (Condition 3) -/

def squareBoth {A B : Fm} (d : [A] ⇒ B) : [A²] ⇒ B² :=
  .mulL (squareRight d)

/-- Lemma 6.5. H-guarded membership in 𝐪 gives fourfold self-membership. -/
def ofGuardedMemQuadr (t : Tm) : [t ∈∗ 𝐪] ⇒ (t ∈ t)⁴ :=
  .meetL₁ _ (.memL quadrBody t (by rw [instQuadr]; exact .id _))

/-- Lemma 6.5, converse. One of the four factors suffices for H(t ∈ t). -/
def guardedMemQuadr (t : Tm) : [(t ∈ t)⁴] ⇒ t ∈∗ 𝐪 :=
  .meetR (.memR quadrBody t (by rw [instQuadr]; exact .id _))
    (.impR (.wl [_] (.mulL (.wl [_] (ofSquare _)))))

/-- Lemma 6.6. Use Proposition 3.5 at m = 0 to obtain the eight factors
needed for two copies of H-guarded membership in 𝐪. -/
def quadrClosed : [] ⇒ σCl 𝐪 :=
  let t : Tm := .free 2
  let eight := powerOfHigh (A := (t ∈ t)²) 0
    ⟨8, squareRight (squareRight (squareRight (.id _)))⟩
  let next := squareBoth (squareBoth (squareBoth (memSigma t (σ t))))
  let finish := squareBoth (guardedMemQuadr (σ t))
  let step := cutOne (cutOne (ofGuardedMemQuadr t) eight) (cutOne next finish)
  .allR (stepIn 𝐪) 2 rfl (by rw [instStep]; exact .impR step)

/-- Proposition 6.7. All four assumptions are used at the initial point.
The σ-closure of 𝐪 needs no assumptions. -/
def condition3 (v : Tm) : [v ∈ v]₍4₎ ⇒ σInv v 𝐪 :=
  .meetR (cutOne (squareRight (squareRight (.id (v ∈ v)))) (guardedMemQuadr v))
    (.wl [v ∈ v]₍4₎ (squareRight quadrClosed))

/-! ## 6.3. Applying H twice to the closure step -/

private def squareLeft {X Y Z : Fm} (d : [X, Y, Y] ⇒ Z) : [Y², X] ⇒ Z :=
  .mulL (.ex (List.perm_append_comm (l₁ := [X]) (l₂ := [Y, Y])) d)

/-- Lemma 6.8. The two applications of Lemma 3.4 double the assumptions
σCl(p) and H(t ∈∗ p), respectively. Then use Proposition 3.5 at m = 2. -/
def transfer (v p t : Tm) :
    [H (σInv v p), (H (t ∈∗ p))²] ⇒ (H (σ t ∈∗ p))⁴ :=
  let B := t ∈∗ p
  let C := σ t ∈∗ p
  let first : [σInv v p, H B] ⇒ H (C²) :=
    .meetL₂ _ (squareLeft (liftH (swap (closureStep p t))))
  let second : [H (σInv v p), (H B)²] ⇒ H (H (C²)) :=
    swap (squareLeft (liftH first))
  cutOne second (powerOfHigh (A := C) 2 ⟨4, squareRight (squareRight (.id _))⟩)

/-! ## 6.4. Constructing p⁺ (Condition 2) -/

/-- Lemma 6.10, first sequent. Unfold membership in p⁺. -/
def ofGuardedMemPlus (p t : Tm) : [t ∈∗ p⁺] ⇒ (H (σ t ∈∗ p))² :=
  .meetL₁ _ (.memL (plusBody p) t (by rw [instPlus]; exact .id _))

/-- Lemma 6.10, second sequent. Apply monotonicity twice to (5), then
Proposition 3.5 at m = 3, to recover H-self-membership of t. -/
def guardedMemPlus (p t : Tm) : [(H (σ t ∈∗ p))²] ⇒ t ∈∗ p⁺ :=
  let next : [σ t ∈∗ p] ⇒ H (σ t ∈ σ t) := .meetL₂ _ (.id _)
  let back := cutOne (monoH (monoH (ofMemSigma t (σ t))))
    (powerOfHigh (A := t ∈ t) 3 ⟨1, .id _⟩)
  let here := cutOne (monoH next) back
  .meetR (.memR (plusBody p) t (by rw [instPlus]; exact .id _))
    (cutOne (ofSquare _) here)

/-- Equation (7). Apply Lemma 6.10 twice after Lemma 6.8. -/
def plusStep (v p t : Tm) :
    [H (σInv v p), (H (t ∈∗ p))²] ⇒ (t ∈∗ p⁺)² :=
  cutOne (transfer v p t) (squareBoth (guardedMemPlus p t))

/-- Proposition 6.11, initial point. Take t = v in (7). -/
def plusInitial (v p : Tm) : [H (σInv v p)]₍3₎ ⇒ v ∈∗ p⁺ :=
  let start : [H (σInv v p)] ⇒ H (v ∈∗ p) := monoH (andLeft _ _)
  let pair := Derivation.cut (squareRight start) (swap (plusStep v p v))
  cutOne pair (ofSquare _)

/-- Proposition 6.11, σ-closure. Take t = σ(u) in (7) with u fresh.
The use of ∀L in (6) is forbidden in Ł_set⁻ because σ(u) is an
abstraction term containing the free variable u. -/
def plusClosed (v p : Tm) : [H (σInv v p)] ⇒ σCl p⁺ :=
  let k := freshEigen [H (σInv v p)] (stepIn p⁺)
  let u : Tm := .free k.val
  let step := Derivation.cut (ofGuardedMemPlus p u) (swap (plusStep v p (σ u)))
  .allR (stepIn p⁺) k.val k.property (by rw [instStep]; exact .impR step)

/-- Proposition 6.11. Use the same three assumptions for the initial point
and the square of the closure formula. The same p⁺ works for every v. -/
def condition2 (v p : Tm) : [H (σInv v p)]₍3₎ ⇒ σInv v p⁺ :=
  .meetR (plusInitial v p) (.wl [H (σInv v p)] (squareRight (plusClosed v p)))

end MTLSet.Paper
