import MTLSet.Substitution

/-!
# FLew with prelinearity, universal quantification and unrestricted comprehension

The antecedent is a list that preserves multiplicities. Exchange permits any permutation. There is no contraction rule.
The succedent is empty or consists of one formula. Use exchange to move a principal formula to the front when needed.
-/
namespace MTLSet

abbrev Context := List Fm
abbrev Succedent := Option Fm

/-- The eigenvariable condition for ∀R requires x to occur free in neither Γ nor the universal formula. -/
def eigenOK (x : Nat) (Γ : Context) (A : Body) : Bool :=
  Γ.all (Formula.fresh x) && A.fresh x

/-- A finite derivation of Γ ⇒ π. Each constructor represents the last inference rule applied. -/
inductive Derivation : Context → Succedent → Type where
  -- Identity, cut, exchange, and left and right weakening.
  | id (A : Fm) : Derivation [A] (some A)
  | cut {Γ Δ : Context} {π : Succedent} {A : Fm} :
      Derivation Γ (some A) → Derivation (A :: Δ) π →
      Derivation (Γ ++ Δ) π
  | ex {Γ Δ : Context} {π : Succedent} :
      List.Perm Γ Δ → Derivation Γ π → Derivation Δ π
  | wl (Γ : Context) {Δ : Context} {π : Succedent} :
      Derivation Δ π → Derivation (Γ ++ Δ) π
  | wr (B : Fm) {Γ : Context} :
      Derivation Γ none → Derivation Γ (some B)

  -- Constants. The empty succedent is none. A succedent consisting of 0 is some .zero.
  | zeroL : Derivation [.zero] none
  | zeroR {Γ : Context} :
      Derivation Γ none → Derivation Γ (some .zero)
  | oneL {Γ : Context} {π : Succedent} :
      Derivation Γ π → Derivation (.one :: Γ) π
  | oneR : Derivation [] (some .one)

  -- Multiplicative conjunction and implication. The rules ·R and →L concatenate the contexts.
  | mulL {Γ : Context} {π : Succedent} {A B : Fm} :
      Derivation (A :: B :: Γ) π → Derivation (.mul A B :: Γ) π
  | mulR {Γ Δ : Context} {A B : Fm} :
      Derivation Γ (some A) → Derivation Δ (some B) →
      Derivation (Γ ++ Δ) (some (.mul A B))
  | impL {Γ Δ : Context} {π : Succedent} {A B : Fm} :
      Derivation Γ (some A) → Derivation (B :: Δ) π →
      Derivation (.imp A B :: (Γ ++ Δ)) π
  | impR {Γ : Context} {A B : Fm} :
      Derivation (A :: Γ) (some B) → Derivation Γ (some (.imp A B))

  -- Additive conjunction and disjunction. The rules ∧R and ∨L use the same Γ in both premises.
  | meetL₁ (B : Fm) {Γ : Context} {π : Succedent} {A : Fm} :
      Derivation (A :: Γ) π → Derivation (.meet A B :: Γ) π
  | meetL₂ (A : Fm) {Γ : Context} {π : Succedent} {B : Fm} :
      Derivation (B :: Γ) π → Derivation (.meet A B :: Γ) π
  | meetR {Γ : Context} {A B : Fm} :
      Derivation Γ (some A) → Derivation Γ (some B) →
      Derivation Γ (some (.meet A B))
  | joinL {Γ : Context} {π : Succedent} {A B : Fm} :
      Derivation (A :: Γ) π → Derivation (B :: Γ) π →
      Derivation (.join A B :: Γ) π
  | joinR₁ (B : Fm) {Γ : Context} {A : Fm} :
      Derivation Γ (some A) → Derivation Γ (some (.join A B))
  | joinR₂ (A : Fm) {Γ : Context} {B : Fm} :
      Derivation Γ (some B) → Derivation Γ (some (.join A B))

  -- The axiom of prelinearity also applies to formulas with free variables.
  | pl (A B : Fm) :
      Derivation [] (some (.prelinearity A B))

  -- Universal quantification. In ∀L, t may be an abstraction term with free variables.
  | allL (A : Body) (t : Tm) {Γ : Context} {π : Succedent} :
      Derivation (A.instantiate t :: Γ) π → Derivation (.all A :: Γ) π
  | allR (A : Body) (x : Nat) {Γ : Context} :
      eigenOK x Γ A = true → Derivation Γ (some (A.instantiate (.free x))) →
      Derivation Γ (some (.all A))

  -- The membership rules replace A[t/x] by t ∈ {x | A} on the left or right.
  | memL (A : Body) (t : Tm) {Γ : Context} {π : Succedent} :
      Derivation (A.instantiate t :: Γ) π →
      Derivation (.mem t (.set A) :: Γ) π
  | memR (A : Body) (t : Tm) {Γ : Context} :
      Derivation Γ (some (A.instantiate t)) →
      Derivation Γ (some (.mem t (.set A)))

/-- There is a derivation with conclusion Γ ⇒ π. -/
def Derives (Γ : Context) (π : Succedent) : Prop :=
  Nonempty (Derivation Γ π)

/-- A is derivable without assumptions. -/
def Provable (A : Fm) : Prop := Derives [] (some A)

end MTLSet
