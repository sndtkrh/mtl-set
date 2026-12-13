import MTLSet.Substitution

/-!
# FLew に前線形性・全称・無制限内包を加えたシークエント計算

左辺は重複を保つリスト。交換は置換で表し、縮約規則は置かない。
右辺は空か式一つ。主式を左辺の先頭に書く規則では、必要に応じて交換を使う。
-/
namespace MTLSet

abbrev Context := List Fm
abbrev Succedent := Option Fm

/-- ∀R の固有変数条件。x が結論の左辺と全称式のいずれにも自由に現れない。 -/
def eigenOK (x : Nat) (Γ : Context) (A : Body) : Bool :=
  Γ.all (Formula.fresh x) && A.fresh x

/-- Γ ⇒ π の有限な導出木。各コンストラクタが最後に適用した規則を表す。 -/
inductive Derivation : Context → Succedent → Type where
  -- 同一性、カット、交換、左右の弱化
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

  -- 定数。空の右辺 none と、式 0 を置いた右辺 some .zero を区別する。
  | zeroL : Derivation [.zero] none
  | zeroR {Γ : Context} :
      Derivation Γ none → Derivation Γ (some .zero)
  | oneL {Γ : Context} {π : Succedent} :
      Derivation Γ π → Derivation (.one :: Γ) π
  | oneR : Derivation [] (some .one)

  -- 乗法的連言 ⊗ と含意 →。二前提規則では左辺を連結する。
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

  -- 加法的連言 ∧ と選言 ∨。二前提規則では同じ Γ を使う。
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

  -- 前線形性は開いた式にも適用できる論理公理。
  | pl (A B : Fm) :
      Derivation [] (some (.prelinearity A B))

  -- 全称。∀L の t は自由変数を含む内包項でもよい。
  | allL (A : Body) (t : Tm) {Γ : Context} {π : Succedent} :
      Derivation (A.instantiate t :: Γ) π → Derivation (.all A :: Γ) π
  | allR (A : Body) (x : Nat) {Γ : Context} :
      eigenOK x Γ A = true → Derivation Γ (some (A.instantiate (.free x))) →
      Derivation Γ (some (.all A))

  -- 所属。A[t/x] と t ∈ {x | A} を左右それぞれの規則で結ぶ。
  | memL (A : Body) (t : Tm) {Γ : Context} {π : Succedent} :
      Derivation (A.instantiate t :: Γ) π →
      Derivation (.mem t (.set A) :: Γ) π
  | memR (A : Body) (t : Tm) {Γ : Context} :
      Derivation Γ (some (A.instantiate t)) →
      Derivation Γ (some (.mem t (.set A)))

/-- Γ ⇒ π を結論とする導出木が存在する。 -/
def Derives (Γ : Context) (π : Succedent) : Prop :=
  Nonempty (Derivation Γ π)

/-- 仮定なしで A が導出できる。 -/
def Provable (A : Fm) : Prop := Derives [] (some A)

end MTLSet
