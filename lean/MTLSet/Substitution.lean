import MTLSet.Syntax

/-!
# 変数捕獲を避ける代入

束縛子の下に入るたびに、新しい添字 0 を保存して、それまでの外側の添字を
一つ増やす。代入項が内包を含むときは、その内包自身が束縛する添字を保存する。
-/
namespace MTLSet

variable {m n : Nat}

private def underBinder (ρ : Fin m → Fin n) : Fin (m + 1) → Fin (n + 1) :=
  Fin.cases 0 (fun i => (ρ i).succ)

mutual
  /-- 外側の束縛子への参照を付け替える。 -/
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

/-- 深さ m の変数を深さ n の項で同時に置き換える指定。 -/
structure Subst (m n : Nat) where
  free  : Nat → Term n
  bound : Fin m → Term n

/-- 全称量化子と内包のどちらの下でも、同じ操作で代入を持ち上げる。 -/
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

/-- 直近の束縛子を取り除き、対応する変数を t にする。 -/
def Subst.single (t : Term n) : Subst (n + 1) n where
  free := .free
  bound := Fin.cases t Term.bound

/-- ∀L, ∀R, ∈L, ∈R で共通に使う本体の代入 A[t/x]。 -/
def Formula.instantiate (A : Formula (n + 1)) (t : Term n) : Formula n :=
  A.subst (.single t)

/-- 自由変数 x だけを t に置き換える。 -/
def Subst.replace (x : Nat) (t : Term n) : Subst n n where
  free y := if y = x then t else .free y
  bound := .bound

/-- 自由変数 x を、新たに導入する束縛子への参照に変える。 -/
def Subst.bindFree (x : Nat) : Subst n (n + 1) where
  free y := if y = x then .bound 0 else .free y
  bound i := .bound i.succ

/-- 名前を使って ∀x A を組み立てる。 -/
def Formula.forallVar (x : Nat) (A : Formula n) : Formula n :=
  .all (A.subst (.bindFree x))

/-- 名前を使って内包項 {x | A} を組み立てる。 -/
def Term.setOf (x : Nat) (A : Formula n) : Term n :=
  .set (A.subst (.bindFree x))

end MTLSet
