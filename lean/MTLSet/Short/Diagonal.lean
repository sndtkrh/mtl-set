import MTLSet.Short.Rules

/-!
# 一つの閉性条件だけを使う対角集合

y(u) = u ∈ u。Q(A) = T(A²) とおき、項 s(u) と P⁺ で同じ操作を行う。
条件 M(P) はすべての u に対して T(P(u)) → (P(s(u))² ∧ T(y(u))) を要求する。
-/
namespace MTLSet.Short
variable {n : Nat}

def Q (A : Formula n) := T (sq A)
def y (u : Term n) := Formula.mem u u
def s (u : Term n) := Term.set (Q (y (u.rename Fin.succ)))
def plus (p : Term n) := Term.set (Q (.mem (s (.bound 0)) (p.rename Fin.succ)))
def J : Tm := .set (fourth (y (.bound 0)))

def step (p u : Term n) : Formula n :=
  .imp (T (.mem u p)) (.meet (sq (.mem (s u) p)) (T (y u)))

def stepBody (p : Term n) := step (p.rename Fin.succ) (.bound 0)
def M (p : Term n) := Formula.all (stepBody p)
def a (v p : Term n) := Formula.meet (.mem v p) (M p)

/-- U(v) = ∀P (a_v(P) → ¬a_v(P))。 -/
def testBody (v : Term n) := low (a (v.rename Fin.succ) (.bound 0))
def U (v : Term n) := Formula.all (testBody v)

/-- D 自身を代入すると、x = D ∈ D の本体は F(U(D))²。 -/
def F (B : Formula n) := Formula.imp (low B) B
def diagonal : Body := sq (F (U (.bound 0)))
def D : Tm := .set diagonal
def x := y D

-- 二つの固有変数
def P : Tm := .free 0
def u : Tm := .free 1
def A := a D P
def f := T A
def H := T (.mem (s u) P)

/- 以下の三つはいずれも T を m 回適用した X² から T(X) の n 乗を得る。
   X と ¬X の比較で、低い側を最大 2^m 回、高い側を n 回使う。
   式の途中の所属を memL で直接開く。 -/

/-- (m,n) = (2,4)。P⁺(u) を開くと Q(P(s(u)))。 -/
def threshold : Seq [T (.mem u (plus P))] (fourth H) :=
  let B := Formula.mem (s u) P
  let d : Seq [.mem u (plus P),low B,low B] .zero :=
    .memL _ _ (liftZero (base B))
  conclude 4 (many B 4 (double (double (.id H)))) (liftZero d)

/-- (m,n) = (3,1)。低い側で 0 まで落とす代わりに Q(B) ⇒ T(B) を使う。
    外側の T を二段だけ外すので L(B) は 4+2 個で足りる。 -/
def reflect : Seq [T (T (y (s u)))] (T (y u)) :=
  let B := y u
  let d : Seq [y (s u),low B,low B] .zero := .memL _ _ (liftZero (base B))
  let inner : Seq [y (s u)] (T B) := .memL _ _ (mono (half B))
  let h : Seq [T (y (s u)),low B,low B] (T B) :=
    .impL (Γ := [low B,low B]) (.impR d) inner
  let g : Seq (T (T (y (s u))) :: List.replicate 6 (low B)) (T B) :=
    .impL (Γ := List.replicate 4 (low B)) (Δ := [low B,low B]) (.impR (liftZero d)) h
  remove (pl B) (.id _) 6 (.ex List.perm_append_comm g)

/-- (m,n) = (1,8)。J(u) を開くと (y(u)²)²。 -/
def expand : Seq [T (.mem u J)] (sq (fourth (Q (y u)))) :=
  let B := sq (y u)
  let d : Seq [.mem u J,low B] .zero := .memL _ _ (base B)
  conclude 2 (eight B) (liftZero d)

end MTLSet.Short
