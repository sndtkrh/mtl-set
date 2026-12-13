import MTLSet.Calculus

/-!
# 証明で使う導出の組み立て方
`Seq Γ A` は元の計算の Γ ⇒ A の導出木。
T(A) は ¬A → A、low(A) は A → ¬A。前線形性で A と ¬A を比較する。
-/
namespace MTLSet.Short

abbrev Seq (Γ : Context) (A : Fm) := Derivation Γ (some A)
def sq {n} (A : Formula n) := Formula.mul A A
def fourth {n} (A : Formula n) := sq (sq A)
def T {n} (A : Formula n) := Formula.imp A.neg A
def low {n} (A : Formula n) := Formula.imp A A.neg

variable {A B C X Y : Fm} {Γ : Context}

def swap (d : Seq (A :: B :: Γ) C) : Seq (B :: A :: Γ) C :=
  .ex (.swap _ _ _) d

def thenD (d : Seq Γ A) (e : Seq [A] B) : Seq Γ B :=
  by simpa only [List.append_nil] using Derivation.cut d e

def left (A B : Fm) : Seq [.meet A B] A := .meetL₁ B (.id A)
def half (A : Fm) : Seq [sq A] A := .mulL (.wl [A] (.id A))

/-- A,Γ ⇒ B から T(A),Γ,Γ ⇒ T(B)。Γ は二回必要になる。 -/
def mapT (d : Seq (A :: Γ) B) : Seq (T A :: (Γ ++ Γ)) (T B) :=
  let contra : Seq (B.neg :: Γ) A.neg :=
    .impR (swap (by simpa only [List.append_nil, Formula.neg] using
      Derivation.impL d (.id .zero)))
  .impR (swap (.impL contra d))

def mono (d : Seq [A] B) : Seq [T A] (T B) := mapT d

def casesOf (s : Seq [] (.join X Y)) (l : Seq (X :: Γ) C)
    (h : Seq (Y :: Γ) C) : Seq Γ C :=
  .cut s (.joinL l h)

def pl (A : Fm) : Seq [] (.join (low A) (T A)) := .pl A A.neg

/-- 低い枝では A² が矛盾を与える。 -/
def base (A : Fm) : Seq [sq A, low A] .zero :=
  .mulL (.ex (List.perm_middle (l₁ := [A,A]) (l₂ := [])).symm
    (.impL (Γ := [A]) (Δ := [A]) (.id A) (.impL (.id A) (.id .zero))))

/-- A,Γ ⇒ 0 を二度使い T(A),Γ,Γ ⇒ 0 を得る。 -/
def liftZero (d : Seq (A :: Γ) .zero) : Seq (T A :: (Γ ++ Γ)) .zero :=
  .impL (.impR d) d

/-- Y の直後に仮定を追加する。空のときは導出をそのまま返す。 -/
def weakenAfter (xs : Context) (d : Seq (Y :: Γ) C) : Seq (Y :: (xs ++ Γ)) C :=
  match xs with
  | [] => d
  | x :: rest => .ex List.perm_middle (.wl (x :: rest) d)

/-- 前線形性などの ⇒ X ∨ Y を n 回使い、X を一個ずつ除く。
    右枝 r にはその時点で残っている X の個数を渡す。 -/
def removeWith (s : Seq [] (.join X Y))
    (r : ∀ n, Seq (Y :: (List.replicate n X ++ Γ)) C) :
    (n : Nat) → Seq (List.replicate n X ++ Γ) C → Seq Γ C
  | 0, d => d
  | n+1, d => removeWith s r n (casesOf s d (r n))

/-- Y だけで結論が得られる場合は、右枝の残りの仮定は弱化で補う。 -/
def remove (s : Seq [] (.join X Y)) (r : Seq [Y] C) (n : Nat)
    (d : Seq (List.replicate n X ++ Γ) C) : Seq Γ C :=
  removeWith s (fun k => by
    simpa only [List.append_nil] using weakenAfter (List.replicate k X ++ Γ) r) n d

/-- B と X が n 個あれば矛盾する場合、⇒ X ∨ Y を n 回使い B ⇒ Y とする。 -/
def conclude (n : Nat) (s : Seq [] (.join X Y))
    (d : Seq (B :: List.replicate n X) .zero) : Seq [B] Y :=
  let e : Seq (B :: List.replicate n X) Y := by
    simpa only [List.append_nil] using Derivation.wr Y (Derivation.cut d .zeroL)
  remove s (.id Y) n (.ex List.perm_append_comm e)

/-- 仮定 n 個をそれぞれ二組並べる。 -/
def double (d : Seq Γ A) : Seq (Γ ++ Γ) (sq A) := .mulR d d

/-- ⇒ low(A) ∨ T(A)ⁿ。右の積を n 個の同一性から作り、
前線形性により各仮定を使い切る。 -/
def many (A : Fm) (n : Nat) (h : Seq (List.replicate n (T A)) B) :
    Seq [] (.join (low A) B) :=
  remove (Derivation.pl A.neg A) (.joinR₁ _ (.id _)) n
    (by simpa only [List.append_nil, T] using Derivation.joinR₂ (low A) h)

def eight (A : Fm) := many A 8 (double (double (double (.id (T A)))))

end MTLSet.Short
