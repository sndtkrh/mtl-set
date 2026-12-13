import MTLSet.Short.Transform

/-! # 対角化と矛盾の導出 -/
namespace MTLSet.Short

abbrev copies (n : Nat) := List.replicate n f

/-- U(D) の P⁺ への具体化に、変換後の a を二度入れる。 -/
def refuteU : Seq (U D :: copies 6) .zero :=
  .allL (testBody D) (plus P)
    (.impL (Γ := copies 3) (Δ := copies 3) transform (.impL transform (.id .zero)))

def V := U D

/-- 始点での閉性から A, f ⇒ T(x)。 -/
def atStart : Seq [A,f] (T x) :=
  let d : Seq [A,T (.mem D P)] (T x) :=
    .meetL₂ _ (.allL (stepBody P) D (.impL (.id _) (.meetL₂ _ (.id _))))
  swap (.cut (mono (left _ _)) (swap d))

/-- L(V) 三個で x を否定する。二個は F(V) を V にするために、
残りの一個は得られた V 二個と合わせるために使う。 -/
def exclude : Seq [x,low V,low V,low V] .zero :=
  let b := low V
  let d : Seq [F V,b] V := .impL (.id b) (.id V)
  let g : Seq [b,F V,b,F V,b] .zero :=
    .impL (Γ := [F V,b]) (Δ := [F V,b]) d (.impL d (.id .zero))
  let perm : List.Perm [b,F V,b,F V,b] [F V,F V,b,b,b] :=
    (.trans (.swap _ _ _) (.cons _ (List.perm_middle (l₁ := [b,b]) (l₂ := [b]))))
  .memL _ _ (.mulL (.ex perm g))

/-- 同じ文脈から T(x) と ¬V が得られるので、∧R で一つにまとめておく。 -/
def pair : Seq [A,A,f] (.meet (T x) V.neg) :=
  let test : Seq [V,A,A] .zero :=
    .allL (testBody D) P (.impL (Γ := [A]) (Δ := [A]) (.id A) (.impL (.id A) (.id .zero)))
  .meetR (.wl [A] atStart) (.ex List.perm_append_comm (.wl [f] (.impR test)))

/-- T(V) なら ¬V から V が出る。L(V) の枝は T(x) と exclude で閉じる。 -/
def recover : Seq [A,A,f] V :=
  let E := Formula.meet (T x) V.neg
  let right : Seq [T V,E] V := .impL (.meetL₂ _ (.id V.neg)) (.id V)
  let bad : Seq (E :: List.replicate 6 (low V)) .zero :=
    .meetL₁ _ (liftZero exclude)
  let left : Seq (List.replicate 6 (low V) ++ [E]) V :=
    .ex List.perm_append_comm (thenD bad (.wr V .zeroL))
  thenD pair (removeWith (pl V) (fun n => weakenAfter (List.replicate n (low V)) right) 6 left)

/-- V の導出で f を一個、V から 0 への導出で六個使う。 -/
def high : Seq (copies 7) (low A) :=
  .impR (.impR (.cut recover refuteU))

/-- (B → C) を n 個仮定して逆向き C → B を導ければ、前線形性で全て除ける。 -/
def reverseImp (B C : Fm) (n : Nat)
    (d : Seq (List.replicate n (.imp B C)) (.imp C B)) : Seq [] (.imp C B) :=
  remove (.pl B C) (.id _) n (by simpa only [List.append_nil] using d)

def universal : Seq [] V :=
  .allR (testBody D) 0 rfl (reverseImp A.neg A 7 high)

/-- 同じ導出を二度用い、左右をそれぞれ二乗する。 -/
def squareMap {X Y : Fm} (d : Seq [X] Y) : Seq [sq X] (sq Y) :=
  .mulL (.mulR d d)

/-- J(u) = y(u)⁴ は閉性条件 M を満たす。 -/
def witness : Seq [] (M J) :=
  let j : Seq [.mem u J] (fourth (y u)) := .memL _ _ (.id _)
  let z : Seq [Q (y u)] (y (s u)) := .memR _ _ (.id _)
  let intoJ : Seq [fourth (Q (y u))] (.mem (s u) J) :=
    .memR _ _ (squareMap (squareMap z))
  let next := thenD expand (squareMap intoJ)
  let now := mono (thenD (thenD j (half _)) (half _))
  .allR (stepBody J) 1 rfl (.impR (.meetR next now))

/-- F(V) 八個で x の四乗を作り、J の始点と閉性をそろえる。 -/
def atJ : Seq (List.replicate 8 (F V)) (a D J) :=
  let d : Seq [F V,F V] x := .memR diagonal D (double (.id _))
  .meetR (.memR _ _ (double (double d))) (.wl (List.replicate 8 (F V)) witness)

/-- V を J に具体化し、atJ を二度使う。残った F(V) 十六個の仮定を
逆向きの V → L(V) を結論にして除く。 -/
def bound : Seq [] (.imp V (low V)) :=
  let g := List.replicate 8 (F V)
  let d : Seq (V :: (g ++ g)) .zero :=
    .allL (testBody D) J
      (.impL (Γ := g) (Δ := g) atJ (.impL atJ (.id .zero)))
  reverseImp (low V) V 16 (.impR (.impR (.impR (.wl [V,V] d))))

/-- V → (V → (V → 0)) に V を三回適用する。 -/
def tree : Seq [] .zero :=
  .cut bound (.impL universal (.impL universal (.impL universal (.id .zero))))

end MTLSet.Short
