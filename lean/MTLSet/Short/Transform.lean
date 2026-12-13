import MTLSet.Short.Diagonal

/-! # 閉性の移送。P⁺(u) は Q(P(s(u))) と定めた。 -/
namespace MTLSet.Short

/-- g,h,h ⇒ Z を g,h² ⇒ Z にまとめる。 -/
def bundle {g h Z : Fm} (d : Seq [g,h,h] Z) : Seq [g,sq h] Z :=
  swap (.mulL (.ex (List.perm_middle (l₁ := [h,h]) (l₂ := [])).symm d))

/-- g,h ⇒ Z から h²,g,g ⇒ Z²。二つの h を先頭に集めて積左を使う。 -/
def squarePair {g h Z : Fm} (d : Seq [g,h] Z) : Seq [sq h,g,g] (sq Z) :=
  .mulL (.ex (List.Perm.trans (.cons g (.swap _ _ _)) (List.perm_append_comm (l₁ := [g,g]) (l₂ := [h,h])))
    (.mulR d d))

/-- M(P) の u := s(u) での具体化。 -/
def stepS {Z : Fm}
    (d : Seq [.meet (sq (.mem (s (s u)) P)) (T (y (s u)))] Z) : Seq [A,H] Z :=
  .meetL₂ _ (.allL (stepBody P) (s u) (.impL (.id H) d))

/-- T(a), H² ⇒ P⁺(s(u))。 -/
def forward : Seq [f,sq H] (.mem (s u) (plus P)) :=
  let d := stepS (left _ _)
  .memR _ _ (bundle (mapT d))

/-- T(a), H² ⇒ T(y(u))。先の点での条件を T 三段から一段へ戻す。 -/
def back : Seq [f,sq H] (T (y u)) :=
  let d := stepS (Derivation.meetL₂ _ (.id (T (y (s u)))))
  thenD (bundle (mapT d)) reflect

/-- 二つの後件で同じ左辺を使えるのは ∧R による。 -/
def closure : Seq [f,f] (M (plus P)) :=
  let weaker : Seq [fourth H,f,f] (T (y u)) :=
    .mulL (.wl [sq H] (swap (.wl [f] (swap back))))
  .allR (stepBody (plus P)) 1 rfl
    (.impR (.cut threshold (.meetR (squarePair forward) weaker)))

/-- 始点への具体化から T(a),T(P(D)),T(P(D)) ⇒ Q(P(s(D)))。 -/
def first : Seq [f,f,f] (.mem D (plus P)) :=
  let d : Seq [A,T (.mem D P)] (sq (.mem (s D) P)) :=
    .meetL₂ _ (.allL (stepBody P) D (.impL (.id _) (.meetL₁ _ (.id _))))
  let p : Seq [f] (T (.mem D P)) := mono (left _ _)
  let point : Seq [A,f] (sq (.mem (s D) P)) := swap (.cut p (swap d))
  .memR _ _ (mapT point)

/-- T(a_D(P)) 三個から、変換した述語の始点と閉性を得る。 -/
def transform : Seq [f,f,f] (a D (plus P)) :=
  .meetR first (.wl [f] closure)

end MTLSet.Short
