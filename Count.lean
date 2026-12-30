import MTLSet

/-!
任意の検算。lakefile.toml のあるディレクトリで `lake env lean Count.lean` を実行する。
同じ部分木でも現れるたびに数える。結論を証明するための計算には使わない。
-/
open MTLSet

/-- 交換以外の節点数と交換の回数を返す。 -/
private def countNodes {Γ : Context} {π : Succedent} : Derivation Γ π → Nat × Nat
  | .id _ | .pl _ _ | .zeroL | .oneR => (1, 0)
  | .ex _ h =>
    let (u, v) := countNodes h
    (u, v + 1)
  | .wl _ h | .wr _ h | .zeroR h | .oneL h | .mulL h | .impR h
  | .meetL₁ _ h | .meetL₂ _ h | .joinR₁ _ h | .joinR₂ _ h
  | .allL _ _ h | .allR _ _ _ h | .memL _ _ h | .memR _ _ h =>
    let (u, v) := countNodes h
    (u + 1, v)
  | .cut h k | .mulR h k | .impL h k | .meetR h k | .joinL h k =>
    let (u, v) := countNodes h
    let (x, y) := countNodes k
    (u + x + 1, v + y)

#eval countNodes contradictionTree
