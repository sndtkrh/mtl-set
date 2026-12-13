import MTLSet.Short.Finish

/-!
# MTL_set での空の左辺からの 0 の導出

Short.tree が構成する導出木から、0 の証明可能性と爆発律を得る。
-/
namespace MTLSet

/-- V = U(D) とおき、⇒ V → (V → (V → 0)) に ⇒ V を三回適用する。 -/
def contradictionTree : Derivation [] (some .zero) := Short.tree

/-- 対象体系 MTL_set で 0 が証明可能。 -/
theorem contradiction : Provable .zero := ⟨contradictionTree⟩

/-- 空の右辺で表した同じ帰結。0L とカットする。 -/
def emptyTree : Derivation [] none := .cut contradictionTree .zeroL

/-- 右弱化により、任意の対象言語の式が証明可能。 -/
theorem explosion (A : Fm) : Provable A := ⟨.wr A emptyTree⟩

end MTLSet
