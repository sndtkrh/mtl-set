import MTLSet
import Lean.Data.Json
import Std.Data.HashMap

/-!
# 短い証明木の書き出し

`lake env lean --run Export.lean [出力先]` で実行する。
式と節点を子から順に登録し、同一のものは一つの番号を共有する。
ビューアの左辺は多重集合なので、交換だけの節点は省く。
-/
open Lean MTLSet

namespace Export

structure Tables where
  expr : Array Json := #[]
  nodes : Array Json := #[]
  ids : Std.HashMap Json Nat := {}

abbrev Save := StateM Tables Nat

-- 式は配列、節点はオブジェクトなので、キーは衝突しない。
def intern (row : Json) : Save := do
  let db ← get
  if let some i := db.ids[row]? then return i
  let isExpr := match row with | .arr _ => true | _ => false
  let i := if isExpr then db.expr.size else db.nodes.size
  modify fun s => { s with ids := s.ids.insert row i }
  if isExpr then modify fun s => { s with expr := s.expr.push row }
  else modify fun s => { s with nodes := s.nodes.push row }
  return i

def binary (tag : String) (a b : Nat) : Save :=
  intern (.arr #[.str tag, toJson a, toJson b])

mutual
  def term {n} : Term n → Save
    | .free x =>
      let name := match x with | 0 => "P" | 1 => "u" | k => s!"x{k}"
      intern (.arr #[.str "var", .str name])
    | .bound i => intern (.arr #[.str "b", toJson i.val])
    | .set A => do intern (.arr #[.str "set", toJson (← formula A)])

  def formula {n} : Formula n → Save
    | .zero => intern (.arr #[.str "zero"])
    | .one => intern (.arr #[.str "one"])
    | .mem t u => do binary "in" (← term t) (← term u)
    | .all A => do intern (.arr #[.str "all", toJson (← formula A)])
    | .mul A B => do binary "mul" (← formula A) (← formula B)
    | .meet A B => do binary "and" (← formula A) (← formula B)
    | .join A B => do binary "or" (← formula A) (← formula B)
    | .imp A B => do binary "imp" (← formula A) (← formula B)
end

def node (Γ : Context) (π : Succedent) (rule : String) (pre : List Nat)
    (arg : Option Nat := none) : Save := do
  let ctx := (← Γ.mapM formula).mergeSort
  let out ← π.mapM formula
  let fields := [("rule", toJson rule), ("ctx", toJson ctx),
                 ("out", toJson out), ("pre", toJson pre)]
  intern (.mkObj (fields ++ arg.toList.map fun i => ("arg", toJson i)))

-- 主式が左辺の先頭にある規則。
def leftNode (Γ : Context) (π : Succedent) (rule : String) (pre : List Nat) : Save := do
  node Γ π rule pre (← Γ.head?.mapM formula)

def visit {Γ π} (d : Derivation Γ π) : Save :=
  match d with
  | .ex _ h => visit h
  | .id _ => node Γ π "id" []
  | .pl _ _ => node Γ π "PL" []
  | .zeroL => node Γ π "zeroL" []
  | .oneR => node Γ π "oneR" []
  | .zeroR h => do node Γ π "WR" [← visit h]
  | .oneL h | .wl _ h => do node Γ π "WL" [← visit h]
  | .wr _ h => do node Γ π "WR" [← visit h]
  | .cut h k => do node Γ π "cut" [← visit h, ← visit k]
  | .impL h k => do leftNode Γ π "impL" [← visit h, ← visit k]
  | .impR h => do node Γ π "impR" [← visit h]
  | .mulL h => do leftNode Γ π "mulL" [← visit h]
  | .mulR h k => do node Γ π "mulR" [← visit h, ← visit k]
  | .meetL₁ _ h => do leftNode Γ π "andL1" [← visit h]
  | .meetL₂ _ h => do leftNode Γ π "andL2" [← visit h]
  | .meetR h k => do node Γ π "andR" [← visit h, ← visit k]
  | .joinL h k => do leftNode Γ π "orL" [← visit h, ← visit k]
  | .joinR₁ _ h => do node Γ π "orR1" [← visit h]
  | .joinR₂ _ h => do node Γ π "orR2" [← visit h]
  | .allL _ t h => do node Γ π "allL" [← visit h] (some (← term t))
  | .allR _ x _ h => do node Γ π "allR" [← visit h] (some (← term (.free x : Tm)))
  | .memL _ _ h => do leftNode Γ π "inL" [← visit h]
  | .memR _ _ h => do node Γ π "inR" [← visit h]

end Export

def main (args : List String) : IO Unit := do
  let path := args.headD ".lake/short-raw.json"
  let (root, db) := (Export.visit MTLSet.contradictionTree).run {}
  let data := Json.mkObj [("expr", .arr db.expr), ("nodes", .arr db.nodes), ("root", toJson root)]
  IO.FS.writeFile path (data.compress ++ "\n")
  IO.println s!"{path}   {db.expr.size} expressions, {db.nodes.size} nodes, root #{root}"
