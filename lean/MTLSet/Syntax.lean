/-!
# MTL_set の構文

`n` は外側の束縛子の数。自由変数の名前と束縛変数の添字を区別する。
全称量化子と内包はともに変数を一つ束縛し、添字 0 が最も近い束縛子を指す。
-/
namespace MTLSet

mutual
  /-- 集合項。内包の本体には任意の論理式を許す。 -/
  inductive Term : Nat → Type where
    | free  {n} : Nat → Term n
    | bound {n} : Fin n → Term n
    | set   {n} : Formula (n + 1) → Term n
    deriving Repr, DecidableEq

  /-- 集合の言語では所属が唯一の原子述語。 -/
  inductive Formula : Nat → Type where
    | mem  {n} : Term n → Term n → Formula n
    | zero {n} : Formula n
    | one  {n} : Formula n
    | mul  {n} : Formula n → Formula n → Formula n  -- ⊗
    | meet {n} : Formula n → Formula n → Formula n  -- ∧
    | join {n} : Formula n → Formula n → Formula n  -- ∨
    | imp  {n} : Formula n → Formula n → Formula n  -- →
    | all  {n} : Formula (n + 1) → Formula n
    deriving Repr, DecidableEq
end

/-- 最上位の項。自由変数があってもよい。 -/
abbrev Tm := Term 0
/-- シークエントに置ける式。自由変数があってもよい。 -/
abbrev Fm := Formula 0
/-- 最上位の全称式と内包項の本体。 -/
abbrev Body := Formula 1

def Formula.neg {n} (A : Formula n) : Formula n := .imp A .zero

def Formula.equiv {n} (A B : Formula n) : Formula n :=
  .meet (.imp A B) (.imp B A)

def Formula.prelinearity {n} (A B : Formula n) : Formula n :=
  .join (.imp A B) (.imp B A)

mutual
  /-- 自由変数 x が項に出現しないか。内包の本体も調べる。 -/
  def Term.fresh {n} (x : Nat) : Term n → Bool
    | .free y => x != y
    | .bound _ => true
    | .set A => A.fresh x

  /-- 自由変数 x が式に出現しないか。束縛添字は名前 x と衝突しない。 -/
  def Formula.fresh {n} (x : Nat) : Formula n → Bool
    | .mem t u => t.fresh x && u.fresh x
    | .zero | .one => true
    | .mul A B | .meet A B | .join A B | .imp A B => A.fresh x && B.fresh x
    | .all A => A.fresh x
end

end MTLSet
