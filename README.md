# Prelinearity and Russell’s Paradox

[Paper with Lean proofs](https://sndtkrh.github.io/mtl-set/) · [arXiv:2612.36986v1](https://arxiv.org/abs/2612.36986v1) · [日本語の解説](https://sndtkrh.github.io/mtl-set/ja/overview.html) · [Interactive proof tree](https://sndtkrh.github.io/mtl-set/proof.html) · [Lean source browser](https://sndtkrh.github.io/mtl-set/lean.html)

This repository accompanies Takahiro Sanada’s *Prelinearity and Russell’s Paradox: The Inconsistency of Cantor–Łukasiewicz Set Theory*.

In the [paper reader](https://sndtkrh.github.io/mtl-set/), select **Lean** below a result to see the corresponding declarations. Select a filename to read the full source or a proof node to inspect its derivation. Both interfaces display the English paper.

**[Theorem 6.12](https://sndtkrh.github.io/mtl-set/#lean-thm-6-12).** MTL<sub>set</sub> is inconsistent. The [Lean proof](MTLSet/Contradiction.lean) constructs a derivation of $\Rightarrow 0$ with no assumptions and no contraction. The calculus extends monoidal t-norm logic (MTL) with universal quantification and unrestricted comprehension.

**How the proof works.** Write $H(A)=\neg A\to A$ and $L(A)=A\to\neg A$. By [Proposition 3.2](https://sndtkrh.github.io/mtl-set/#lean-thm-3-2), if finitely many copies of $H(A)$ suffice to derive $B$, two copies of $A$ suffice. When $B=0$, two applications of the right rule for implication give $\Rightarrow L(A)$.

The [diagonal argument](MTLSet/Paper/Diagonal.lean) applies this fact to a parameterized formula $\sigma\mathrm{Inv}_v(p)$. Let $D$ be the self-membership of the diagonal set

$$
\mathbf d=\{v\mid\forall p\,L(\sigma\mathrm{Inv}_v(p))\}.
$$

The two branches instantiate $p$ differently. At $p=z^+$, [Condition 2](https://sndtkrh.github.io/mtl-set/#lean-thm-6-11) and prelinearity yield $\Rightarrow L(\sigma\mathrm{Inv}_{\mathbf d}(z))$ for a fresh variable $z$. Universal generalization and the right rule for membership give $\Rightarrow D$. At the fourfold self-membership set $p=\mathbf q$, Condition 3 yields a derivation of $0$ from copies of $D$. Cutting the first derivation into the second discharges all assumptions.

**Corollary 1.1.** The same derivation works in Cantor–Łukasiewicz set theory. In [Terui’s formulation (2026, Figure 2 and §§4.1–4.2)](https://doi.org/10.4230/LIPIcs.FSCD.2026.30), Łukasiewicz logic extends MTL and the two set theories share their membership and quantifier rules. The proof instantiates universal formulas with the open abstraction terms $z^+$ and $\sigma(u)$, which Terui’s restricted fragment excludes.

The [Lean 4 project](MTLSet.lean) covers §§2–6, including the [propositional obstruction in Proposition 4.2](MTLSet/Paper/Obstruction.lean). The [`pages/`](pages/) directory contains the bilingual website.

[検証手順](#検証手順) · [Verification and notation in English](#english)

[定理 6.12](MTLSet/Contradiction.lean) の `MTLSet.contradiction : Provable 0` は、論文のシークエント計算で仮定なしに `⇒ 0` を導けることを述べる。`MTLSet.contradictionTree` がその導出木である。

## 検証手順

Lean と Lake を用意し、[lakefile.toml](lakefile.toml) のあるディレクトリで実行する。Lean のバージョンは [lean-toolchain](lean-toolchain) が指定する。外部パッケージは必要ない。

```sh
lake build
lake test
lake env leanchecker -v
```

順にライブラリをビルドし、[テスト](Tests.lean) を実行し、ビルド済みの宣言を Lean のカーネルで再検査する。

証明木を別途検査するには、同じディレクトリで次を実行する。

```sh
lake env lean --run Export.lean .lake/paper.json
python3 check_proof.py .lake/paper.json
```

[Export.lean](Export.lean) は左辺を多重集合として扱い、交換を省いて同じ部分木を一度だけ記録する。[Python 検査器](check_proof.py) は標準ライブラリだけで各推論と結論を検査し、成功すると `ACCEPT: ⇒ 0` と表示する。リポジトリ全体を取得した場合は、ルートで `cmp .lake/paper.json pages/paper.json` を実行すると公開版と照合できる。

## 論文の記号と Lean

```lean
import MTLSet
open MTLSet MTLSet.Paper

example (A B : Fm) (h : H A ⊩ B) : [A, A] ⇒ B := twoCopies h
example : [] ⇒ 0 := MTLSet.contradictionTree
```

[Notation.lean](MTLSet/Paper/Notation.lean) では `Γ ⇒ A` が導出木の型を表す。左辺 `Γ` は式のリストで、`[X]₍n₎` は `X` を `n` 個並べたリストである。`h : H A ⊩ B` は個数 `h.count` と、その個数の `H A` から `B` を導く証明木 `h.derivation` を持つ。

| 記法 | 意味 |
| --- | --- |
| `0`、`1`、`¬`、`⟶`、`∧`、`∨`、`⋅`、`∈` | 対象言語の定数、結合子、所属 |
| `A²`、`A⁴` | `A ⋅ A` と `(A²)²` |
| `H A`、`L A` | `¬A ⟶ A` と `A ⟶ ¬A` |
| `t ∈∗ p` | `H` 自己所属付き所属 `(t ∈ p) ∧ H (t ∈ t)` |
| `σ t`、`σCl p`、`σInv v p` | 次の項、`p` の σ 閉性、始点 `v` での σ 不変性 |
| `𝐝`、`𝐪`、`p⁺` | 対角集合、四重自己所属集合、条件 2 で用いる項 |

### 論文とソースの対応

- [§2](MTLSet/Calculus.lean) では `Derivation` の各コンストラクタが一つの推論規則を表す。[§3](MTLSet/Paper/Prelinearity.lean) の `twoCopies` が上の例で用いた命題 3.2 である。
- [命題 4.1 と §5](MTLSet/Paper/Diagonal.lean) では `withoutParameter` と `diagonalArgument` がそれぞれパラメータなし、ありの対角化を与える。補題 5.3–5.6 は順に `Diagonal.zeroOfTwo`、`Diagonal.zeroOfFive`、`Diagonal.zeroOfSelfMembership`、`Diagonal.selfMembership` に対応する。
- [命題 4.2](MTLSet/Paper/Obstruction.lean) の `PropMTL.noPropositionalInvariant` は、命題論理に限った `⇒ₚ`、`⊩ₚ` では三条件を同時に満たす式が存在しないことを示す。[健全性](MTLSet/Paper/Propositional.lean) と [隣接する真理値での変化幅の評価](MTLSet/Paper/Continuity.lean) を使い、論文の中間値の議論を有限の格子上で行う。
- [§6 の定義](MTLSet/Paper/Definitions.lean) に対し、[三条件の証明](MTLSet/Paper/Invariance.lean) の `condition1`、`condition2`、`condition3` がそれぞれ命題 6.3、6.11、6.7 を与える。全称左規則で自由変数を含む内包項を代入するのは、補題 5.6 の `z⁺` と命題 6.11 の `σ u` である。

## English

[Theorem 6.12](MTLSet/Contradiction.lean), `MTLSet.contradiction : Provable 0`, states that the sequent calculus of the paper derives `⇒ 0` from no assumptions. The derivation tree is `MTLSet.contradictionTree`.

### Verification

With Lean and Lake installed, run the following commands in the directory containing [lakefile.toml](lakefile.toml). The file [lean-toolchain](lean-toolchain) specifies the Lean version. The project uses no external packages.

```sh
lake build
lake test
lake env leanchecker -v
```

These commands build the library, run the [tests](Tests.lean), and recheck the compiled declarations with the Lean kernel.

To check the proof tree independently, run the following commands in the same directory.

```sh
lake env lean --run Export.lean .lake/paper.json
python3 check_proof.py .lake/paper.json
```

[Export.lean](Export.lean) treats the antecedent as a multiset, omits exchange, and records identical subtrees once. The [Python checker](check_proof.py) uses only the standard library to verify each inference and the final sequent. A successful check prints `ACCEPT: ⇒ 0`. If you have the entire repository, run `cmp .lake/paper.json pages/paper.json` from its root to compare the export with the published certificate.

### Notation

```lean
import MTLSet
open MTLSet MTLSet.Paper

example (A B : Fm) (h : H A ⊩ B) : [A, A] ⇒ B := twoCopies h
example : [] ⇒ 0 := MTLSet.contradictionTree
```

In [Notation.lean](MTLSet/Paper/Notation.lean), `Γ ⇒ A` is the type of derivation trees for the sequent. The antecedent `Γ` is a list of formulas, and `[X]₍n₎` is a list of `n` copies of `X`. A term `h : H A ⊩ B` provides both a number `h.count` and a tree `h.derivation` deriving `B` from that many copies of `H A`.

| Notation | Meaning |
| --- | --- |
| `0`, `1`, `¬`, `⟶`, `∧`, `∨`, `⋅`, `∈` | Constants, connectives, and membership in the object language |
| `A²`, `A⁴` | `A ⋅ A` and `(A²)²` |
| `H A`, `L A` | `¬A ⟶ A` and `A ⟶ ¬A` |
| `t ∈∗ p` | `H`-guarded membership `(t ∈ p) ∧ H (t ∈ t)` |
| `σ t`, `σCl p`, `σInv v p` | Next term, σ-closure of `p`, and σ-invariance at the initial point `v` |
| `𝐝`, `𝐪`, `p⁺` | Diagonal set, fourfold self-membership set, and the term used in Condition 2 |

### Guide to the proofs

- In [§2](MTLSet/Calculus.lean), each constructor of `Derivation` represents one inference rule. The example above uses `twoCopies`, Proposition 3.2 in [§3](MTLSet/Paper/Prelinearity.lean).
- In [Proposition 4.1 and §5](MTLSet/Paper/Diagonal.lean), `withoutParameter` and `diagonalArgument` give the diagonal arguments without and with a parameter. Lemmas 5.3–5.6 correspond to `Diagonal.zeroOfTwo`, `Diagonal.zeroOfFive`, `Diagonal.zeroOfSelfMembership`, and `Diagonal.selfMembership`, respectively.
- In [Proposition 4.2](MTLSet/Paper/Obstruction.lean), `PropMTL.noPropositionalInvariant` rules out any formula satisfying all three conditions in propositional MTL, written with `⇒ₚ` and `⊩ₚ`. The proof uses [soundness](MTLSet/Paper/Propositional.lean) and [a bound on changes between adjacent truth values](MTLSet/Paper/Continuity.lean) to carry out the intermediate value argument on a finite grid.
- For the [definitions in §6](MTLSet/Paper/Definitions.lean), the [proofs of the three conditions](MTLSet/Paper/Invariance.lean) are `condition1`, `condition2`, and `condition3`, corresponding to Propositions 6.3, 6.11, and 6.7. The open abstraction terms used in ∀L are `z⁺` in Lemma 5.6 and `σ u` in Proposition 6.11.
