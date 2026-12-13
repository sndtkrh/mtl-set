# A contradiction in MTL<sub>set</sub>

[GitHub Pages home (Japanese)](https://sndtkrh.github.io/mtl-set/) · [English version](https://sndtkrh.github.io/mtl-set/en/)

**MTL<sub>set</sub> is inconsistent.** We derive the sequent $\Rightarrow 0$,
where $0$ denotes falsity and the empty left-hand side means that the derivation
requires no assumptions.

Here, MTL is the Full Lambek calculus with exchange, weakening, and prelinearity.
MTL<sub>set</sub> extends MTL with set membership, universal quantification, and
unrestricted comprehension. The proof uses prelinearity and requires no rule of
contraction.

## How the proof ends

The [interactive proof tree](https://sndtkrh.github.io/mtl-set/en/proof.html)
shows how to derive two sequents for the same formula $V$.

$$
\Rightarrow V \qquad\text{and}\qquad \Rightarrow V \to (V \to (V \to 0))
$$

Applying the second result to three copies of the proof of $V$ yields
$\Rightarrow 0$. Each copy starts from no assumptions.

The [Lean 4 formalization](https://github.com/sndtkrh/mtl-set/tree/main/lean)
defines the inference rules and constructs the proof tree. The theorem
[`MTLSet.contradiction`](https://github.com/sndtkrh/mtl-set/blob/main/lean/MTLSet/Contradiction.lean)
states that falsity is provable in this calculus.
