# A contradiction in MTL<sub>set</sub>

[GitHub Pages home (Japanese)](https://sndtkrh.github.io/mtl-set/) · [English version](https://sndtkrh.github.io/mtl-set/en/)

**MTL<sub>set</sub> is inconsistent.** We derive the sequent $\Rightarrow 0$,
where $0$ denotes falsity and the empty left-hand side means that the derivation
requires no assumptions.

**MTL** stands for **Monoidal t-norm logic**. We obtain MTL by adding the axiom
of prelinearity to the Full Lambek calculus with exchange and weakening
($\mathrm{FL}_{ew}$). MTL<sub>set</sub> extends MTL with set membership,
universal quantification, and unrestricted comprehension. The proof uses
prelinearity and requires no rule of contraction.

**Cantor-Łukasiewicz set theory (Ł<sub>set</sub>) is therefore also inconsistent.**
Łukasiewicz logic extends MTL. In [Terui’s formulation (2026, Figure 2 and §§4.1–4.2)](https://doi.org/10.4230/LIPIcs.FSCD.2026.30),
both set theories use the same rules for membership and universal quantification.
The same proof tree thus derives $\Rightarrow 0$ in Ł<sub>set</sub>.
This argument uses the full rule for universal instantiation, which allows
[comprehension terms with free variables](https://sndtkrh.github.io/mtl-set/en/lean.html#Transform-stepS).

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
states that falsity is provable in MTL<sub>set</sub>.
