# A Complete Characterization of Differentially Special δ-Novikov Algebras and Koszulity of Their Operads

Gaoli Liu  
Shanghai University of Finance and Economics  
ORCID: [0009-0006-0107-736X](https://orcid.org/0009-0006-0107-736X)

Version 1.0.0 · 18 December 2026 · [GitHub repository](https://github.com/He1ns/delta-novikov-differential-specialness)

## Abstract

This repository accompanies the manuscript of the same title. It gives a complete solution to the embedding problem for left δ-Novikov algebras posed by Kaygorodov in [arXiv:2505.08043v3](https://arxiv.org/abs/2505.08043v3). Over an arbitrary field, including characteristic 2, and in arbitrary dimension, a left δ-Novikov algebra with δ ≠ 1 is differentially special if and only if it satisfies the single additional identity

$$
x \circ (y \circ z) = 2\delta\,(x \circ y) \circ z.
$$

The repository contains the manuscript, a zero-sorry Lean 4 formalization of the characterization, the three branch specialness theorems, and the counterexample properties, together with a standalone Python/SymPy verification suite. The operad $\mathbf{Spec}_\delta$ governing differentially special left δ-Novikov algebras is shown to be Koszul for every $\delta \neq 1$.

## Main Results

Let $\mathbb{F}$ be an arbitrary field and let $\delta \in \mathbb{F} \setminus \{1\}$. A left δ-Novikov algebra $N$ is differentially special if it embeds into the derived algebra $A_\varphi = (A,\circ_\varphi)$ of a commutative associative $\mathbb{F}$-algebra $A$ equipped with a δ-derivation $\varphi$, where $x\circ_\varphi y=x\varphi(y)$. The main characterization is

$$
N \text{ is differentially special}
\quad\Longleftrightarrow\quad
x\circ(y\circ z)=2\delta\,(x\circ y)\circ z
\quad\text{for all }x,y,z\in N.
$$

The result is characteristic-free and holds in arbitrary dimension. It also gives finite-dimensional envelopes in all three parameter regimes:

| Branch | Condition on $\delta,\mathbb{F}$ | Defining cubic identities | Finite-dimensional envelope bound |
|---|---|---|---|
| I | $\delta=0$, arbitrary $\operatorname{char}\mathbb{F}$ | $(xy)z=(xz)y,\ x(yz)=0$ | $\lfloor n^2/4\rfloor+n$ $(n\ge 1)$ |
| II | $2\delta=1$ $(\operatorname{char}\mathbb{F}\neq 2)$ | $(xy)z=(yx)z=(xz)y=x(yz)$ | $2n-1$ $(n\ge 1)$ |
| III | $\delta\notin\{0,1\},\ 2\delta\neq 1$ | $(xy)z=(yx)z=(xz)y,\ x(yz)=2\delta(xy)z$ | $p^2+4p+2q+3r$ |

For Branch III, $p=\dim(N/N^2)$, $q=\dim(N^2/N^3)$, and $r=\dim N^3$. In characteristic 2, Branch II is vacuous and Branch III covers all $\delta\in\mathbb{F}\setminus\{0,1\}$.

**Minimal counterexamples and a four-dimensional independence example.**

- For $\delta=1/2$ $(\operatorname{char}\mathbb{F}\neq 2)$, the minimal dimension of a counterexample is $2$. The algebra $\mathbf{N}_{04}$ with $e_1\circ e_2=e_2$ lies in $\mathcal{V}_0$ but fails associativity, hence is not differentially special.
- For $\delta\notin\{0,1\}$ with $2\delta\neq 1$, the minimal dimension of a counterexample is $3$. The commutative associative algebra $A_{06}\cong t\mathbb{F}[t]/(t^4)$ satisfies $A_{06}^4=0$, is δ-Novikov for all δ, and violates the cubic identity. The non-commutative family $G_{03}^{\alpha}$ with
  $e_1^2=e_2$, $e_1e_2=(\alpha+1)e_3$, $e_2e_1=(\alpha-1)e_3$
  satisfies $(G_{03}^{\alpha})^4=0$; it is differentially special exactly when $\alpha=(2\delta+1)/(2\delta-1)$, and otherwise provides 3-dimensional counterexamples.
- The four-dimensional δ-Novikov algebra $M_\delta$ ($\delta\notin\{0,1\}$) satisfies $M_\delta^4=0$ but is not left 2-commutative; hence $N^4=0$ does not imply $(xy)z=(yx)z$, and $M_\delta$ is not differentially special.

For $\delta=0$, every 2-step left nilpotent bicommutative algebra is differentially special.

**Operadic Koszulity.** Over a field of characteristic $0$, the binary quadratic symmetric operad $\mathbf{Spec}_\delta$ governing differentially special left δ-Novikov algebras is Koszul for every $\delta\in\mathbb{F}\setminus\{1\}$. Moreover, the associated shuffle operad admits a quadratic Gröbner basis over an arbitrary field in Branches I and III, and over fields of characteristic $\neq 2$ in Branch II.

## Verification Summary

### Lean 4

The development is checked with Lean toolchain `leanprover/lean4:v4.37.0-rc2` and Mathlib commit `9f5e3ee2890d150b4b0cd169c90365256c03287b`.

All 11 audited declarations in `lean/DeltaNovikov/Audit.lean` contain no `sorry`. Their `#print axioms` output is contained in

```text
propext, Classical.choice, Quot.sound
```

The audited names are `main_characterization`, `branch1_special`, `branch2_special`, `branch3_special`, `N04_not_special`, `A06_not_special`, `M_delta_not_special`, `N04_in_V0`, `A06_comm_assoc_nilp4`, `M_delta_nilp4`, and `M_delta_not_left_two_comm`.

The Lean 4 formalization covers the equivalence (1)⇔(2) of Theorem 1.1, the three branch specialness theorems, and the non-speciality and structural properties of the counterexamples. The finite-dimensional dimension bounds are proved in Section 3 of the manuscript and checked computationally by the Python script; they are not part of the Lean audit.

| Lean module | Contents / audited declarations |
|---|---|
| `lean/DeltaNovikov/Defs.lean` | `LeftDeltaNovikov`, `CommAssocAlg`, `DeltaDer`, `derivedAlg`, `DiffSpecial`, `SatisfiesCubic` |
| `lean/DeltaNovikov/Necessity.lean` | transfer identity, cubic necessity, left two-commutativity, total symmetry, and fourfold nilpotence lemmas |
| `lean/DeltaNovikov/Branch1.lean` | δ=0 Nagata split-null extension; `branch1_special` |
| `lean/DeltaNovikov/Branch2.lean` | 2δ=1 polarized extension; `branch2_special` |
| `lean/DeltaNovikov/Branch3.lean` | general δ-branch via $S^2(V)$, `Branch3Data`, and the ten-summand `Env10`; `branch3_special` |
| `lean/DeltaNovikov/MainTheorem.lean` | `main_characterization` |
| `lean/DeltaNovikov/Counterexamples.lean` | `N04_not_special`, `A06_not_special`, `M_delta_not_special`, `N04_in_V0`, `A06_comm_assoc_nilp4`, `M_delta_nilp4`, `M_delta_not_left_two_comm` |
| `lean/DeltaNovikov/Audit.lean` | the 11 `#print axioms` checks |

The root module is `lean/DeltaNovikov.lean`. The Lean project uses an explicit bilinear multiplication structure, works over an arbitrary field, and has no hypotheses on characteristic or finite dimension in the main characterization.

### Python / SymPy

The verification environment is Python 3.12.14 with SymPy 1.14.0. The standalone script `scripts/verify_delta_novikov_paper.py` uses only the Python standard library and SymPy. Its full transcript, `logs/verification_run.log`, reports

```text
Total atomic assertions: 41104
Passed: 41104
Failed: 0
RESULT: PASS
```

The suite covers the three branch envelopes (Branch I Nagata split-null envelopes, Branch II polarised envelopes, and Branch III low-summand and ten-summand envelopes), an explicit 21-dimensional characteristic-2 model over $\mathbb{F}_4$, the audit of all 39 complex 3-dimensional δ-Novikov algebras, the quadratic shuffle Gröbner bases obtained from the 12 arity-3 and 120 arity-4 labelled shuffle trees under `pathlex`, and the Koszul-dual functional equations through arity 6 together with the dual Hilbert series.

## Reproducing the Verification

From the repository root:

```bash
python scripts/verify_delta_novikov_paper.py
cd lean && lake build
```

The Lean configuration pins Mathlib through the official public repository in `lean/lakefile.toml`; it contains no local path dependency.

## Repository Structure

```text
delta-novikov-differential-specialness/
├── .gitignore
├── CITATION.cff
├── LICENSE
├── README.md
├── paper/
│   ├── delta_novikov_special.tex
│   └── delta_novikov_special.pdf
├── lean/
│   ├── lean-toolchain
│   ├── lakefile.toml
│   ├── DeltaNovikov.lean
│   └── DeltaNovikov/
│       ├── Defs.lean
│       ├── Necessity.lean
│       ├── Branch1.lean
│       ├── Branch2.lean
│       ├── Branch3.lean
│       ├── Counterexamples.lean
│       ├── MainTheorem.lean
│       └── Audit.lean
├── scripts/
│   └── verify_delta_novikov_paper.py
└── logs/
    ├── verification_run.log
    └── audit.log
```

## Citation

```bibtex
@misc{Liu2026DeltaNovikov,
  author       = {Liu, Gaoli},
  title        = {A Complete Characterization of Differentially Special {$\delta$-Novikov} Algebras and Koszulity of Their Operads},
  year         = {2026},
  howpublished = {GitHub preprint and verification suite},
  note         = {Version 1.0.0; ORCID 0009-0006-0107-736X},
  url          = {https://github.com/He1ns/delta-novikov-differential-specialness}
}
```

## License

The Lean 4 formalization, verification scripts, and repository code are released under the MIT License (see `LICENSE`). The manuscript `paper/delta_novikov_special.pdf` and its LaTeX source are released under the CC-BY 4.0 License.
