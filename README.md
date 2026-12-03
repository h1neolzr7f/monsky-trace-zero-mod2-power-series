# A Formally Verified Disproof of Monsky's Question on Trace-Zero Mod-Two Power Series via an Eisenstein Involution and Field-Norm Obstruction

[![Lean 4 Kernel CI](https://github.com/h1neolzr7f/monsky-trace-zero-mod2-power-series/actions/workflows/lean-verify.yml/badge.svg)](https://github.com/h1neolzr7f/monsky-trace-zero-mod2-power-series/actions/workflows/lean-verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24772407.svg)](https://doi.org/10.5281/zenodo.24772407)
[![License: CC BY 4.0 / MIT](https://img.shields.io/badge/License-CC%20BY%204.0%20%2F%20MIT-blue.svg)](LICENSE)
[![Lean 4](https://img.shields.io/badge/Lean-v4.33.1-blueviolet.svg)](lean/lean-toolchain)

**Authors:** `litangking` ([ORCID 0009-0004-8721-354X](https://orcid.org/0009-0004-8721-354X), corresponding: `dinglitangking@gmail.com`), `yv bian` ([ORCID 0009-0002-6149-1264](https://orcid.org/0009-0002-6149-1264)), `hanhai bei` ([ORCID 0009-0002-3372-995X](https://orcid.org/0009-0002-3372-995X)), `freeman` ([ORCID 0009-0004-0913-7297](https://orcid.org/0009-0004-0913-7297)), `12gg` ([ORCID 0009-0001-2046-7703](https://orcid.org/0009-0001-2046-7703)), `YAN SANG` ([ORCID 0009-0001-8935-8572](https://orcid.org/0009-0001-8935-8572)), `JKLORI` ([ORCID 0009-0003-8860-3972](https://orcid.org/0009-0003-8860-3972)), `zorda` ([ORCID 0009-0003-7762-847X](https://orcid.org/0009-0003-7762-847X))  
**Affiliation:** Litang Academic Club (理塘学术俱乐部)  
**Preprint PDF:** [`paper/main.pdf`](paper/main.pdf)   · **Statement Audit:** [`DEVIATIONS.md`](DEVIATIONS.md)  
**Problem Reference:** [MathOverflow Question 138495](https://mathoverflow.net/questions/138495) (posed by Paul Monsky in August 2013; formalized in Lean 4 by `@dmooney` as `OMA.S_mo_138495.main` in `lefttosolve2/open-math-agents`)

## Formal Statement (Third-Party Frozen)

From [`lean/OMAStatements/S_mo_138495.lean`](lean/OMAStatements/S_mo_138495.lean) (third-party frozen statement by `@dmooney`; see [`DEVIATIONS.md`](DEVIATIONS.md)):

```lean
theorem main :
    ∀ N : ℕ, N.Prime → Odd N →
      {g : Series | traceZero N g} =
        {g : Series | ∃ a b : Series,
          oddIntegral N a ∧ supportedOn N IsSquare a ∧
          oddIntegral N b ∧ supportedOn N (fun r ↦ ¬ IsSquare r) b ∧ a + b = g} := by
  sorry
```

## Main Result

We formally disprove `OMA.S_mo_138495.main` (`OMA.disproof`) at the smallest odd prime $N = 3$ by exhibiting an explicit trace-zero odd-integral witness in $\mathbb{F}_2[[x]]$:

- **Explicit witness:** Let $F(x) = \sum_{k \ge 1,\; k\text{ odd}} x^{k^2}$, $G_3(x) = F(x^3)$, $K_3 = \mathbb{F}_2(G_3)$, and $L_3 = K_3(F) \subset \operatorname{Frac}(\mathbb{F}_2[[x]])$. The series
  $$g = G_3 F^2 = x^5 + x^{21} + x^{29} + x^{45} + x^{53} + x^{93} + \cdots \in \mathbb{F}_2[[x]]$$
  belongs to $L_3$, is integral over $\mathbb{F}_2[G_3]$, has strictly odd exponents (all $\equiv 5 \pmod 8$), and satisfies $\operatorname{Tr}_{L_3/K_3}(G_3 F^2) = 0$.
- **Modular-form-free proof chain:**
  1. A four-chamber fixed-point-free Eisenstein involution $\tau$ on odd pairs $(k, m)$ with $k^2 + 3m^2 = r$ outside $k = m$ and $k = 3m$ proves the quartic modular equation $F^4 + G_3 F + G_3^4 = 0$.
  2. Splitting $F = F_1 + G_9$ by exponent residue modulo $3$ yields the cube-root identity $F_1^3 = G_3$.
  3. Transcendence of $G_3$ ($K_3 \cong \mathbb{F}_2(T)$, no cube root of $G_3$ in $K_3$) plus specialization $T \mapsto 1$ to the irreducible polynomial $X^4 + X + 1 \in \mathbb{F}_2[X]$ and Gauss's lemma establish $[L_3 : K_3] = 4$ with minimal polynomial $X^4 + G_3 X + G_3^4$.
  4. If $G_3 F^2 = a + b$ with odd-integral $a$ supported on square residues $\{0, 1\} \bmod 3$ and $b$ supported on the unique nonsquare residue $\{2\} \bmod 3$, disjointness of supports modulo $3$ forces $a = G_3 G_9^2 \in L_3$, whence $F_1 = G_3 / (F^2 + G_9^2) \in L_3$ and $\beta = N_{L_3/K_3}(F_1) / G_3 \in K_3$ satisfies $\beta^3 = G_3$ — contradicting the degree obstruction in $\mathbb{F}_2(T)$.
- **Scope note:** Our manuscript explicitly distinguishes this literal disjoint reading (`OMA.S_mo_138495.main`, where $C^-$ excludes $0 \bmod N$) from Monsky's intended inclusive reading (allowing $0 \bmod N$ in both $C^+$ and $C^-$, as in MathOverflow 131653).
- **Kernel Hygiene:** `lean/mo-138495.lean` (`1,247` lines, `55,834` bytes, `57` theorems/lemmas, `9` definitions, `1` local instance; SHA-256 `676eea6a2e34f131d6e0ee5ab59e0592f70b94910e372438a2932c2c336d6c6a`), zero `sorry`, zero `axiom`, zero `native_decide`.

## Independent Reproduction (< 0.1 second)

```bash
# 1. Independently verify Lean hygiene, truncated F_2[[x]]/(x^4000) identities,
#    all 455 odd pairs under the Eisenstein involution tau, X^4 + X + 1 irreducibility,
#    power-basis traces, and 65-column F_2 linear-algebra non-membership certificates (~0.024s)
python3 scripts/01_verify_artifact.py lean/mo-138495.lean lean/OMAStatements/S_mo_138495.lean reports/verification_report.json


# 2. Recompile paper/main.pdf from LaTeX source (requires tectonic)
python3 scripts/04_build_paper.py paper/main.tex
```

### Lean 4 Kernel Verification

```bash
cd lean
lake exe cache get
lake build OMAStatements.S_mo_138495
lake env lean mo-138495.lean
```

## Scope & Methodology Disclosure

- **Catalog Tier**: `literal_note` (Literal Disproof / Technical Note)
- **Statement Fidelity**: SCOPE CAVEAT: Refutes OMA.S_mo_138495.main (which enforces disjoint C+ and C- without 0 mod N) at N=3 via g = G_3 F^2; does NOT refute Paul Monsky's inclusive convention.
- **AI Assistance & Trust Boundary**: Open-access Zenodo preprint (not yet peer-reviewed by a traditional journal). Proof exploration, Lean 4 formalization, and manuscript drafting involved AI-assisted workflows under human curation; mathematical correctness rests solely on the Lean 4.33.1 kernel check against the frozen third-party statement (`OMA.S_mo_138495.main`) running publicly in [`.github/workflows/lean-verify.yml`](.github/workflows/lean-verify.yml) and the independent Python replay script. See [`DEVIATIONS.md`](DEVIATIONS.md).

## Repository Layout

| Path | Description |
|---|---|
| `paper/main.pdf`, `paper/main.tex`, `paper/refs.bib` | Publication-grade preprint PDF & LaTeX/BibTeX source |
| `lean/mo-138495.lean`, `lean/OMAStatements/S_mo_138495.lean` | Self-contained Lean 4.33.1 disproof & verbatim statement |
| `scripts/01_verify_artifact.py` | Independent stdlib-only mod-2 power-series & linear-algebra verifier (0.024s) |
| `scripts/02_prior_art_audit.py` | Primary-source Zenodo / arXiv / OpenAlex / Left-to-Solve auditor |
| `scripts/03_review_harness.py` | Automated Claim-Evidence, Traceability, & Zenodo-readiness harness |
| `scripts/04_build_paper.py` | Tectonic LaTeX build + log QA + PNG previews |
| `scripts/05_publish_zenodo.py` | Zenodo REST API deposition & DOI publisher |
| `reports/` | Independent verification, prior-art, & review harness JSON reports |
