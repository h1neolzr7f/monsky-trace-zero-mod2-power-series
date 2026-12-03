# Statement Fidelity & Scope Audit (`DEVIATIONS.md`)

- **Problem ID**: `mo-138495`
- **Catalog Tier**: `literal_note` (Literal Disproof / Technical Note)
- **Original Source**: [https://mathoverflow.net/questions/138495](https://mathoverflow.net/questions/138495) (Disproves literal disjoint formalization omitting 0 mod N; Monsky's original inclusive question remains open)
- **Frozen Formal Statement**: [`lean/OMAStatements/S_mo_138495.lean`](lean/OMAStatements/S_mo_138495.lean)
- **Statement Author**: `@dmooney` (third-party frozen statement in `lefttosolve2/open-math-agents`)
- **Target Declaration**: `OMA.S_mo_138495.main`
- **Verified Resolution**: `OMA.disproof : ¬ (type_of% @OMA.S_mo_138495.main)` (`disproof`)
- **Proof SHA-256**: `676eea6a2e34f131d6e0ee5ab59e0592f70b94910e372438a2932c2c336d6c6a`

## Frozen Main Theorem (`lean/OMAStatements/S_mo_138495.lean`)

```lean
theorem main :
    ∀ N : ℕ, N.Prime → Odd N →
      {g : Series | traceZero N g} =
        {g : Series | ∃ a b : Series,
          oddIntegral N a ∧ supportedOn N IsSquare a ∧
          oddIntegral N b ∧ supportedOn N (fun r ↦ ¬ IsSquare r) b ∧ a + b = g} := by
  sorry
```

## Scope & Deviations from the Original Problem

- **Scope Audit**: SCOPE CAVEAT: Refutes OMA.S_mo_138495.main (which enforces disjoint C+ and C- without 0 mod N) at N=3 via g = G_3 F^2; does NOT refute Paul Monsky's inclusive convention.
- **Proof Technique Summary**: Modular-form-free four-quadrant Eisenstein involution yielding F^4 + G_3 F + G_3^4 = 0 and a field-norm cube-root obstruction (1,247 lines).

## Verification & Methodology Disclosure

- **AI Assistance Disclosure**: Problem exploration, proof decomposition, Lean 4 formalization, and manuscript drafting were assisted by AI/LLM agents under human curation and verification.
- **Trust Boundary**: Mathematical validity does **not** rely on any LLM claim. The complete proof (`lean/mo-138495.lean`) is verified independently inside the `leanprover/lean4:v4.33.1` kernel against the frozen third-party statement `OMA.S_mo_138495.main` on GitHub-hosted Ubuntu runners (`.github/workflows/lean-verify.yml`), using strictly standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, `admit`, custom `axiom`, or `native_decide`.
