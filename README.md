# Ben-Sasson-Wigderson Tree-Like Resolution Size-Width Tradeoff, Greedy DAG Restrictions, and Expander Tseitin Bounds

**Author:** Tyler Wildberger (ORCID: `0009-0004-8896-0539`)

Zero-`Mathlib`, choice-free pure-`Init` **Lean `v4.36.0`** formalization (`0 sorry` outside `Challenge.lean` stubs, `0 Classical.choice`, `0 native_decide`, `0 Nat.sub`, `permitted_axioms = ["propext", "Quot.sound"]`), verified across all **7 independent Lean 4 kernels** (`lean`, `leanchecker --fresh`, `leanchecker-paranoid --fresh`, `lean4lean --import`, `nanoda_bin`, `con-leche --verified`, `con-ron --verified`).

- **BSW Size-Width Tradeoff & Greedy Restrictions:** Subsuming `ResTree` soundness, Tree<->DAG width equivalence, `restrictTree`, BSW Lemma 3.2 `stitchRefutations`, `Nat.sub`-free BSW Theorem 3.5 (`2^d <= treeLeaves T` and `2^(d+1) <= treeLeaves T`), `restrictDAG`, and deduplicated greedy high-degree literal restriction (`wideCount * minW <= 2 * nVars * killed`).
- **Non-Vacuous Expander Tseitin Engine:** Constructive propositional completeness witnesses plus `O(|V|)` expansion-to-width-to-tree-size bounds on `K_4` (`width >= 4`, `leaves >= 4`), 3-regular Petersen `Pet_10` (`initWidth = 3`, `width >= 5`, `leaves >= 8`), and `K_6` (`initWidth = 5`, `width >= 8`, `leaves >= 16`).

## Build & Multi-Kernel Verification

```bash
lake build Challenge Solution Audit
lake env leanchecker --fresh Solution
```
