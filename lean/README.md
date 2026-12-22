# Lean proof for "How large a ground set do bounded intersections need?"

| Paper | Lean (`BoundedIntersections/Main.lean`) |
| --- | --- |
| Condition (1), the bound $P$, pointed Steiner systems | `IsBounded`, `packingBound`, `IsPointedSteiner` |
| Proposition 1, every $k$, $n\ge2s^2$ and $n^k\ge s^{2k+1}$ | `branching_threshold` |
| Theorem 2, every $k$, $n\ge4s^2$ | `quadratic_threshold` |
| Theorem 3, $k=2$, $s\ge41$, $n\ge(s-1)^2+2$ | `one_or_two_threshold` |
| Theorem 4, the family with $P+1$ members | `construction` |
| Corollary 5 | `Sufficient`, `sufficient_bounds` |

`Main.lean` contains the definitions and statements and the proof that equality holds exactly for pointed Steiner systems. The other files prove the rest.

| File | Contents |
| --- | --- |
| `Incidence.lean` | Random blocks, the first two moments of the intersection size, Lemma 7 (`varianceLower`) |
| `Packing.lean` | Lemma 6 (`pack`) and the branching argument, Lemma 8 (`maxDegree`) |
| `Branching.lean` | Common point in Proposition 1 |
| `Sampling.lean` | Lemma 9 (`sparseBound`) |
| `Quadratic.lean` | Common point in Theorem 2 |
| `Projection.lean`, `Test.lean`, `Family.lean`, `OneOrTwo.lean` | Common point in Theorem 3 |
| `Construction.lean` | The blocks of Section 6 over any finite field with at least three elements |
| `Audit.lean` | Prints the axioms used |

## Checking the proof

With [Elan](https://github.com/leanprover/elan) installed, run in this folder:

```sh
lake exe cache get        # prebuilt mathlib, several GB
lake build
lake env lean Audit.lean
```

The last command should list only `propext`, `Classical.choice` and `Quot.sound` for each theorem. The build prints no warnings (`lake build --wfail` succeeds). For a second pass through the kernel, run `lake env leanchecker` with the names of the modules, for example `BoundedIntersections.Main`.

`lean-toolchain` pins Lean 4.37.0-rc2 and `lake-manifest.json` pins mathlib at commit `0c200c9b54fe785fbaeea52be8f47c60245788bc`.

AI agents wrote this proof. No person has checked it.
