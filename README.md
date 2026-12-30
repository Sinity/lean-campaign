# Campaign

Lean 4 proofs for periodic functions and finite determinant averages. The modules can be imported separately.

| Import | What it proves |
| --- | --- |
| `Campaign.Strip` | For a periodic function differentiable on the closed horizontal strip, a period integral is unchanged when shifted between the two heights. The start and period are real, and the codomain can be a complex normed space. |
| `Campaign.Fourier` | For a continuous derivative chain on the unit circle, differentiation multiplies the coefficient at nonzero frequency j by 2πij. The resulting norm bound uses the last derivative. A second bound includes zero frequency and uses both endpoint norms. |
| `Campaign.RankOne` | The determinant of a rank-one update is affine in the weight over any commutative ring, including at a singular matrix. Over a characteristic-zero domain, finite permutations that average each weight to one while preserving the others allow all weights to be replaced by one in the determinant sum. The two vectors can differ. |

## Building

Use Lean 4.37.1. The Lake manifest pins upstream mathlib to `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From this checkout run

```sh
lake exe cache get
lake build Campaign Checks
```

[Checks.lean](Checks.lean) exercises the order-zero case and prints the dependencies of seven declarations. The [recorded output](axioms.txt) uses only propext, Classical.choice and Quot.sound.

## Using the package

Add the following to lakefile.toml, run `lake update Campaign`, then commit the resulting lake-manifest.json to record the exact revision.

```toml
[[require]]
name = "Campaign"
git = "https://github.com/Sinity/lean-campaign.git"
rev = "v1.0.0"
```

For example, `import Campaign.Fourier` makes `Campaign.UnitCircle.decay_all` available. The [long-run variance proofs](https://github.com/Sinity/determinantal-entropy/tree/master/long-run-variance/lean) motivated the analytic modules.

Sinity developed these proofs with AI assistance, including extraction, generalization and Lean verification. This package is independent of the paper repositories.
