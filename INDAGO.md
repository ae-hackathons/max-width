# Indago verification for The Cost of a Smaller First Layer

Checked [revision 8f053382](https://github.com/ae-hackathons/max-width/tree/8f053382cc39d6cfab30950c5427ec6d7279081b) with Lean and Mathlib 4.19.0.

## Local kernel replay

Indago’s local Lean checker passed 69 theorem declarations in 12 modules. No checked module had a kernel rejection. The theorem dependencies used only standard Lean axioms.

The local run used [Indago’s Check.lean](https://github.com/ae-hackathons/indago/blob/5411ece1c63b38e4ed3aba070a323145e93eec06/backend/proofaudit/checks/lean/Check.lean) on macOS. Each source was compiled in dependency order. The checker read the compiled modules as data and replayed the declarations in Lean’s kernel. This checks the formal statements as written. Establishing whether they capture the claims in the paper requires a separate review.

The two JavaScript networks also matched the maximum on 69,068 test inputs. Finite tests cover examples. The Lean proof addresses all real inputs.

No hosted paper verdict is available for this revision.

| Module | Theorem declarations |
|---|---:|
| [MaxWidth/Geometry.lean](https://github.com/ae-hackathons/max-width/blob/8f053382cc39d6cfab30950c5427ec6d7279081b/MaxWidth/Geometry.lean) | 4 |
| [MaxWidth/Network.lean](https://github.com/ae-hackathons/max-width/blob/8f053382cc39d6cfab30950c5427ec6d7279081b/MaxWidth/Network.lean) | 15 |
| [MaxWidth/Bounds.lean](https://github.com/ae-hackathons/max-width/blob/8f053382cc39d6cfab30950c5427ec6d7279081b/MaxWidth/Bounds.lean) | 8 |
| [MaxWidth/Diagonal.lean](https://github.com/ae-hackathons/max-width/blob/8f053382cc39d6cfab30950c5427ec6d7279081b/MaxWidth/Diagonal.lean) | 10 |
| [MaxWidth/Slice.lean](https://github.com/ae-hackathons/max-width/blob/8f053382cc39d6cfab30950c5427ec6d7279081b/MaxWidth/Slice.lean) | 2 |
| [MaxWidth/Rigidity.lean](https://github.com/ae-hackathons/max-width/blob/8f053382cc39d6cfab30950c5427ec6d7279081b/MaxWidth/Rigidity.lean) | 5 |
| [MaxWidth/Tradeoff.lean](https://github.com/ae-hackathons/max-width/blob/8f053382cc39d6cfab30950c5427ec6d7279081b/MaxWidth/Tradeoff.lean) | 3 |
| [MaxWidth/Negative.lean](https://github.com/ae-hackathons/max-width/blob/8f053382cc39d6cfab30950c5427ec6d7279081b/MaxWidth/Negative.lean) | 2 |
| [MaxWidth/Sharp.lean](https://github.com/ae-hackathons/max-width/blob/8f053382cc39d6cfab30950c5427ec6d7279081b/MaxWidth/Sharp.lean) | 4 |
| [MaxWidth/Tree.lean](https://github.com/ae-hackathons/max-width/blob/8f053382cc39d6cfab30950c5427ec6d7279081b/MaxWidth/Tree.lean) | 7 |
| [MaxWidth/Witness.lean](https://github.com/ae-hackathons/max-width/blob/8f053382cc39d6cfab30950c5427ec6d7279081b/MaxWidth/Witness.lean) | 5 |
| [MaxWidth.lean](https://github.com/ae-hackathons/max-width/blob/8f053382cc39d6cfab30950c5427ec6d7279081b/MaxWidth.lean) | 4 |
| **Total** | **69** |
