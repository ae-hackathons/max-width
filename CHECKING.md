# Checking the theorem

Install [elan](https://github.com/leanprover/elan) and a working Git client. Open a terminal in the extracted directory. The toolchain file selects Lean 4.19.0. Lake uses the committed manifest for mathlib and its dependencies. The first run needs network access and several GB of space.

~~~sh
lake exe cache get
bash verify.sh
~~~

The cache step is optional and saves time. If the cache executable cannot be linked, run the interpreted version instead.

~~~sh
MATHLIB_NO_CACHE_ON_UPDATE=1 lake build Cache.Main
lake env lean --run .lake/packages/mathlib/Cache/Main.lean get Mathlib.Analysis.InnerProductSpace.PiL2 Mathlib.Analysis.InnerProductSpace.Projection Mathlib.LinearAlgebra.Trace Mathlib.Tactic.Linarith Mathlib.Tactic.Ring Mathlib.Tactic.Positivity Mathlib.Tactic.FieldSimp
bash verify.sh
~~~

The verifier builds the project, checks the root file with warnings as errors, compares nine axiom reports with their expected values and scans the project sources for common proof escape hatches. Inspect the theorem statements and definitions directly. No solver outputs, numerical test results or generated certificates are inputs to these proofs.

## Read in this order

1. In MaxWidth.lean read LeastPair, lower, exact_corner, no_least_pair and five.
2. In MaxWidth/Tree.lean check Feasible. Its last argument counts hidden layers **after** the first two. In Network.lean inspect Net.run and Tail.run. The field C is zero for the main theorem. The scalar output is affine. Every other layer uses ReLU. The argument 1 enables all biases.
3. In Bounds.lean inspect peak, which takes the maximum over all input coordinates. In Geometry.lean the input space is a real Euclidean space with finite coordinate index.
4. For the lower bound read Diagonal, Slice, Rigidity, Tradeoff, Negative and Sharp in sequence. Sharp proves the strict dimension bound using the second ReLU. For the constructions read Tree and Witness. Directions and signs of all inequalities are part of the formal statements.
5. Geometry, Network and Bounds also support separate approximation and shortcut results. The main theorem does not claim sharpness of those estimates.

The verifier should report only propext, Classical.choice and Quot.sound for the checked theorems. The included verification.txt records one build. A new run may list different build steps. Formal correctness under these definitions does not establish research priority.
