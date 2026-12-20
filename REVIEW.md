# Research assessment

**Verdict.** This is a theorem about exact neural network expressivity. It gives a sharp conditional width bound, two constructions and a separation at equal depth. It is worth circulating for mathematical review. I found no earlier statement of the same fixed-depth result in the sources below. I cannot certify priority. The exact question for deeper networks is a formulation developed during this project. I found no evidence that this precise formulation is itself a famous named conjecture.

## What is established

For every n ≥ 2 and every hidden depth H ≥ 2, if layer one has its smallest possible width across depths, n + 1, then layer two needs at least n neurons. At every H with 2^(H−2) ≥ n−1, those two widths work together. With more first-layer neurons, a second width of ⌈n/2⌉ + 1 suffices at that same H. For n ≥ 5 these facts rule out a coordinatewise least pair. Biases and arbitrary real weights are covered. There are no skip connections, no distributional assumptions and no limit on subsequent widths.

The hard step is proving the strict dimension bound after clipping. Counting independent differences gives n−1. A square linear code for the differences would let an input change cancel the negative diagonal shift, creating incompatible outputs with the same clipped code. See Section 5 of [the paper](paper.pdf) and [Sharp.lean](MaxWidth/Sharp.lean).

The gap in required second-layer width is at least floor(n/2)−1 between the minimum-first case and the unrestricted optimum. We do not determine the unrestricted optimum. The result gives no speed, total-size, training, generalization or approximate-accuracy guarantee.

## Where this sits in the literature

- [Hertrich, Basu, Di Summa and Skutella, NeurIPS 2021](https://arxiv.org/abs/2105.14835) explain the depth problem for exact ReLU representations. [Bakaev and colleagues](https://arxiv.org/abs/2505.14338) break the proposed depth barrier, including five-input MAX. Treating the old depth conjecture as open would be a mistake.
- [Safran, COLT 2026](https://proceedings.mlr.press/v336/safran26a.html) studies width versus depth for exact MAX. Its depth convention and range matter. The project here compares two layer widths within the same architecture depth.
- [Wang and Basu](https://arxiv.org/abs/2608.25221), [Zimmermann](https://arxiv.org/abs/2610.26795) and [Brunck et al.](https://arxiv.org/abs/2610.28587) are relevant to two-hidden-layer representation. The focus here is which widths can coexist when later layers are available.
- The most important source is [Zimmermann’s width-pair note](https://github.com/JayPiZimmermann/Max_Caterpillar/tree/f46e7c73ff56588649416d1edb09b60d10799fc4/research/sN/width_tradeoff). It explicitly asks whether both widths can be minimized at once for two hidden layers. The four-hidden-layer five-input result here does **not** answer that question. Adding layers changes the feasible region.
- The same repository contains [first-layer rigidity](https://github.com/JayPiZimmermann/Max_Caterpillar/blob/f46e7c73ff56588649416d1edb09b60d10799fc4/MaxCaterpillar/Frontier/FirstWidth.lean) and a [two-hidden-layer second-width bound](https://github.com/JayPiZimmermann/Max_Caterpillar/blob/f46e7c73ff56588649416d1edb09b60d10799fc4/research/sN/frontierN/overnight_general_antipodal.md) stronger than a simple half-width estimate. These materials go beyond the preprint. We used the diagonal and rigidity ideas as prior work. We implemented the proofs here in a separate Lean model. No novelty claim is made for the shallow half-width bound or the first-layer sign counts.

The popularity evidence is for the broader MAX expressivity problem, including work at NeurIPS and COLT and several recent preprints. A claim that we settled the famous MAX depth conjecture or solved Zimmermann’s exact MAX-five problem would be inaccurate.

## What to review before public release

1. Read the model and quantifiers in [Tree.lean](MaxWidth/Tree.lean) and [MaxWidth.lean](MaxWidth.lean). Hidden depth excludes the output. All coordinates range over the reals. In particular this proof uses negative inputs.
2. Compare Sections 3–5 against the latest version of Zimmermann’s repository and later literature on depth, width pairs, first-layer rigidity and signed bottlenecks. The repository links above deliberately pin the inspected snapshot. A literature search cannot exclude unpublished, parallel or differently phrased results.
3. Check whether the strict bound for a square clipped map or the exact corner has already been derived as a corollary of a more general theorem. Ask a researcher familiar with ReLU expressivity to review attribution and significance before claiming priority.
4. Rebuild from the included archive. The fresh build can check logical dependencies. It cannot certify novelty or the choice of research question.

A concrete follow-up asks whether five-input MAX can be computed with seven then four neurons at four hidden layers. The displayed bounds do not decide this pair. No claim of global open status is made for this follow-up.
