# The Cost of a Smaller First Layer

> **Indago · Local Lean check**
>
> Indago’s local Lean checker passed 69 theorem declarations in 12 modules. The hosted paper review has not run.
>
> [Local verification record](INDAGO.md) · [Indago checker](https://github.com/ae-hackathons/indago/blob/5411ece1c63b38e4ed3aba070a323145e93eec06/backend/proofaudit/checks/lean/Check.lean)

A Lean 4 proof about the widths of consecutive layers in a ReLU network that returns the largest of its inputs.

[Live demo](https://ae-hackathons.github.io/max-width/) · [Research paper](https://ae-hackathons.github.io/max-width/paper.pdf) · [Slides](https://ae-hackathons.github.io/max-width/talk.pdf) · [Lean archive](https://ae-hackathons.github.io/max-width/lean-proof.zip) · [Formal proof](MaxWidth.lean) · [Verification](CHECKING.md) · [Research assessment](REVIEW.md)

![Layer-width chart for five-input MAX](cover.png)

## The result

A network receives five real numbers and must return the largest for every input. Compare two architectures with exactly four hidden layers.

| First layer | Second layer | Result |
|---|---|---|
| 6 | 5 | Works. The second width is optimal at this first width. |
| 8 | 4 | Works. |
| 6 | 4 | Impossible, even with arbitrary later depth. |
| 7 | 4 | Undecided by this proof. |

We prove a family of results. For n ≥ 2 inputs, the first layer must have at least n + 1 neurons. At equality the second needs at least n neurons. With H hidden layers satisfying 2^(H−2) ≥ n−1, this pair is attainable. Another construction requires only ⌈n/2⌉ + 1 second-layer neurons. For every n ≥ 5 and each such fixed H, no network minimizes both widths at once.

We allow real weights and biases. Every hidden layer applies ReLU. The output is affine and skip connections are excluded. This is a statement about exact computation on all of real space.

## Why this happens

A minimal first layer has to store one reference value in two parts and the positive differences from it. Each of the other inputs can independently become the winner. Preserving those differences already requires n−1 independent measurements. The second ReLU clips negative numbers. With only n−1 measurements, a common downward shift can be canceled in the code, forcing two different maxima to produce the same output. The [proof](paper.pdf) makes this argument precise. A wider first layer can compare pairs before this information has to pass through the second layer.

## Run it

- Open [index.html](index.html) locally in a browser. There are no external scripts, remote fonts or build steps.
- Run `node demo-test.js` to compare both demo calculations against an independent maximum on 69,068 tuples.
- Run `bash verify.sh` to check the Lean project. See [setup](CHECKING.md) for dependencies and a map of the proof.
- Compile `paper.tex` twice with pdfLaTeX to regenerate the research draft. The PDF talk has an embedded Lean ZIP. [TALK.md](TALK.md) provides a presentation script.
- See [SUBMISSION.md](SUBMISSION.md) for the project summary and links.

## Attribution and scope

The [public width-pair question](https://github.com/JayPiZimmermann/Max_Caterpillar/tree/f46e7c73ff56588649416d1edb09b60d10799fc4/research/sN/width_tradeoff) motivated this project. Its two-hidden-layer case remains separate. See the [literature assessment](REVIEW.md) for prior work and the limits of any novelty claim. AI assisted in mathematical exploration, writing, coding and formalization. Independent research review is pending.
