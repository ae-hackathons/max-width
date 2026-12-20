# The Cost of a Smaller First Layer

Can a neural network make its first two layers as small as possible at the same time? For networks that must always return the largest of five real numbers, we proved the answer is no once there are at least four hidden layers.

With six neurons in the first layer, the second needs at least five. With eight in the first, four in the second suffice. We built both networks at the same depth and proved that six followed by four is impossible, no matter how many layers come afterward.

We used AI and Lean 4 to prove the tradeoff for every input count from five onward at sufficient fixed depth. The result shows why minimizing one layer in isolation can rule out a smaller next layer. It covers exact ReLU networks with real weights and biases and no skip connections. The related question for exactly two hidden layers remains open.

## Project links

- [Math Hackathon submission](https://www.agencyhackathon.com/h/math-hackathon/p/cmxv3clk7002op632pm3dwshk)
- [Interactive demo](https://ae-hackathons.github.io/max-width/)
- [Slides](https://ae-hackathons.github.io/max-width/talk.pdf) and [speaker script](TALK.md)
- [Research paper](https://ae-hackathons.github.io/max-width/paper.pdf) and [LaTeX source](paper.tex)
- [Repository](https://github.com/ae-hackathons/max-width) and [Lean archive](https://ae-hackathons.github.io/max-width/lean-proof.zip)
- [Verification log](https://ae-hackathons.github.io/max-width/verification.txt) and [reproduction instructions](CHECKING.md)
- [Research context and limitations](REVIEW.md)

Tiago de Gaspari · Math Hackathon · Other

AI assisted with literature review, proof development, formalization, implementation and writing. Independent review of research priority is pending.
