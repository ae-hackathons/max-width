# The Cost of a Smaller First Layer

Allow five minutes for slides 1–10. Slides 11–12 give the formal statements. Open [the demo](index.html) and select “All negative” before presenting.

## 1. The Cost of a Smaller First Layer

Why a network that finds the largest number needs more room in its second layer

Tiago de Gaspari    /    AI Math Hackathon

We study exact computation. In this example the network gets five real numbers and must return the largest, every time.

## 2. Which number wins?

−7      −3      −6      −8      −5

The answer is −3. A ReLU neuron takes a weighted sum, adds a bias and replaces any negative result with zero.

How can a network keep enough information to give a negative answer?

We allow four hidden layers of these neurons, followed by a linear readout with a bias. Every connection goes to the next layer. Width means the number of neurons in one layer.

## 3. Can both layers be as small as possible?

Six neurons in layer one force at least five in layer two.

A second network uses eight in the first layer and only four in the second. Both have four hidden layers.

No network can combine six and four.

The horizontal axis counts first-layer neurons. The vertical axis counts second-layer neurons. A question mark identifies a pair whose status this work does not settle. Both networks have to work on every real input.

Five inputs    /    Lean theorem five

## 4. Six neurons can keep one reference value

Use the last input, −5, as the reference.

Four neurons record how far each other input rises above −5. Two more keep the positive and negative parts of −5.

The largest rise is 2. Adding it to −5 gives −3.

The second layer combines the positive part of the reference with each rise and keeps its negative part separately. The last two hidden layers compare the resulting values in pairs.

Example inputs    /    −7, −3, −6, −8, −5

## 5. Eight neurons can compare pairs first

The three candidates are −3, −6 and −5.

Keep the last input. Add 18 to the candidates so all three pass through ReLU. Keep 18 in one more neuron.

Layer two stores 15, 12, 13 and 18. The answer is 15 − 18.

Three neurons per pair encode the positive part of a, the positive part of −a and the positive part of b minus a. The shift is the sum of the three negative parts for the left entries. Two neurons keep the two signs of the last input. The shift is 7 + 6 + 5.

Example inputs    /    −7, −3, −6, −8, −5

## 6. Why the first layer needs six neurons

Start with five equal, very large numbers.

Any one of them could become the winner. If the layer misses a direction of change, a small move one way or the other raises the maximum without changing what the network sees.

Five independent measurements are necessary. A sixth must respond when all five inputs are negative.

Scale inputs up and outputs back down to remove biases. A neuron with negative total weight is off at a large positive tie. At least one such neuron is needed to distinguish negative ties from zero. The argument also works with the signs reversed.

Proof    /    Diagonal.lean

## 7. What can those six neurons remember?

With only six, the reference strategy is forced.

Two neurons keep the signs of one input. Each of the other four measures a positive difference from that reference, up to a change of scale.

Each difference can decide the winner. Losing any of the four can change the answer.

At the positive tie, invert the five surviving measurements. Holding the reference fixed gives four independent directions. A negative step in any of them cannot raise the maximum. A positive step must still win with the others suppressed. This forces four distinct winning coordinates plus one reference. The paper proves the rescaling and the negative-row identity.

Proof    /    Slice.lean, Rigidity.lean and Negative.lean

## 8. Why four measurements still fall short

Lower every input by one. The four differences stay the same, but the answer drops by one.

Suppose layer two has just four neurons. Its linear map on the four differences must be invertible. That lets us offset a change in the reference by changing the differences.

The proof finds two different required answers that ReLU clips to the same four zeros.

With normalized differences, write the code as ReLU(Lu + th) when the reference is −t. Choose p with Lp = −h. Comparing two representations of the same code forces p to be the all-ones vector. Any q with Lq nonnegative must then be nonnegative. Choose v with Lv = ReLU(Lp). Both v and v − p must be nonnegative. At u = tp − v the code is zero but the maximum is at most −1. Zero input also gives zero code and has maximum zero.

Proof    /    Sharp.lean    /    not_onto

## 9. The gap grows with the input count

With 100 inputs, the smallest first layer has 101 neurons. It forces at least 100 in the next layer.

A network with 150 neurons in the first layer can use just 51 in the second. Both examples fit in nine hidden layers.

For every input count of five or more, the two width minima conflict at sufficient fixed depth.

In general let n count inputs and d count hidden layers after layer two. Whenever 2 to the power d is at least n minus one, the pairs (n + 1, n) and (3k, k + 1) work, where k is half of n rounded up. The lower bound holds at any depth.

Lean theorems    /    exact_corner and no_least_pair

## 10. What the result changes

Making one layer as small as possible can rule out a smaller next layer.

The proof covers exact maximum computations on all real inputs. It gives no estimate of training accuracy, runtime or the fewest neurons overall.

The related question for exactly two hidden layers remains open in the sources we checked.

MAX is a building block for piecewise linear functions. Zimmermann’s public research notes ask about minimizing both widths with two hidden layers. We settle a deeper version. The proof treats the two-layer bounds and the earlier rigidity argument as prior work. Priority needs independent review.

Research context    /    Safran, COLT 2026    /    Zimmermann, Max_Caterpillar

## 11. Lean checks the five-input example

The final 2 counts hidden layers after the first two.

Feasible gives a network with the requested first two widths, depth and exact output on every real input. The last line of the statement excludes every pair at or below six and four. The computer checks the constructions as well as the lower bound.

Formal proof    /    MaxWidth.lean    /    five

~~~lean
theorem five : Feasible 5 6 5 2 ∧ Feasible 5 8 4 2 ∧
    ∀ a m, a ≤ 6 → m ≤ 4 → ¬ Feasible 5 a m 2 := by
  refine ⟨narrow_first (k := 4) (by decide),
    trimmed (k := 3) (l := 2) (by decide) (by decide) (by decide), ?_⟩
  intro a m ha hm h
  have := (lower h).2 ha
  omega
~~~

## 12. Lean checks the general tradeoff

Any least pair would violate the second-width lower bound.

The source for the complete project is in the speaker notes across this deck and the Lean archive attached to the PDF. The verification log lists standard axioms. Lean checks the mathematical proof. Literature priority and model interpretation still require review.

Formal proof    /    MaxWidth.lean    /    no_least_pair

~~~lean
theorem no_least_pair (large : 5 ≤ n) (depth : n ≤ 2^d + 1) : ¬ LeastPair n d a m := by
  rintro ⟨h,best⟩
  have first := (best _ _ (exact_corner (by omega) depth).1).1
  have forced := (lower h).2 first
  let k := (n+1)/2
  have : NeZero k := ⟨by unfold k; omega⟩
  have second := (best _ _ (narrow_second (n := n) (k := k) (d := d)
    (by unfold k; omega) (by unfold k; omega))).2
  unfold k at second
  omega
~~~
