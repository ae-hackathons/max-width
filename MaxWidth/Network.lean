import MaxWidth.Geometry

/-! Networks over real inputs, including arbitrary biases. The tail may have
any finite number of further hidden ReLU layers, of arbitrary widths. -/
noncomputable section
open Filter Topology
namespace MaxWidth
abbrev R (a : ℕ) := Fin a → ℝ
variable {a m n : ℕ}

def relu (x : R a) : R a := fun i => max (x i) 0

theorem relu_sub (x : R a) : relu x - relu (-x) = x := by
  funext i
  change max (x i) 0 - max (-x i) 0 = x i
  rcases le_total (x i) 0 with h|h
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring

theorem relu_scale {s : ℝ} (hs : 0 < s) (x : R a) :
    s • relu x = relu (s • x) := by
  funext i
  change s * max (x i) 0 = max (s * x i) 0
  rw [mul_max_of_nonneg _ _ hs.le, mul_zero]

theorem continuous_relu : Continuous (relu : R a → R a) :=
  continuous_pi fun i => (continuous_apply i).max continuous_const

/-- An ordinary affine output, or another affine layer and a ReLU. -/
inductive Tail : ℕ → Type
  | out {d : ℕ} (weight : R d →ₗ[ℝ] ℝ) (bias : ℝ) : Tail d
  | step {d k : ℕ} (weight : R d →ₗ[ℝ] R k) (bias : R k) (rest : Tail k) : Tail d

/-- Scale every bias by t. At t=1 this is the original network. -/
def Tail.run : {d : ℕ} → Tail d → ℝ → R d → ℝ
  | _, .out w b, t, x => w x + t * b
  | _, .step w b rest, t, x => rest.run t (relu (w x + t • b))

theorem Tail.scale (D : Tail m) {s : ℝ} (hs : 0 < s) (x : R m) :
    s * D.run 1 x = D.run s (s • x) := by
  induction D with
  | out w b => simp [run, mul_add]
  | step w b rest ih =>
    rw [run, run, ih, relu_scale hs, smul_add, one_smul, map_smul]

theorem Tail.cont (D : Tail m) (u : ℝ → R m) (hu : Continuous u) :
    Continuous fun t => D.run t (u t) := by
  induction D with
  | out w b =>
    exact (w.continuous_of_finiteDimensional.comp hu).add (continuous_id.mul continuous_const)
  | step w b rest ih =>
    exact ih _ (continuous_relu.comp ((w.continuous_of_finiteDimensional.comp hu).add
      (continuous_id.smul continuous_const)))

/-- A first layer of width a, second layer of width m and arbitrary tail.
C allows a direct linear map from the input to layer two. -/
structure Net (n a m : ℕ) where
  A : V n →ₗ[ℝ] R a
  b : R a
  W : R a →ₗ[ℝ] R m
  C : V n →ₗ[ℝ] R m
  c : R m
  tail : Tail m

/-- An optional scalar skip to the output from the input and first layer. -/
structure Bypass (n a : ℕ) where
  U : R a →ₗ[ℝ] ℝ
  D : V n →ₗ[ℝ] ℝ

namespace Net
variable (N : Net n a m) (S : Bypass n a)
def first (t : ℝ) (x : V n) := relu (N.A x + t • N.b)
def second (t : ℝ) (x : V n) := N.W (N.first t x) + N.C x + t • N.c
def run (t : ℝ) (x : V n) := N.tail.run t (relu (N.second t x))
def skip (t : ℝ) (x : V n) := N.run t x + S.U (N.first t x) + S.D x
def oddMap := N.W.comp N.A + (2 : ℝ) • N.C
def joint := N.oddMap.prod (S.U.comp N.A + (2 : ℝ) • S.D)

theorem first_sub (x : V n) : N.first 0 x - N.first 0 (-x) = N.A x := by
  simp only [first, zero_smul, add_zero, map_neg, relu_sub]

theorem second_sub (x : V n) : N.second 0 x - N.second 0 (-x) = N.oddMap x := by
  simp only [second, zero_smul, add_zero, map_neg, oddMap, LinearMap.add_apply,
    LinearMap.comp_apply, LinearMap.smul_apply, two_smul]
  rw [← N.first_sub x, map_sub]
  abel

theorem even (x : V n) (h : N.oddMap x = 0) : N.run 0 x = N.run 0 (-x) := by
  have e := sub_eq_zero.mp ((N.second_sub x).trans h)
  rw [run, run, e]

theorem skip_even (x : V n) (h : N.joint S x = 0) :
    N.skip S 0 x = N.skip S 0 (-x) := by
  have h₁ : N.oddMap x = 0 := congrArg Prod.fst h
  have h₂ : S.U (N.A x) + 2 * S.D x = 0 := congrArg Prod.snd h
  rw [← N.first_sub x, map_sub] at h₂
  rw [skip, skip, N.even x h₁, map_neg]
  linarith

theorem first_scale {s : ℝ} (hs : 0 < s) (x : V n) :
    s • N.first 1 x = N.first s (s • x) := by
  rw [first, first, relu_scale hs, smul_add, one_smul, map_smul]

theorem scale {s : ℝ} (hs : 0 < s) (x : V n) :
    s * N.run 1 x = N.run s (s • x) := by
  rw [run, run, Tail.scale _ hs, relu_scale hs, second, second, smul_add, smul_add,
    one_smul, ← map_smul, N.first_scale hs, map_smul N.C]

theorem skip_scale {s : ℝ} (hs : 0 < s) (x : V n) :
    s * N.skip S 1 x = N.skip S s (s • x) := by
  rw [skip, skip, mul_add, mul_add, N.scale hs, ← N.first_scale hs, map_smul, map_smul]
  rfl

theorem first_cont (x : V n) : Continuous fun t => N.first t x :=
  continuous_relu.comp (continuous_const.add (continuous_id.smul continuous_const))

theorem cont (x : V n) : Continuous fun t => N.run t x :=
  N.tail.cont _ (continuous_relu.comp (((N.W.continuous_of_finiteDimensional.comp
    (N.first_cont x)).add continuous_const).add (continuous_id.smul continuous_const)))

theorem skip_cont (x : V n) : Continuous fun t => N.skip S t x :=
  ((N.cont x).add (S.U.continuous_of_finiteDimensional.comp (N.first_cont x))).add continuous_const

end Net
end MaxWidth
