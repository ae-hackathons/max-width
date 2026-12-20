import MaxWidth.Network

/-! Second hidden width lower bounds for exact and approximate MAX. -/
noncomputable section
open Module Filter Topology Finset
namespace MaxWidth
variable {a m n : ℕ}

/-- Zoom out along each ray. An additive error and all biases disappear,
but an error proportional to the cube radius survives. -/
theorem zoom (F : ℝ → V n → ℝ) (cont : ∀ x, Continuous fun t => F t x)
    (scale : ∀ {s : ℝ}, 0 < s → ∀ x, s * F 1 x = F s (s • x))
    {ε B : ℝ} (h : Tracks (F 1) ε B) : Tracks (F 0) ε 0 := by
  intro x r hr hx
  have hp : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), 0 < s := self_mem_nhdsWithin
  have local_est (s : ℝ) (hs : 0 < s) :
      (∀ i, x i ≤ F s x + ε*r + s*B) ∧
      (∀ t : ℝ, (∀ i, x i ≤ t) → F s x ≤ t + ε*r + s*B) := by
    have ip := inv_pos.mpr hs
    have z := h (s⁻¹ • x) (s⁻¹ * r) (mul_nonneg ip.le hr) (by
      intro i
      rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos ip]
      exact mul_le_mul_of_nonneg_left (hx i) ip.le)
    have key : s * F 1 (s⁻¹ • x) = F s x := by
      rw [scale hs, smul_inv_smul₀ hs.ne']
    have cancel (u : ℝ) : s * (s⁻¹ * u) = u := mul_inv_cancel_left₀ hs.ne' _
    have err : s * (ε * (s⁻¹ * r)) = ε * r := by rw [mul_left_comm, cancel]
    constructor
    · intro i
      have b := mul_le_mul_of_nonneg_left (z.1 i) hs.le
      rw [PiLp.smul_apply, smul_eq_mul, cancel, mul_add, mul_add, key, err] at b
      exact b
    · intro t ht
      have b := mul_le_mul_of_nonneg_left (z.2 (s⁻¹ * t) (by
        intro i
        rw [PiLp.smul_apply, smul_eq_mul]
        exact mul_le_mul_of_nonneg_left (ht i) ip.le)) hs.le
      rw [key, mul_add, mul_add, cancel, err] at b
      exact b
  have approach (f : ℝ → ℝ) (hf : Continuous f) :
      Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (f 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds hf.continuousAt
  constructor
  · intro i
    have limit := approach (fun s => F s x + ε*r + s*B)
      (((cont x).add continuous_const).add (continuous_id.mul continuous_const))
    simpa using ge_of_tendsto limit (hp.mono (fun s hs => (local_est s hs).1 i))
  · intro t ht
    have limit := approach (fun s => t + ε*r + s*B)
      (continuous_const.add (continuous_id.mul continuous_const))
    simpa using le_of_tendsto_of_tendsto (approach _ (cont x)) limit
      (hp.mono (fun s hs => (local_est s hs).2 t ht))

/-- The true coordinate maximum over a nonempty vector. -/
def peak [NeZero n] (x : V n) : ℝ := univ.sup' univ_nonempty (fun i => x i)

theorem exact_tracks [NeZero n] {f : V n → ℝ} (h : ∀ x, f x = peak x) :
    Tracks f 0 0 := by
  intro x r _ _
  rw [h]
  simp only [zero_mul, add_zero]
  exact ⟨fun i => le_sup' (fun j => x j) (mem_univ i),
    fun _ ht => sup'_le _ _ (fun i _ => ht i)⟩

namespace Net
variable (N : Net n a m) (S : Bypass n a)

theorem robust {ε B : ℝ} (hε : 0 ≤ ε) (heps : ε ≤ 1/2)
    (fit : Tracks (N.run 1) ε B) :
    2 * (1 - 2 * ε) * ((n : ℝ) - m) ≤ n := by
  have h := budget N.oddMap hε heps (zoom N.run N.cont N.scale fit) N.even
  simpa [R, finrank_pi] using h

theorem robust_skip {ε B : ℝ} (hε : 0 ≤ ε) (heps : ε ≤ 1/2)
    (fit : Tracks (N.skip S 1) ε B) :
    2 * (1 - 2 * ε) * ((n : ℝ) - ((m : ℝ) + 1)) ≤ n := by
  have h := budget (N.joint S) hε heps
    (zoom (N.skip S) (N.skip_cont S) (N.skip_scale S) fit) (N.skip_even S)
  simpa [finrank_prod, R, finrank_pi] using h

/-- Even a uniform finite error on all of real space requires this width. -/
theorem uniform_width {B : ℝ} (fit : Tracks (N.run 1) 0 B) : n ≤ 2 * m := by
  have h := N.robust le_rfl (by norm_num) fit
  have : (n : ℝ) ≤ 2 * (m : ℝ) := by linarith
  exact_mod_cast this

/-- Main theorem, no output bypass. The first layer's width is arbitrary. -/
theorem width [NeZero n] (fit : ∀ x, N.run 1 x = peak x) : n ≤ 2 * m :=
  N.uniform_width (exact_tracks fit)

/-- A scalar affine shortcut from the input and/or first hidden layer. -/
theorem width_skip [NeZero n] (fit : ∀ x, N.skip S 1 x = peak x) :
    n ≤ 2 * (m + 1) := by
  have h := N.robust_skip S le_rfl (by norm_num) (exact_tracks fit)
  have : (n : ℝ) ≤ 2 * ((m : ℝ) + 1) := by linarith
  exact_mod_cast this
end Net

/-- The usual two-hidden-layer formula, all three biases, no shortcuts.
Here A and W are arbitrary real weight matrices written as linear maps. -/
theorem two_hidden [NeZero n] (A : V n →ₗ[ℝ] R a) (b : R a)
    (W : R a →ₗ[ℝ] R m) (c : R m) (w : R m →ₗ[ℝ] ℝ) (d : ℝ)
    (exact_max : ∀ x, w (relu (W (relu (A x + b)) + c)) + d = peak x) :
    n ≤ 2 * m := by
  let N : Net n a m := ⟨A, b, W, 0, c, .out w d⟩
  apply N.width
  intro x
  simpa [N, Net.run, Net.second, Net.first, Tail.run] using exact_max x

end MaxWidth
