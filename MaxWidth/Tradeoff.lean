import MaxWidth.Rigidity
noncomputable section
open Module Finset Filter
namespace MaxWidth
variable {n a m : ℕ} [NeZero n] {J : Type} [Fintype J]
  (D : (J → ℝ) →ₗ[ℝ] V n) (L : (J → ℝ) →ₗ[ℝ] R m)

/-- On the positive orthant, a kernel direction can be added to t*w
for t large. Its j-th coordinate cannot be positive: that axis alone
would then beat every coordinate of the original input. -/
theorem no_loss (H : Decoder D L) (inj : Function.Injective D)
    (dim : n ≤ Fintype.card J + 1) : Function.Injective L := by
  classical
  obtain ⟨w,hw,unit⟩ := balance D L H inj
  have up := full_tie D L H dim hw unit
  have bound (v : J → ℝ) (hv : L v = 0) (j : J) : v j ≤ 0 := by
    have ev : ∀ᶠ t : ℝ in atTop, ∀ k, 0 ≤ (t • w + v) k := by
      apply eventually_all.mpr
      intro k
      filter_upwards [(tendsto_id.atTop_mul_const (hw k)).eventually
        (eventually_ge_atTop (-v k))] with t ht
      change -v k ≤ t * w k at ht
      change 0 ≤ t * w k + v k
      linarith
    obtain ⟨t,ht,hp⟩ := (ev.and (eventually_ge_atTop (0 : ℝ))).exists
    let z := t • w + v
    have eq : peak (D z) = peak (D (t • w)) := by
      apply H
      rw [show clip z = z from funext fun i => max_eq_left (ht i),
        show clip (t • w) = t • w from funext fun i =>
          max_eq_left (mul_nonneg hp (hw i).le)]
      simp [z,hv]
    have ub : peak (D z) ≤ t := by
      obtain ⟨i,hi⟩ := hit (D (t • w))
      rw [eq, hi, map_smul, PiLp.smul_apply, smul_eq_mul]
      exact mul_le_of_le_one_right hp (up i)
    let s := z j / w j
    have hs : 0 ≤ s := div_nonneg (ht j) (hw j).le
    have b (k) : (s • (Pi.single j (w j) : J → ℝ)) k ≤ z k := by
      by_cases hk : k = j
      · simp [hk,s,div_mul_cancel₀ _ (hw j).ne']
      · simpa [Pi.single_apply,hk] using (show 0 ≤ z k from ht k)
    obtain ⟨i,hi⟩ := hit (D (s • (Pi.single j (w j) : J → ℝ)))
    have e := hi.trans_le ((positive D L H b i).trans ((le_peak _ i).trans ub))
    rw [map_smul, peak_smul _ _ hs, unit, mul_one] at e
    have h := (div_le_iff₀ (hw j)).mp e
    change t * w j + v j ≤ t * w j at h
    linarith
  intro x y h
  funext i
  have e := bound (x-y) (by rw [map_sub,h,sub_self]) i
  have f := bound (y-x) (by rw [map_sub,h,sub_self]) i
  simp only [Pi.sub_apply] at e f
  linarith

theorem width_pair {A : V n →ₗ[ℝ] R a} {W : R a →ₗ[ℝ] R m}
    (H : Recovers A W) (small : a ≤ n+1) : n ≤ m + 1 := by
  obtain ⟨D',inj,_,h⟩ := slice A W H small
  have dim := size_flat A W H small
  have r := LinearMap.finrank_le_finrank_of_injective
    (no_loss D' (W.comp (fill A)) h inj dim)
  simp only [R, finrank_pi, Fintype.card_fin] at r
  omega

/-- Arbitrary real parameters, finite depth, no skips. -/
theorem Net.tradeoff (N : Net n a m) (plain : N.C = 0)
    (h : ∀ x, N.run 1 x = peak x) : n + 1 ≤ a ∧ (a ≤ n + 1 → n ≤ m + 1) :=
  ⟨(first_min N.A N.W (recovers N plain h)).1, width_pair (recovers N plain h)⟩
end MaxWidth
