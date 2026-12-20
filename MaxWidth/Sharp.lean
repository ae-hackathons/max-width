import MaxWidth.Negative
noncomputable section
open Module Finset Filter
namespace MaxWidth
variable {n a m : ℕ} [NeZero n] {J : Type} [Fintype J]
  (D : (J → ℝ) →ₗ[ℝ] V n) (L : (J → ℝ) →ₗ[ℝ] R m)

omit [Fintype J] in
theorem axis_bound [DecidableEq J] (H : Decoder D L) {w : J → ℝ}
    (hw : ∀ j, 0 < w j) (unit : ∀ j, peak (D (Pi.single j (w j))) = 1)
    (z : J → ℝ) (hz : ∀ j, 0 ≤ z j) (j) : z j ≤ peak (D z) * w j := by
  let s := z j / w j
  have hs : 0 ≤ s := div_nonneg (hz j) (hw j).le
  have b (k) : (s • (Pi.single j (w j) : J → ℝ)) k ≤ z k := by
    by_cases hk : k = j
    · simp [hk,s,div_mul_cancel₀ _ (hw j).ne']
    · simpa [Pi.single_apply,hk] using hz k
  obtain ⟨i,hi⟩ := hit (D (s • (Pi.single j (w j) : J → ℝ)))
  have e := hi.trans_le ((positive D L H b i).trans (le_peak _ i))
  rw [map_smul, peak_smul _ _ hs, unit, mul_one] at e
  exact (div_le_iff₀ (hw j)).mp e

theorem room {w : J → ℝ} (hw : ∀ j, 0 < w j) (v : J → ℝ) :
    ∀ᶠ t : ℝ in atTop, ∀ j, 0 ≤ (t • w - v) j := by
  apply eventually_all.mpr
  intro j
  filter_upwards [(tendsto_id.atTop_mul_const (hw j)).eventually
    (eventually_ge_atTop (v j))] with t ht
  exact sub_nonneg.mpr ht

/-- A square invertible linear code followed by clipping cannot keep
track of the negative diagonal shift. -/
theorem not_onto (H : Decoder D L) (inj : Function.Injective D)
    (dim : n ≤ Fintype.card J + 1)
    (h : R m) (F : R m → ℝ)
    (code : ∀ u : J → ℝ, (∀ j, 0 ≤ u j) → ∀ t : ℝ, 0 ≤ t →
      F (relu (L u + t • h)) = peak (D u) - t) : ¬ Function.Surjective L := by
  classical
  intro sur
  obtain ⟨w,hw,unit⟩ := balance D L H inj
  have up := full_tie D L H dim hw unit
  have axis := axis_bound D L H hw unit
  obtain ⟨p,hp⟩ := sur (-h)
  have f0 : F 0 = 0 := by
    have e := code 0 (fun _ => le_rfl) 0 le_rfl
    obtain ⟨i,hi⟩ := hit (0 : V n)
    have zero : relu (0 : R m) = 0 := by funext j; simp [relu]
    simpa [zero,hi] using e
  have pw : ∀ j, w j ≤ p j := by
    obtain ⟨c,hc,h0⟩ := ((room hw p).and (eventually_ge_atTop 0)).exists
    have e := code (c • w - p) hc 0 le_rfl
    have b := code (c • w) (fun j => mul_nonneg h0 (hw j).le) 1 zero_le_one
    rw [map_sub,hp,sub_neg_eq_add,zero_smul,add_zero,sub_zero] at e
    rw [one_smul,e] at b
    obtain ⟨i,hi⟩ := hit (D (c • w))
    have le : peak (D (c • w)) ≤ c := by
      rw [hi,map_smul,PiLp.smul_apply,smul_eq_mul]
      exact mul_le_of_le_one_right h0 (up i)
    intro j
    have y := axis _ hc j
    rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,b] at y
    nlinarith [mul_le_mul_of_nonneg_right le (hw j).le]
  have pos (j) := lt_of_lt_of_le (hw j) (pw j)
  have lost (q : J → ℝ) (hq : ∀ i, 0 ≤ L q i) (t : ℝ) (ht : 0 ≤ t)
      (hz : ∀ j, 0 ≤ (t • p - q) j) : peak (D (t • p - q)) = t := by
    have e := code _ hz t ht
    have z : relu (L (t • p - q) + t • h) = 0 := by
      rw [map_sub,map_smul,hp,smul_neg]
      funext i
      simp only [relu,Pi.add_apply,Pi.sub_apply,Pi.neg_apply,Pi.zero_apply]
      exact max_eq_right (by linarith [hq i])
    rw [z,f0] at e
    exact sub_eq_zero.mp e.symm
  have invpos (q) (hq : ∀ i, 0 ≤ L q i) (j) : 0 ≤ q j := by
    obtain ⟨t,hz,ht⟩ := ((room pos q).and (eventually_ge_atTop 0)).exists
    have b := axis _ hz j
    rw [lost q hq t ht hz,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at b
    linarith [mul_le_mul_of_nonneg_left (pw j) ht]
  obtain ⟨v,hv⟩ := sur (relu (L p))
  have vp (j) : p j ≤ v j := by
    have b := invpos (v-p) (by
      intro i
      rw [map_sub,hv,Pi.sub_apply]
      exact sub_nonneg.mpr (le_max_left _ _)) j
    exact sub_nonneg.mp b
  have one : peak (D p) = 1 := by
    simpa using lost 0 (by simp) 1 zero_le_one (by simpa using fun j => (pos j).le)
  obtain ⟨t,hz,ht⟩ := ((room pos v).and (eventually_ge_atTop 1)).exists
  have e := lost v (by rw [hv]; exact fun i => le_max_right _ _) t (by linarith) hz
  obtain ⟨i,hi⟩ := hit (D (t • p - v))
  have le := positive D L H (u := t • p - v) (v := (t-1) • p) (by
    intro j
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    linarith [vp j]) i
  have b := (hi.trans_le le).trans (le_peak _ i)
  rw [e,map_smul,peak_smul _ _ (by linarith),one] at b
  linarith

theorem Net.sharp (N : Net n a m) (plain : N.C = 0)
    (fit : ∀ x, N.run 1 x = peak x) (small : a ≤ n+1) : n ≤ m := by
  have H := recovers N plain fit
  obtain ⟨D',inj,entry,h⟩ := slice N.A N.W H small
  let L' := N.W.comp (fill N.A)
  have dim := size_flat N.A N.W H small
  have full := complete_slice H small entry h
  have r := no_loss D' L' h inj dim
  have ns := not_onto D' L' h inj dim _ _ (negative_code N plain fit D' full)
  have less := LinearMap.finrank_le_finrank_of_injective r
  have ne : finrank ℝ (Flat N.A → ℝ) ≠ finrank ℝ (R m) :=
    fun e => ns ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank e).mp r)
  simp only [R,finrank_pi,Fintype.card_fin] at less ne
  omega
end MaxWidth
