import MaxWidth.Tradeoff
noncomputable section
open Filter Module
namespace MaxWidth
variable {n a m : ℕ} [NeZero n] {A : V n →ₗ[ℝ] R a} {W : R a →ₗ[ℝ] R m}
    {D : (Flat A → ℝ) →ₗ[ℝ] V n}

/-- The one omitted row also vanishes on this slice. For a nonpositive
u, translate D u far down the diagonal. The only active row would then
encode the wrong diagonal input if it had any residual contribution. -/
theorem complete_slice (H : Recovers A W) (small : a ≤ n+1)
    (entry : ∀ u i, 0 ≤ A (diag n) i → A (D u) i = fill A u i)
    (decode : Decoder D (W.comp (fill A))) (u) : A (D u) = fill A u := by
  have card : Fintype.card {i // ¬ 0 ≤ A (diag n) i} ≤ 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    have := (rank_ends A W H).1
    unfold Live at this
    omega
  funext i
  rcases lt_or_ge (A (diag n) i) 0 with hi|hi
  · have zero (v) (hv : ∀ j, 0 ≤ v j) : A (D v) i = 0 := by
      let r := A (D v) i / A (diag n) i
      let t := -|r| - 1
      have ht : t ≤ 0 := by unfold t; linarith [abs_nonneg r]
      have hs : t-r ≤ 0 := by unfold t; linarith [neg_le_abs r]
      have eq : relu (A (-D v + t • diag n)) = relu (A (0 + (t-r) • diag n)) := by
        funext j
        simp only [relu,map_add,map_neg,map_smul,map_zero,Pi.add_apply,Pi.neg_apply,
          Pi.zero_apply,zero_add,Pi.smul_apply,smul_eq_mul]
        rcases lt_or_ge (A (diag n) j) 0 with hj|hj
        · have key : j = i := congrArg Subtype.val ((Fintype.card_le_one_iff.mp card)
            ⟨j,not_le.mpr hj⟩ ⟨i,not_le.mpr hi⟩)
          subst j
          rw [sub_mul t r,show r * A (diag n) i = _ from div_mul_cancel₀ _ hi.ne,sub_eq_add_neg,add_comm]
        have b : 0 ≤ A (D v) j := by
          rw [entry v j hj]
          by_cases hz : A (diag n) j = 0
          · simpa [fill,hz] using hv ⟨j,hz⟩
          · simp [fill,hz]
        rw [max_eq_right (add_nonpos (neg_nonpos.mpr b)
          (mul_nonpos_of_nonpos_of_nonneg ht hj)),
          max_eq_right (mul_nonpos_of_nonpos_of_nonneg hs hj)]
      have e := H _ _ (congrArg W eq)
      obtain ⟨j,hj⟩ := hit (0 : V n)
      rw [shift_peak,shift_peak,clip_peak _ _ decode hv,hj,PiLp.zero_apply] at e
      have hr : r = 0 := by linarith
      exact (div_eq_zero_iff.mp hr).resolve_right hi.ne
    have sub : clip u - clip (-u) = u := by
      funext j
      change max (u j) 0 - max (-u j) 0 = u j
      rcases le_total (u j) 0 with b|b
      · rw [max_eq_right b,max_eq_left (by linarith)]; ring
      · rw [max_eq_left b,max_eq_right (by linarith)]; ring
    rw [← sub,map_sub,map_sub,Pi.sub_apply,zero (clip u) (fun _ => le_max_right _ _),
      zero (clip (-u)) (fun _ => le_max_right _ _)]
    simp [fill,hi.ne]
  · exact entry u i hi

theorem negative_code (N : Net n a m) (plain : N.C = 0)
    (fit : ∀ x, N.run 1 x = peak x)
    (E : (Flat N.A → ℝ) →ₗ[ℝ] V n) (full : ∀ u, N.A (E u) = fill N.A u)
    (u : Flat N.A → ℝ) (hu : ∀ j, 0 ≤ u j) (t : ℝ) (ht : 0 ≤ t) :
    N.tail.run 0 (relu ((N.W.comp (fill N.A)) u + t • N.W (relu (-N.A (diag n))))) =
      peak (E u) - t := by
  have f : relu (N.A (E u + (-t) • diag n)) = fill N.A u + t • relu (-N.A (diag n)) := by
    funext i
    simp only [relu,map_add,map_smul,full,Pi.add_apply,Pi.smul_apply,Pi.neg_apply,smul_eq_mul]
    by_cases hi : N.A (diag n) i = 0
    · have b : 0 ≤ fill N.A u i := by simpa [fill,hi] using hu ⟨i,hi⟩
      simp [hi,max_eq_left b]
    · rw [show fill N.A u i = 0 by simp [fill,hi],zero_add,zero_add,
        mul_max_of_nonneg _ _ ht,mul_zero,neg_mul,mul_neg]
  have e := no_bias N fit (E u + (-t) • diag n)
  simp only [Net.run,Net.second,Net.first,plain,LinearMap.zero_apply,zero_smul,add_zero,
    f,map_add N.W,map_smul N.W,shift_peak] at e
  simpa only [LinearMap.comp_apply, sub_eq_add_neg] using e
end MaxWidth
