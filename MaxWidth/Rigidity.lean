import MaxWidth.Slice
noncomputable section
open Module Finset
namespace MaxWidth
variable {n a m : ℕ} [NeZero n] {J : Type}
  (D : (J → ℝ) →ₗ[ℝ] V n) (L : (J → ℝ) →ₗ[ℝ] R m)

def Decoder : Prop := ∀ u v, L (clip u) = L (clip v) → peak (D u) = peak (D v)

theorem clip_peak (H : Decoder D L) {u} (hu : ∀ j, 0 ≤ u j) :
    peak (-D u) = 0 := by
  obtain ⟨i,hi⟩ := hit (0 : V n)
  rw [← map_neg, H (-u) 0 (by
    congr 1
    funext j
    simp [clip, max_eq_right (neg_nonpos.mpr (hu j))]), map_zero, hi]
  rfl

theorem positive (H : Decoder D L) {u v} (h : ∀ j, u j ≤ v j) (i) : D u i ≤ D v i := by
  have c := clip_peak D L H (u := v-u) (fun j => sub_nonneg.mpr (h j))
  have e := le_peak (-D (v-u)) i
  rw [c, PiLp.neg_apply, map_sub, PiLp.sub_apply] at e
  linarith

theorem peak_smul (x : V n) (s : ℝ) (hs : 0 ≤ s) : peak (s • x) = s * peak x := by
  obtain ⟨i,hi⟩ := hit (s • x)
  obtain ⟨j,hj⟩ := hit x
  have h := le_peak (s • x) j
  simp only [PiLp.smul_apply, smul_eq_mul] at hi h
  exact le_antisymm (hi.trans_le (mul_le_mul_of_nonneg_left (le_peak x i) hs)) (by rwa [hj])

/-- There is a strictly positive vector w on which every single-axis
contribution to the maximum is exactly one. -/
theorem balance [DecidableEq J] (H : Decoder D L) (inj : Function.Injective D) :
    ∃ w : J → ℝ, (∀ j, 0 < w j) ∧ ∀ j, peak (D (Pi.single j (w j))) = 1 := by
  let e (j : J) : J → ℝ := Pi.single j 1
  have pos (j) : 0 < peak (D (e j)) := by
    by_contra! h
    have z : D (e j) = D 0 := by
      ext i
      refine le_antisymm ?_ (positive D L H (fun k => by simp [e, Pi.single_apply]; split <;> simp) i)
      rw [map_zero, PiLp.zero_apply]
      exact (le_peak _ i).trans h
    have f := congrFun (inj z) j
    simp [e] at f
  refine ⟨fun j => (peak (D (e j)))⁻¹, fun j => inv_pos.mpr (pos j), ?_⟩
  intro j
  have e' : Pi.single j (peak (D (e j)))⁻¹ = (peak (D (e j)))⁻¹ • e j := by
    funext k
    by_cases hk : k = j <;> simp [hk,e,Pi.single_apply]
  rw [e', map_smul, peak_smul _ _ (inv_pos.mpr (pos j)).le, inv_mul_cancel₀ (pos j).ne']

/-- One distinct maximizing input coordinate per axis, plus a spare zero.
This exhausts all coordinates and prevents a larger, hidden maximum. -/
theorem full_tie [Fintype J] [DecidableEq J] (H : Decoder D L)
    (dim : n ≤ Fintype.card J + 1) {w : J → ℝ}
    (hw : ∀ j, 0 < w j) (unit : ∀ j, peak (D (Pi.single j (w j))) = 1) :
    ∀ i, D w i ≤ 1 := by
  let e (j) : J → ℝ := Pi.single j (w j)
  have low (j i) : D (e j) i ≤ D w i := by
    apply positive D L H _ i
    intro k
    by_cases hk : k = j
    · simp [e,hk]
    · simpa [e,Pi.single_apply,hk] using (hw k).le
  have witness (j) : ∃ i, D w i = 1 ∧ D (e j) i = 1 := by
    have eq : clip (e j + e j - w) = clip (e j) := by
      funext k
      by_cases hk : k = j
      · simp [clip,e,hk]
      · simp [clip,e,Pi.single_apply,hk, max_eq_right (neg_nonpos.mpr (hw k).le)]
    obtain ⟨i,hi⟩ := hit (D (e j + e j - w))
    rw [H _ (e j) (congrArg L eq), show peak (D (e j)) = 1 from unit j,
      map_sub, map_add, PiLp.sub_apply, PiLp.add_apply] at hi
    have b : D (e j) i ≤ 1 := (le_peak _ i).trans_eq (unit j)
    exact ⟨i, by linarith [low j i], by linarith [low j i]⟩
  choose f hf using witness
  have inj : Function.Injective f := by
    intro j k he
    by_contra h
    have b : D (e j + e k) (f j) ≤ D w (f j) := by
      apply positive D L H _ (f j)
      intro l
      by_cases h1 : l = j
      · simp [e,h1,Pi.single_apply,h]
      by_cases h2 : l = k
      · simp [e,h2,Pi.single_apply,Ne.symm h]
      simpa [e,Pi.single_apply,h1,h2] using (hw l).le
    rw [map_add, PiLp.add_apply, (hf j).2, (hf j).1, he, (hf k).2] at b
    norm_num at b
  obtain ⟨i₀,h₀⟩ := hit (-D w)
  rw [clip_peak D L H (fun j => (hw j).le), PiLp.neg_apply] at h₀
  let g : Option J → Fin n := fun j => j.elim i₀ f
  have ig : Function.Injective g := by
    intro j k h
    cases j <;> cases k
    · rfl
    · rename_i k
      change i₀ = f k at h
      rw [h, (hf k).1] at h₀
      norm_num at h₀
    · rename_i j
      change f j = i₀ at h
      rw [← h, (hf j).1] at h₀
      norm_num at h₀
    · exact congrArg some (inj h)
  have sur := ((Fintype.bijective_iff_injective_and_card g).mpr
    ⟨ig, le_antisymm (Fintype.card_le_of_injective g ig) (by simpa using dim)⟩).2
  intro i
  obtain ⟨_|j, rfl⟩ := sur i
  · change D w i₀ ≤ 1
    linarith
  · exact (hf j).1.le
end MaxWidth
