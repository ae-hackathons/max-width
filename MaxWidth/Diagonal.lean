import MaxWidth.Bounds
noncomputable section
open Module Filter Topology Finset
namespace MaxWidth
variable {n a m : ℕ} [NeZero n]

theorem le_peak (x : V n) (i) : x i ≤ peak x :=
  le_sup' (fun j => x j) (mem_univ i)

theorem hit (x : V n) : ∃ i, peak x = x i := by
  obtain ⟨i, _, h⟩ := exists_mem_eq_sup' univ_nonempty (fun i => x i)
  exact ⟨i,h⟩

def diag (n : ℕ) : V n := (EuclideanSpace.equiv (Fin n) ℝ).symm (fun _ => 1)

omit [NeZero n] in
@[simp] theorem diag_val (i : Fin n) : diag n i = 1 := rfl

theorem shift_peak (x : V n) (t : ℝ) : peak (x + t • diag n) = peak x + t := by
  obtain ⟨i, hi⟩ := hit (x + t • diag n)
  obtain ⟨j, hj⟩ := hit x
  have h := le_peak (x + t • diag n) j
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, diag_val, mul_one] at hi h
  linarith [le_peak x i]

theorem no_bias (N : Net n a m) (h : ∀ x, N.run 1 x = peak x) :
    ∀ x, N.run 0 x = peak x := by
  intro x
  obtain ⟨i,hi⟩ := hit x
  obtain ⟨j,_,hj⟩ := exists_mem_eq_sup' univ_nonempty (fun k => |x k|)
  have e := zoom N.run N.cont N.scale (exact_tracks h) x |x j| (abs_nonneg _) (by
    intro k
    rw [← hj]
    exact le_sup' (fun l => |x l|) (mem_univ k))
  exact le_antisymm (by simpa using e.2 (peak x) (le_peak x))
    (by rw [hi]; simpa using e.1 i)

/-- All downstream computation, including the second ReLU, is unrestricted here. -/
def Recovers (A : V n →ₗ[ℝ] R a) (W : R a →ₗ[ℝ] R m) : Prop :=
  ∀ x y, W (relu (A x)) = W (relu (A y)) → peak x = peak y

theorem recovers (N : Net n a m) (plain : N.C = 0)
    (h : ∀ x, N.run 1 x = peak x) : Recovers N.A N.W := by
  intro x y he
  rw [← no_bias N h, ← no_bias N h]
  simp only [Net.run, Net.second, Net.first, plain, zero_smul, add_zero,
    LinearMap.zero_apply, he]

variable (A : V n →ₗ[ℝ] R a) (W : R a →ₗ[ℝ] R m)

abbrev Live (d : V n) := { i : Fin a // 0 ≤ A d i }
abbrev Flat := { i : Fin a // A (diag n) i = 0 }

def rows (d : V n) : V n →ₗ[ℝ] (Live A d → ℝ) :=
  LinearMap.pi fun i => (LinearMap.proj i.val).comp A

omit [NeZero n] in
theorem freeze (x d : V n) :
    ∀ᶠ t : ℝ in atTop, ∀ i, A d i < 0 → relu (A (x + t • d)) i = 0 := by
  apply eventually_all.mpr
  intro i
  by_cases h : A d i < 0
  · have h' := (tendsto_id.atTop_mul_const (neg_pos.mpr h)).eventually
      (eventually_ge_atTop (A x i))
    filter_upwards [h'] with t ht _
    change A x i ≤ t * -A d i at ht
    simp only [relu, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact max_eq_right (by linarith)
  · exact Eventually.of_forall fun _ e => (h e).elim

theorem inject_rows (H : Recovers A W) (d : V n)
    (hd : ∀ x t, peak (x + t • d) = peak x + t * d (Classical.arbitrary (Fin n))) :
    Function.Injective (rows A d) := by
  have flat (x : V n) (hx : rows A d x = 0) : peak x = 0 := by
    obtain ⟨t,ht,hs⟩ := ((freeze A x d).and (freeze A 0 d)).exists
    have eq : relu (A (x + t • d)) = relu (A (0 + t • d)) := by
      funext i
      rcases lt_or_ge (A d i) 0 with hi|hi
      · rw [ht i hi, hs i hi]
      · have hi' : A x i = 0 := congrFun hx ⟨i,hi⟩
        simp [relu, hi']
    have he := H _ _ (congrArg W eq)
    obtain ⟨j,hj⟩ := hit (0 : V n)
    rw [hd, hd, hj, PiLp.zero_apply] at he
    linarith
  intro x y h
  have hp := flat (x-y) (by rw [map_sub, h, sub_self])
  have hm := flat (y-x) (by rw [map_sub, h, sub_self])
  ext i
  have e := le_peak (x-y) i
  have f := le_peak (y-x) i
  simp only [PiLp.sub_apply] at e f
  linarith

theorem rank_ends (H : Recovers A W) :
    n ≤ Fintype.card (Live A (diag n)) ∧ n ≤ Fintype.card (Live A (-diag n)) := by
  constructor
  · have r := LinearMap.finrank_le_finrank_of_injective
      (inject_rows A W H (diag n) (by intros; simp [shift_peak]))
    simpa [V, finrank_pi] using r
  · have r := LinearMap.finrank_le_finrank_of_injective
      (inject_rows A W H (-diag n) (by intros; simp [smul_neg, ← neg_smul, shift_peak]))
    simpa [V, finrank_pi] using r

theorem first_min (H : Recovers A W) :
    n + 1 ≤ a ∧ Fintype.card (Live A (diag n)) < a := by
  have some_neg : ∃ i, A (diag n) i < 0 := by
    by_contra! h
    have e : relu (A (0 + (-1 : ℝ) • diag n)) = relu (A 0) := by
      funext i
      simp [relu, max_eq_right (neg_nonpos.mpr (h i))]
    have f := H _ _ (congrArg W e)
    rw [shift_peak] at f
    linarith
  obtain ⟨i,hi⟩ := some_neg
  have lt : Fintype.card (Live A (diag n)) < a := by
    simpa only [Fintype.card_fin] using Fintype.card_subtype_lt
      (p := fun j => 0 ≤ A (diag n) j) (x := i) (not_le.mpr hi)
  exact ⟨Nat.succ_le_of_lt (lt_of_le_of_lt (rank_ends A W H).1 lt), lt⟩
end MaxWidth
