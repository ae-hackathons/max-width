import MaxWidth.Diagonal
noncomputable section
open Module Filter Finset
namespace MaxWidth
variable {n a m : ℕ} [NeZero n] (A : V n →ₗ[ℝ] R a) (W : R a →ₗ[ℝ] R m)

theorem size_flat (H : Recovers A W) (small : a ≤ n+1) :
    n ≤ Fintype.card (Flat A) + 1 := by
  let S := univ.filter fun i => 0 ≤ A (diag n) i
  let T := univ.filter fun i => 0 ≤ A (-diag n) i
  have e : S ∩ T = univ.filter fun i => A (diag n) i = 0 := by
    ext i
    simp [S, T, le_antisymm_iff, and_comm]
  have s := (rank_ends A W H).1
  have t := (rank_ends A W H).2
  simp only [Live, Fintype.card_subtype] at s t
  change n ≤ S.card at s
  change n ≤ T.card at t
  have u := card_union_add_card_inter S T
  have b := card_le_univ (S ∪ T)
  rw [Fintype.card_fin] at b
  rw [e] at u
  simp only [Flat, Fintype.card_subtype]
  omega

def fill : (Flat A → ℝ) →ₗ[ℝ] R a :=
  LinearMap.pi fun i => if h : A (diag n) i = 0 then LinearMap.proj ⟨i,h⟩ else 0

def clip {J : Type} (x : J → ℝ) := fun j => max (x j) 0

/-- Invert the n surviving rows on a slice where every nonzero-slope
surviving row is held fixed. The negative rows turn off for large t. -/
theorem slice (H : Recovers A W) (small : a ≤ n+1) :
    ∃ D : (Flat A → ℝ) →ₗ[ℝ] V n, Function.Injective D ∧
      (∀ u i, 0 ≤ A (diag n) i → A (D u) i = fill A u i) ∧
      ∀ u v, W (fill A (clip u)) = W (fill A (clip v)) → peak (D u) = peak (D v) := by
  have eq : finrank ℝ (V n) = finrank ℝ (Live A (diag n) → ℝ) := by
    have s := (rank_ends A W H).1
    have t := (first_min A W H).2
    simp only [V, finrank_euclideanSpace_fin, finrank_pi]
    omega
  have j := inject_rows A W H (diag n) (by intros; simp [shift_peak])
  let E := LinearEquiv.ofBijective (rows A (diag n)) ⟨j,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq).mp j⟩
  let D := E.symm.toLinearMap.comp (LinearMap.pi fun i : Live A (diag n) =>
    (LinearMap.proj i.val).comp (fill A))
  have entry (u) (i) (hi : 0 ≤ A (diag n) i) : A (D u) i = fill A u i := by
    exact congrFun (E.apply_symm_apply (fun k => fill A u k.val)) ⟨i,hi⟩
  have inj : Function.Injective D := by
    have val (u) (i : Flat A) : A (D u) i.val = u i := by
      rw [entry u i.val (le_of_eq i.property.symm)]
      simp [fill, i.property]
    intro u v h
    funext i
    rw [← val u, ← val v, h]
  refine ⟨D, inj, entry, ?_⟩
  intro u v h
  have repr (z) : ∀ᶠ t : ℝ in atTop,
      relu (A (D z + t • diag n)) = relu (t • A (diag n)) + fill A (clip z) := by
    filter_upwards [freeze A (D z) (diag n), eventually_ge_atTop (0 : ℝ)] with t ht h0
    funext i
    rcases lt_trichotomy (A (diag n) i) 0 with hi|hi|hi
    · rw [ht i hi]
      simp [relu, fill, hi.ne, max_eq_right (mul_nonpos_of_nonneg_of_nonpos h0 hi.le)]
    · simp [relu, entry z i hi.ge, fill, hi, clip]
    · simp [relu, entry z i hi.le, fill, hi.ne']
  obtain ⟨t,hu,hv⟩ := ((repr u).and (repr v)).exists
  have f := H (D u + t • diag n) (D v + t • diag n) (by rw [hu, hv, map_add, map_add, h])
  rwa [shift_peak, shift_peak, add_left_inj] at f
end MaxWidth
