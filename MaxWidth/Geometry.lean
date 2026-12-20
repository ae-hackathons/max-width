import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
noncomputable section
open Module Finset
namespace MaxWidth
abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)
variable {n : ℕ}

/-- The projection of the i-th coordinate vector onto a subspace K. -/
def col (K : Submodule ℝ (V n)) (i : Fin n) : V n :=
  K.orthogonalProjection (EuclideanSpace.single i 1)

theorem trace_cols (K : Submodule ℝ (V n)) :
    (∑ i : Fin n, col K i i) = (finrank ℝ K : ℝ) := by
  let P : V n →ₗ[ℝ] K := K.orthogonalProjection.toLinearMap
  have h : P.comp K.subtype = LinearMap.id := by
    ext x
    exact congrArg (fun (z : K) => (z : V n) _) (K.orthogonalProjection_mem_subspace_eq_self x)
  have tr := LinearMap.trace_comp_comm' P K.subtype
  rw [h, LinearMap.trace_id, LinearMap.trace_eq_matrix_trace ℝ
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis] at tr
  rw [← tr, Matrix.trace]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
    OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  rfl

/-- Reflection through K is an isometry. In particular every off-diagonal
entry of an orthogonal projection has magnitude at most one half. -/
theorem col_entry (K : Submodule ℝ (V n)) (i j : Fin n) :
    |2 * col K i j - (if j = i then 1 else 0)| ≤ 1 := by
  have h := PiLp.norm_apply_le (K.reflection (EuclideanSpace.single i 1)) j
  rw [LinearIsometryEquiv.norm_map, EuclideanSpace.norm_single, norm_one,
    Real.norm_eq_abs, Submodule.reflection_apply, PiLp.sub_apply,
    two_smul, PiLp.add_apply, EuclideanSpace.single_apply, ← two_mul] at h
  exact h

/-- An additive error B and a scale-dependent error εr on every cube
of radius r. For positive input dimension these two clauses are precisely
the lower and upper inequalities against the coordinate maximum. -/
def Tracks (f : V n → ℝ) (ε B : ℝ) : Prop :=
  ∀ (x : V n) (r : ℝ), 0 ≤ r → (∀ j, |x j| ≤ r) →
    (∀ i, x i ≤ f x + ε*r + B) ∧
    (∀ t : ℝ, (∀ i, x i ≤ t) → f x ≤ t + ε*r + B)

/-- For a function even on K, a large diagonal entry gives an explicit
pair of inputs forcing a large error. -/
theorem diagonal_bound {f : V n → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hf : Tracks f ε 0) (K : Submodule ℝ (V n))
    (he : ∀ x ∈ K, f x = f (-x)) (i : Fin n) :
    2 * (1 - 2 * ε) * col K i i ≤ 1 := by
  let x := col K i
  have diag : |2 * x i - 1| ≤ 1 := by simpa [x] using col_entry K i i
  have hd : 0 ≤ x i := by linarith [(abs_le.mp diag).1]
  by_cases h : x i ≤ 1/2
  · change 2 * (1 - 2 * ε) * x i ≤ 1
    nlinarith [mul_nonneg hε hd]
  have off (j) (hne : j ≠ i) : |x j| ≤ 1/2 := by
    have hj := col_entry K i j
    rw [if_neg hne, sub_zero, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at hj
    change |col K i j| ≤ 1/2
    linarith
  have cube (j) : |x j| ≤ x i := by
    by_cases e : j = i
    · rw [e, abs_of_nonneg hd]
    exact (off j e).trans (le_of_not_ge h)
  have low := (hf x (x i) hd cube).1 i
  have high := (hf (-x) (x i) hd (by intro j; simpa using cube j)).2 (1/2) (by
    intro j
    change -x j ≤ 1/2
    by_cases e : j = i
    · rw [e]; linarith
    linarith [(abs_le.mp (off j e)).1])
  rw [he x (Submodule.coe_mem _)] at low
  change 2 * (1 - 2 * ε) * x i ≤ 1
  linarith

theorem budget {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (A : V n →ₗ[ℝ] E) {f : V n → ℝ} {ε : ℝ} (hε : 0 ≤ ε) (heps : ε ≤ 1/2)
    (hf : Tracks f ε 0) (he : ∀ x, A x = 0 → f x = f (-x)) :
    2 * (1 - 2 * ε) * ((n : ℝ) - finrank ℝ E) ≤ n := by
  let K := LinearMap.ker A
  have h := Finset.sum_le_sum (s := univ) (fun i _ => diagonal_bound hε hf K
    (fun x hx => he x hx) i)
  rw [← Finset.mul_sum, trace_cols] at h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  have rank := A.finrank_range_add_finrank_ker
  rw [finrank_euclideanSpace_fin] at rank
  have d : n ≤ finrank ℝ E + finrank ℝ K := by
    exact rank.symm.le.trans (Nat.add_le_add_right (Submodule.finrank_le _) _)
  have dr : (n : ℝ) ≤ (finrank ℝ E : ℝ) + finrank ℝ K := by exact_mod_cast d
  exact (mul_le_mul_of_nonneg_left (by linarith : (n : ℝ) - finrank ℝ E ≤ finrank ℝ K)
    (by linarith : 0 ≤ 2 * (1 - 2 * ε))).trans h

end MaxWidth
