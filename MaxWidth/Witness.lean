import MaxWidth.Tree
noncomputable section
open Finset
namespace MaxWidth
variable {n k d : ℕ} [NeZero n]

def coord (i : Fin n) : V n →ₗ[ℝ] ℝ :=
  (LinearMap.proj i).comp (EuclideanSpace.equiv (Fin n) ℝ).toLinearMap

theorem below (x : V n) (t : ℝ) : peak x ≤ t ↔ ∀ i, x i ≤ t :=
  ⟨fun h i => (le_peak x i).trans h, fun h => sup'_le _ _ (fun i _ => h i)⟩

theorem signed (x : ℝ) : max x 0 - max (-x) 0 = x := by
  rcases le_total x 0 with h|h
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring

/-- Three first-layer rows per pair. The common offset makes every
pair maximum nonnegative before the second ReLU, even on negative inputs. -/
theorem trimmed [NeZero k] {l : ℕ} (hlk : l ≤ k) (covering : n ≤ k+l) (size : k ≤ 2^d) :
    Feasible n (k+k+l) (k+1) d := by
  obtain ⟨p,hp⟩ := cover covering
  let a (i : Fin k) := coord (p (Fin.castAdd l i))
  let c (j : Fin l) := coord (p (Fin.natAdd k j))
  let b (i : Fin k) := if h : i.val < l then c ⟨i.val,h⟩ else a i
  let f := Fin.append a (fun i => -a i)
  let A := join f (fun j : Fin l => c j - a (Fin.castLE hlk j))
  let pos (i : Fin k) : Form (k+k+l) := read (Fin.castAdd l (Fin.castAdd k i))
  let neg (i : Fin k) : Form (k+k+l) := read (Fin.castAdd l (Fin.natAdd k i))
  let pp (i : Fin k) := pos i - neg i +
    (if h : i.val < l then read (Fin.natAdd (k+k) (⟨i.val,h⟩ : Fin l)) else 0)
  let shift := ∑ j, neg j
  let W := join (fun i => pp i + shift) (fun _ : Fin 1 => shift)
  let w (i : Fin k) := read (Fin.castAdd 1 i) - read (Fin.natAdd k (0 : Fin 1))
  apply realize size A W w
  intro x t
  let y := relu (A x)
  have ne (i) : neg i y = max (-a i x) 0 := by
    change max (A x (Fin.castAdd l (Fin.natAdd k i))) 0 = _
    simp only [A,left,f,Fin.append_left,Fin.append_right,LinearMap.neg_apply]
  have po (i) : pos i y = max (a i x) 0 := by
    change max (A x (Fin.castAdd l (Fin.castAdd k i))) 0 = _
    simp only [A,left,f,Fin.append_left,Fin.append_right,LinearMap.neg_apply]
  have val (i) : pp i y = max (a i x) (b i x) := by
    by_cases h : i.val < l
    · let j : Fin l := ⟨i.val,h⟩
      simp only [pp,b,dif_pos h,LinearMap.add_apply,LinearMap.sub_apply,po,ne,signed]
      change a i x + max (A x (Fin.natAdd (k+k) j)) 0 = max (a i x) (c j x)
      rw [show A x (Fin.natAdd (k+k) j) = c j x - a i x from right _ _ _ _,max_diff]
    · simp only [pp,b,dif_neg h,add_zero,LinearMap.sub_apply,po,ne,signed,max_self]
  have hn (i) (_ : i ∈ (univ : Finset (Fin k))) : 0 ≤ neg i y := by
    rw [ne]; exact le_max_right _ _
  have hs : 0 ≤ shift y := by
    rw [show shift = ∑ j, neg j from rfl, LinearMap.sum_apply]
    exact sum_nonneg hn
  have ev (i) : w i (relu (W y)) = max (a i x) (b i x) := by
    have hl : -a i x ≤ shift y := by
      rw [show shift = ∑ j, neg j from rfl, LinearMap.sum_apply]
      exact le_trans (by rw [ne]; exact le_max_left _ _) (single_le_sum hn (mem_univ i))
    change max (W y (Fin.castAdd 1 i)) 0 - max (W y (Fin.natAdd k (0 : Fin 1))) 0 = _
    simp only [W,left,right,LinearMap.add_apply,val,max_eq_left hs]
    rw [max_eq_left (by linarith [le_max_left (a i x) (b i x)]),add_sub_cancel_right]
  change (∀ i, w i (relu (W y)) ≤ t) ↔ _
  simp only [ev,max_le_iff,forall_and,below]
  have e : (∀ i, x (p i) ≤ t) ↔ ∀ i, x i ≤ t := by
    exact ⟨fun h i => by obtain ⟨j,rfl⟩ := hp i; exact h j, fun h i => h (p i)⟩
  rw [← e, both (P := fun i : Fin (k+l) => x (p i) ≤ t)]
  constructor
  · rintro ⟨ha,hb⟩
    refine ⟨ha,?_⟩
    intro j
    have z := hb (Fin.castLE hlk j)
    change c j x ≤ t
    simpa only [b,Fin.coe_castLE,dif_pos j.isLt] using z
  · rintro ⟨ha,hc⟩
    refine ⟨ha,?_⟩
    intro i
    by_cases hi : i.val < l
    · simp only [b,dif_pos hi]
      exact hc ⟨i.val,hi⟩
    · simp only [b,dif_neg hi]
      exact ha i

theorem narrow_second [NeZero k] (covering : n ≤ k+k) (size : k ≤ 2^d) :
    Feasible n (k+k+k) (k+1) d := trimmed le_rfl covering size

/-- For k+1 inputs, use one reference, carry its two signs, and store
the k clipped differences. Then combine its positive part with each
difference, keeping the negative part in a separate channel. -/
theorem narrow_first [NeZero k] (size : k ≤ 2^d) : Feasible (k+1) (k+1+1) (k+1) d := by
  let ref := coord (Fin.natAdd k (0 : Fin 1))
  let f (i : Fin k) := coord (Fin.castAdd 1 i)
  let base := Fin.append (fun i => f i - ref) (fun _ : Fin 1 => ref)
  let A := join base (fun _ : Fin 1 => -ref)
  let p : Form (k+1+1) := read (Fin.castAdd 1 (Fin.natAdd k (0 : Fin 1)))
  let q : Form (k+1+1) := read (Fin.natAdd (k+1) (0 : Fin 1))
  let z (i : Fin k) : Form (k+1+1) := read (Fin.castAdd 1 (Fin.castAdd 1 i))
  let W := join (fun i => p + z i) (fun _ : Fin 1 => q)
  let w (i : Fin k) := read (Fin.castAdd 1 i) - read (Fin.natAdd k (0 : Fin 1))
  apply realize size A W w
  intro x t
  let y := relu (A x)
  have ep : p y = max (ref x) 0 := by
    change max (A x (Fin.castAdd 1 (Fin.natAdd k (0 : Fin 1)))) 0 = _
    simp only [A,left,base,Fin.append_right]
  have eq : q y = max (-ref x) 0 := by
    change max (A x (Fin.natAdd (k+1) (0 : Fin 1))) 0 = _
    simp only [A,right,LinearMap.neg_apply]
  have ez (i) : z i y = max (f i x - ref x) 0 := by
    change max (A x (Fin.castAdd 1 (Fin.castAdd 1 i))) 0 = _
    simp only [A,left,base,Fin.append_left,LinearMap.sub_apply]
  have ev (i) : w i (relu (W y)) = max (ref x) (f i x) := by
    change max (W y (Fin.castAdd 1 i)) 0 - max (W y (Fin.natAdd k (0 : Fin 1))) 0 = _
    simp only [W,left,right,LinearMap.add_apply,ep,ez,eq]
    rw [max_eq_left (add_nonneg (le_max_right _ _) (le_max_right _ _)),
      max_eq_left (le_max_right _ _),add_sub_right_comm,signed,max_diff]
  change (∀ i, w i (relu (W y)) ≤ t) ↔ _
  simp only [ev,max_le_iff,below]
  rw [both (P := fun i : Fin (k+1) => x i ≤ t)]
  simp only [Fin.forall_fin_one]
  exact ⟨fun h => ⟨fun i => (h i).2,(h 0).1⟩,fun h i => ⟨h.2,h.1 i⟩⟩
end MaxWidth
