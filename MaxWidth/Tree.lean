import MaxWidth.Diagonal
noncomputable section
open Finset
namespace MaxWidth
variable {n a m k : ℕ}

def Tail.depth : {m : ℕ} → Tail m → ℕ
  | _, .out _ _ => 0
  | _, .step _ _ t => t.depth + 1

abbrev Form (m : ℕ) := R m →ₗ[ℝ] ℝ
def read (i : Fin m) : Form m := LinearMap.proj i
def join {U : Type} [AddCommGroup U] [Module ℝ U]
    (f : Fin m → U →ₗ[ℝ] ℝ) (g : Fin k → U →ₗ[ℝ] ℝ) : U →ₗ[ℝ] R (m+k) :=
  LinearMap.pi (Fin.append f g)

@[simp] theorem left {U : Type} [AddCommGroup U] [Module ℝ U]
    (f : Fin m → U →ₗ[ℝ] ℝ) (g : Fin k → U →ₗ[ℝ] ℝ) (x : U) (i : Fin m) :
    join f g x (Fin.castAdd k i) = f i x := by simp [join]
@[simp] theorem right {U : Type} [AddCommGroup U] [Module ℝ U]
    (f : Fin m → U →ₗ[ℝ] ℝ) (g : Fin k → U →ₗ[ℝ] ℝ) (x : U) (i : Fin k) :
    join f g x (Fin.natAdd m i) = g i x := by simp [join]

theorem both {P : Fin (m+k) → Prop} : (∀ i, P i) ↔
    (∀ i, P (Fin.castAdd k i)) ∧ (∀ j, P (Fin.natAdd m j)) :=
  ⟨fun h => ⟨fun _ => h _, fun _ => h _⟩, fun h => Fin.addCases h.1 h.2⟩

theorem max_diff (x y : ℝ) : x + max (y-x) 0 = max x y := by
  rcases le_total x y with h|h
  · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right h]; ring
  · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left h, add_zero]

/-- Reduce 2^d linear forms of a nonnegative input in d hidden layers.
The affine output is not counted as a hidden layer. -/
theorem tree (d : ℕ) (w : Fin (2^d) → Form m) :
    ∃ T : Tail m, T.depth = d ∧ ∀ x : R m, (∀ i, 0 ≤ x i) →
      ∀ t : ℝ, T.run 1 x ≤ t ↔ ∀ i, w i x ≤ t := by
  induction d generalizing m with
  | zero =>
    refine ⟨.out (w 0) 0, rfl, ?_⟩
    intro x _ t
    simp [Tail.run,Fin.forall_fin_one]
  | succ d ih =>
    revert w
    rw [pow_succ, mul_two]
    intro w
    let k := 2^d
    let f (i : Fin k) := w (Fin.castAdd k i)
    let g (i : Fin k) := w (Fin.natAdd k i)
    let A := join (@read m) (fun i => g i - f i)
    let keep : R (m+k) →ₗ[ℝ] R m := LinearMap.pi fun i => read (Fin.castAdd k i)
    let h (i : Fin k) := (f i).comp keep + read (Fin.natAdd m i)
    obtain ⟨T,hT,r⟩ := ih h
    refine ⟨.step A 0 T, by simp [Tail.depth,hT], ?_⟩
    intro x hx t
    have l : keep (relu (A x)) = x := by
      funext i
      change max (A x (Fin.castAdd k i)) 0 = x i
      rw [show A x (Fin.castAdd k i) = x i from left _ _ _ _, max_eq_left (hx i)]
    have vals (i) : h i (relu (A x)) = max (f i x) (g i x) := by
      change f i (keep (relu (A x))) + max (A x (Fin.natAdd m i)) 0 = _
      rw [l, show A x (Fin.natAdd m i) = g i x - f i x from right _ _ _ _, max_diff]
    simp only [Tail.run, one_smul, add_zero, r (relu (A x)) (fun i => le_max_right _ _) t, vals, max_le_iff,
      forall_and]
    exact (both (P := fun i : Fin (k+k) => w i x ≤ t)).symm

theorem cover [NeZero n] (hn : n ≤ k) : ∃ p : Fin k → Fin n, Function.Surjective p := by
  let p (i : Fin k) : Fin n := if h : i.val < n then ⟨i.val,h⟩ else 0
  exact ⟨p, fun i => ⟨Fin.castLE hn i, by simp [p,i.isLt]⟩⟩

/-- d counts the layers after the first two. -/
def Feasible (n a m d : ℕ) [NeZero n] : Prop :=
  ∃ N : Net n a m, N.C = 0 ∧ N.tail.depth = d ∧ ∀ x, N.run 1 x = peak x

theorem realize [NeZero n] [NeZero k] {d : ℕ} (size : k ≤ 2^d)
    (A : V n →ₗ[ℝ] R a) (W : R a →ₗ[ℝ] R m) (w : Fin k → Form m)
    (h : ∀ x t, (∀ i, w i (relu (W (relu (A x)))) ≤ t) ↔ peak x ≤ t) :
    Feasible n a m d := by
  obtain ⟨p,hp⟩ := cover size
  obtain ⟨T,ht,tr⟩ := tree d (w ∘ p)
  refine ⟨⟨A,0,W,0,0,T⟩,rfl,ht,?_⟩
  intro x
  simp only [Net.run,Net.second,Net.first,LinearMap.zero_apply,smul_zero,add_zero]
  have he (t) : T.run 1 (relu (W (relu (A x)))) ≤ t ↔ peak x ≤ t := by
    rw [tr (relu (W (relu (A x)))) (fun i => le_max_right _ _), ← h]
    exact ⟨fun hh i => by obtain ⟨j,rfl⟩ := hp i; exact hh j, fun hh j => hh (p j)⟩
  exact le_antisymm ((he _).mpr le_rfl) ((he _).mp le_rfl)
end MaxWidth
