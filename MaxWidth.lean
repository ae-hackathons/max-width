import MaxWidth.Sharp
import MaxWidth.Witness

/-! Exact MAX on all real inputs, fully connected ReLU networks with
arbitrary real parameters and no skip connections. Depth is held fixed. -/
namespace MaxWidth
variable {n a m d : ℕ} [NeZero n]

def LeastPair (n d a m : ℕ) [NeZero n] : Prop :=
  Feasible n a m d ∧ ∀ b k, Feasible n b k d → a ≤ b ∧ m ≤ k

theorem lower (h : Feasible n a m d) : n + 1 ≤ a ∧ (a ≤ n + 1 → n ≤ m) := by
  obtain ⟨N,hC,_,fit⟩ := h
  exact ⟨(N.tradeoff hC fit).1,N.sharp hC fit⟩

theorem exact_corner (big : 2 ≤ n) (depth : n ≤ 2^d + 1) :
    Feasible n (n+1) n d ∧
    ∀ b k, Feasible n b k d → n+1 ≤ b ∧ (b ≤ n+1 → n ≤ k) := by
  refine ⟨?_,fun _ _ h => lower h⟩
  cases n with
  | zero => omega
  | succ k =>
    have : NeZero k := ⟨by omega⟩
    exact narrow_first (by omega)

/-- d counts the hidden layers following layer two. -/
theorem no_least_pair (large : 5 ≤ n) (depth : n ≤ 2^d + 1) : ¬ LeastPair n d a m := by
  rintro ⟨h,best⟩
  have first := (best _ _ (exact_corner (by omega) depth).1).1
  have forced := (lower h).2 first
  let k := (n+1)/2
  have : NeZero k := ⟨by unfold k; omega⟩
  have second := (best _ _ (narrow_second (n := n) (k := k) (d := d)
    (by unfold k; omega) (by unfold k; omega))).2
  unfold k at second
  omega

theorem five : Feasible 5 6 5 2 ∧ Feasible 5 8 4 2 ∧
    ∀ a m, a ≤ 6 → m ≤ 4 → ¬ Feasible 5 a m 2 := by
  refine ⟨narrow_first (k := 4) (by decide),
    trimmed (k := 3) (l := 2) (by decide) (by decide) (by decide), ?_⟩
  intro a m ha hm h
  have := (lower h).2 ha
  omega

#print axioms Net.sharp
#print axioms lower
#print axioms exact_corner
#print axioms narrow_second
#print axioms trimmed
#print axioms no_least_pair
#print axioms five
#print axioms Net.robust
#print axioms Net.robust_skip
end MaxWidth
