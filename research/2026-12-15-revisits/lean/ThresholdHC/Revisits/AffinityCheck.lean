import ThresholdHC.Revisits.AffinityData

/-!
# Kernel-checked inequalities for all 5151 count pairs

Each row checks the squared stopping bound and, below the cap,
the discounted two-child continuation bound. Only integer arithmetic
enters the computation.
-/

namespace ThresholdHC.Revisits.Affinity

theorem root : entry 0 0 = 100000000000000 := by decide +kernel

private def check (j k : Nat) : Bool :=
  decide ((entry j k * den j)^2 ≤ 100000000000000^2 * num j k * num j (j-k)) &&
  (decide (j = 100) || decide (2*999994396*entry j k ≤
    1000000000*(entry (j+1) k + entry (j+1) (k+1))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem verified :
    (List.range 101).all (fun j => (List.range (j+1)).all (check j)) = true := by
  decide +kernel

private theorem pair (j k : Nat) (hj : j ≤ 100) (hk : k ≤ j) :
    check j k = true := by
  exact List.all_eq_true.mp (List.all_eq_true.mp verified j (List.mem_range.mpr
    (Nat.lt_succ_of_le hj))) k (List.mem_range.mpr (Nat.lt_succ_of_le hk))

theorem top (j k : Nat) (hj : j ≤ 100) (hk : k ≤ j) :
    (entry j k * den j)^2 ≤ 100000000000000^2 * num j k * num j (j-k) :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp (pair j k hj hk)).1

theorem step (j k : Nat) (hj : j < 100) (hk : k ≤ j) :
    2*999994396*entry j k ≤ 1000000000*(entry (j+1) k + entry (j+1) (k+1)) := by
  have h := (Bool.and_eq_true_iff.mp (pair j k (Nat.le_of_lt hj) hk)).2
  simpa only [Nat.ne_of_lt hj, decide_false, Bool.false_or, decide_eq_true_eq] using h

end ThresholdHC.Revisits.Affinity
