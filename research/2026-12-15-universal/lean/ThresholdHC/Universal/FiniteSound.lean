import ThresholdHC.Universal.FiniteRows

noncomputable section
namespace ThresholdHC.Universal.Finite
open PackedPoly Moments

def H (D : ℝ) (n : ℕ) := (2*D)^n * (n.factorial:ℝ)

theorem H_succ (D : ℝ) (n : ℕ) :
    H D (n+1) = 2*D*((n:ℝ)+1)*H D n := by
  unfold H
  rw [pow_succ, Nat.factorial_succ]
  push_cast
  ring

theorem H_pos {D : ℝ} (hd : 0 < D) (n : ℕ) : 0 < H D n :=
  mul_pos (by positivity) (by exact_mod_cast n.factorial_pos)

theorem scaled_g (D r : ℝ) (n : ℕ) :
    H D (n+1)*g r (n+1) =
      (2*n+1:ℝ)*D*(H D n*g r n) -
      ((n:ℝ)*(r*D))*((n:ℝ)*(r*D))*(H D (n-1)*g r (n-1)) := by
  cases n with
  | zero => norm_num [g_one,g_zero,H]
            ring
  | succ n =>
    rw [H_succ D (n+1), H_succ D n, Nat.succ_sub_one]
    push_cast
    linear_combination 4 * D^2 * (n+1:ℝ) * H D n * g_two_step r n

theorem rows_rep {b : ℕ} {x D r : ℝ} {a z : Code}
    (hd : Rep b x a D) (hz : Rep b x z (r*D)) (n : ℕ) :
    let v := rows a z n
    Rep b x v.h (H D n) ∧ Rep b x v.c (H D n * cost r n) ∧
    Rep b x v.j (H D n * age r n) ∧ Rep b x v.g (H D n * g r n) ∧
    Rep b x v.prev (H D (n-1) * g r (n-1)) := by
  induction n with
  | zero =>
    have h₀ : Rep b x (lit 0) 0 := by simpa using rep_lit b x 0
    have h₁ : Rep b x (lit 1) 1 := by simpa using rep_lit b x 1
    simpa [rows,H,cost,age,g_zero] using And.intro h₁ (And.intro h₀ (And.intro h₀ (And.intro h₁ h₁)))
  | succ n ih =>
    obtain ⟨hh,hc,hj,hg,hp⟩ := ih
    have hl := ((rep_lit b x 2).mul hd).mul (rep_lit b x (n+1))
    have hn := (rep_lit b x n).mul hz
    simp only [rows, Nat.add_sub_cancel]
    refine ⟨?_,?_,?_,?_,hg⟩
    · simpa only [H_succ, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using hl.mul hh
    · convert hl.mul (hc.add hg) using 1
      rw [H_succ]
      simp only [cost, Finset.sum_range_succ, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
      ring
    · convert hl.mul (hj.add ((rep_lit b x n).mul hg)) using 1
      rw [H_succ]
      simp only [age, Finset.sum_range_succ, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
      ring
    · rw [scaled_g]
      simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using
        (((rep_lit b x (2*n+1)).mul hd).mul hg).sub ((hn.mul hn).mul hp)

set_option maxHeartbeats 2000000 in
theorem margins_rep {b : ℕ} {x : ℝ} (m N : ℕ)
    {D Z h c j q v : ℝ} {d' z' h' c' j' q' v' : Code}
    (hd : Rep b x d' D) (hz : Rep b x z' Z) (hh : Rep b x h' h)
    (hc : Rep b x c' c) (hj : Rep b x j' j) (hv : Rep b x v' v) (hq : Rep b x q' q) :
    let e := margins lit m N d' z' h' c' j' v' q'
    let f := margins (fun i : ℕ => (i:ℝ)) m N D Z h c j v q
    Rep b x e.1 f.1 ∧ Rep b x e.2 f.2 := by
  simp only [margins]
  let L := rep_lit b x
  have P := L (m+1)
  have n := L N
  have A := ((L 120).mul P).sub ((L 1855).mul n)
  have R := P.sub ((L 3).mul n)
  have T₀ := (L 3000).mul (P.sub ((L 2).mul n))
  have T := (T₀.add ((L 1009).mul n)).add (L 2000)
  have S := ((L 43200000000).mul T₀).mul R
  have B := (A.mul (((L 2000).mul n).add A)).mul (hq.sub hv)
  have V := ((L 1000000).mul (((L 3).mul hc).sub (((L 4).mul n).mul hv))).add B
  have U := ((L 1000000).mul ((((L 4).mul hc).add ((L 9).mul hj)).sub ((n.mul n).mul (((L 4).mul hv).add hq)))).add (n.mul B)
  have W := ((((L 5832000000).mul T₀).mul R).mul hc).add ((L 5000).mul (((T.mul R).mul V).add (T₀.mul U)))
  have F := (((L 4000).mul hd).mul hh).sub (hz.mul (((L 2000).mul hc).add (A.mul hq)))
  have X₁ := S.mul F
  have X₂ := ((L 4000).mul hd).mul W
  have Y := (P.mul (X₁.mul X₁)).add ((L 4).mul (X₂.mul X₂))
  have X₃ := (L 1011).mul ((((L 2).mul S).mul hd).mul hh)
  have E := X₃.mul X₃
  exact ⟨(((L 4).mul P).mul E).sub Y, (((L 16).mul (hd.mul hd)).mul E).sub ((hz.mul hz).mul Y)⟩
