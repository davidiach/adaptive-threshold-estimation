import ThresholdHC.Universal.RenewalAge

/-!
# Variance of the retained mean under a deterministic work budget

Combine the size-biased reciprocal-count identity with age contraction.
A pointwise square bound removes centering in the last step.
-/
namespace ThresholdHC.Universal.Renewal.Law
noncomputable section
open Finset

variable {α : Type} [Fintype α] (P : Law α) (z : α → ℝ)
  {N t k m d : ℕ}

private theorem delayed_mono (hN : ∀ a, P.c a ≤ N) (ht : 2*N ≤ t)
    {f g : ℕ → State → ℝ}
    (h : ∀ n u, u.1 ≤ t → t < u.1 + N → f n u ≤ g n u) :
    P.delayed z t k f ≤ P.delayed z t k g := by
  refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_
    (div_nonneg (mul_nonneg (P.nonneg a) (Nat.cast_nonneg _)) P.cost_pos.le)
  have := hN a
  refine P.completed_mono z hN (by omega) fun n u _ _ h1 h2 => ?_
  apply h <;> simp only [step, Prod.fst_add] <;> omega

private theorem inv_line {x w s v : ℝ} (hv : 0 < v) (hw : 0 < w-2*v)
    (hs : w-2*v ≤ s) (hxs : x + s = w) (hx : 0 ≤ x) :
    s⁻¹ ≤ (1+x/(w-2*v))/w := by
  have hw' : 0 < w := by linarith
  have hs' : 0 < s := hw.trans_le hs
  rw [le_div_iff₀ hw']
  subst w
  have hw'' : 0 < x+s-2*v := by linarith
  have hdiv : x/s ≤ x/(x+s-2*v) := div_le_div_of_nonneg_left hx hw'' hs
  rw [show s⁻¹ * (x+s) = 1+x/s by field_simp; ring]
  exact add_le_add_right hdiv _

/-- Reciprocal count in an ordinary process after consuming d units.
The bound keeps the dependence on d. -/
theorem reciprocal_bound (hN : ∀ a, P.c a ≤ N) (hr : Regular N P.survival)
    (hm : 14*N ≤ m+1) (hd : d ≤ N) (hk : m-d ≤ k) :
    P.completed z (m-d) (k+1) (fun n _ => (n:ℝ)⁻¹) ≤
      P.cost / (m+1:ℝ) * (1 + ((d:ℝ)+1+(((N:ℝ)-1)/3+0.003*N)) / (m+1-2*(N:ℝ))) := by
  have hNpos : 1 ≤ N := by exact_mod_cast P.one_le_cost.trans (P.cost_le hN)
  have hp : (0:ℝ) < N := by exact_mod_cast hNpos
  have hh : (14:ℝ)*N ≤ m+1 := by exact_mod_cast hm
  have hw : (0:ℝ) < m+1-2*(N:ℝ) := by linarith
  have ht : 12*N ≤ m-d+1 := by omega
  have hkpos : 0 < k := by omega
  have hfit (a : α) : P.c a ≤ m-d := by have := hN a; omega
  let w := (m+1:ℝ)
  let r := 1 / (w - 2*N) / w
  let b := (1+((d:ℝ)+1)/(w-2*N))/w
  have hrpos : 0 ≤ r := by
    have hw' : 0 < w-2*N := hw
    have := show 0 < w by dsimp [w]; positivity
    dsimp [r]; positivity
  rw [P.reciprocal z hfit]
  calc
    _ ≤ P.cost * P.delayed z (m-d) k
        (fun _ u => b + r * ((m-d-u.1:ℕ):ℝ)) := by
      refine mul_le_mul_of_nonneg_left (P.delayed_mono z hN (by omega) ?_) P.cost_pos.le
      intro n u hl hu
      let x : ℝ := d+1+((m-d-u.1:ℕ):ℝ)
      have hs : w - 2*N ≤ (u.1:ℝ) := by
        dsimp [w]
        rw [sub_le_iff_le_add]
        exact_mod_cast (show m+1 ≤ u.1+2*N by omega)
      have hx : x + u.1 = w := by
        dsimp [x,w]
        exact_mod_cast (show d+1+(m-d-u.1)+u.1=m+1 by omega)
      refine (inv_line hp hw hs hx (by dsimp [x]; positivity)).trans_eq ?_
      dsimp [x,b,r,w]
      ring
    _ = P.cost * (b + r * P.delayed z (m-d) k
        (fun _ u => ((m-d-u.1:ℕ):ℝ))) := by
      rw [P.delayed_add, P.delayed_const z hk hkpos, P.delayed_mul]
    _ ≤ P.cost * (b + r * (((N:ℝ)-1)/3+0.003*N)) := by
      gcongr
      · exact P.cost_pos.le
      · exact P.age_delayed z hN hr ht hk
    _ = _ := by dsimp [b,r,w]; ring

private theorem remove_center {x K : ℝ} (z u : ℝ)
    (hx : 0 ≤ x) (h1 : x ≤ 1) (hK : 3 < K) :
    (1/(K-2)) * x * (z-u)^2 ≤ (1/(K-3)) * x * z^2 + u^2 := by
  have hp : 0 < K-2 := by linarith
  have hq : 0 < K-3 := by linarith
  have h : (z-u)^2 / (K-2) ≤ z^2 / (K-3) + u^2 := by
    field_simp
    linarith only [sq_nonneg (z+(K-3)*u)]
  calc
    _ = x * ((z-u)^2/(K-2)) := by ring
    _ ≤ x * (z^2/(K-3)+u^2) := mul_le_mul_of_nonneg_left h hx
    _ ≤ _ := by
      rw [mul_add]
      refine add_le_add (le_of_eq ?_) (mul_le_of_le_one_left (sq_nonneg u) h1)
      ring

private theorem centered_sum {x : α → ℝ} (hx : ∀ a, 0 ≤ x a) (h1 : ∀ a, x a ≤ 1)
    {D K : ℝ} (hd : 1 ≤ D) (hk : 3 < K) :
    ∑ a, P.p a * (z a-P.mean z)^2 * (D + 1/(K-2)*x a) ≤
      ∑ a, P.p a * z a ^ 2 * (D + 1/(K-3)*x a) := by
  let u := P.mean z
  let E := ∑ a, P.p a * z a ^ 2 * (D + 1/(K-3)*x a)
  calc
    _ ≤ E + ((D+1)*u^2 * (∑ a, P.p a) - 2*D*u * ∑ a, P.p a * z a) := by
      unfold E
      rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      refine sum_le_sum fun a _ => ?_
      have h := mul_le_mul_of_nonneg_left (remove_center (z a) u (hx a) (h1 a) hk)
        (P.nonneg a)
      change P.p a * (z a-u)^2 * _ ≤ _
      linarith only [h]
    _ ≤ E := by
      rw [P.total]
      change E + ((D+1)*u^2*1 - 2*D*u*u) ≤ E
      linarith only [mul_nonneg (sub_nonneg.mpr hd) (sq_nonneg u)]

/-- Variance inequality (4) including the last centering correction.
All inputs are properties of the costs. The scores are unrestricted. -/
theorem retained_variance (hN : ∀ a, P.c a ≤ N) (hr : Regular N P.survival)
    (hm : 14*N ≤ m+1) :
    let K := (m+1:ℝ) / N
    let D := 1 + (((1+2/(N:ℝ))/3+0.003)/(K-2))
    let R := 1 / (K-3)
    P.completed z m (m+1) (fun n u => (u.2 / n - P.mean z)^2) ≤
      P.cost / (m+1:ℝ) * (∑ a, P.p a * z a ^ 2 * (D + R * P.c a / N)) := by
  have hNpos : 1 ≤ N := by exact_mod_cast P.one_le_cost.trans (P.cost_le hN)
  have hp : (0:ℝ) < N := by exact_mod_cast hNpos
  have hh : (14:ℝ)*N ≤ m+1 := by exact_mod_cast hm
  let K := (m+1:ℝ) / N
  let D := 1 + (((1+2/(N:ℝ))/3+0.003)/(K-2))
  have hk : 3 < K := (lt_div_iff₀ hp).mpr (by linarith)
  have hk' : 0 < K-2 := by linarith
  have hd : 1 ≤ D := by dsimp only [D]; exact le_add_of_nonneg_right (by positivity)
  have hpc : 0 ≤ P.cost / (m+1:ℝ) := div_nonneg P.cost_pos.le (by positivity)
  let x := fun a => (P.c a:ℝ)/N
  have hx (a : α) : 0 ≤ x a := by dsimp [x]; positivity
  have h1 (a : α) : x a ≤ 1 := (div_le_one hp).mpr (by exact_mod_cast hN a)
  have eq (a : α) :
      1 + ((P.c a:ℝ)+1+(((N:ℝ)-1)/3+0.003*N)) / (m+1-2*(N:ℝ)) =
      D + 1/(K-2) * x a := by
    have hw : (0:ℝ) < m+1-2*(N:ℝ) := by linarith
    have he : K-2 = (m+1-2*(N:ℝ)) / N := by dsimp [K]; field_simp
    dsimp only [D, x]
    rw [he]
    field_simp
    ring
  have ht : 2*N ≤ m := by omega
  have hv := P.variance z hN ht (k := m-1) (by omega)
  rw [show m-1+2=m+1 by omega] at hv
  refine hv.trans ?_
  calc
    _ ≤ P.cost / (m+1:ℝ) *
        ∑ a, P.p a * (z a-P.mean z)^2 * (D + 1/(K-2)*x a) := by
      rw [mul_sum]
      refine sum_le_sum fun a _ => ?_
      have hb := P.reciprocal_bound z hN hr hm (hN a) (k := m-1) (by have := P.pos a; omega)
      rw [eq] at hb
      refine (mul_le_mul_of_nonneg_left hb
        (mul_nonneg (P.nonneg a) (sq_nonneg (z a-P.mean z)))).trans_eq ?_
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hpc
      refine (P.centered_sum z hx h1 hd hk).trans_eq ?_
      refine sum_congr rfl fun a _ => ?_
      dsimp only [x, D, K]
      ring

end
end ThresholdHC.Universal.Renewal.Law
