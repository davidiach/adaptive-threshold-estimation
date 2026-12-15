import ThresholdHC.Universal.Reduction

/-!
# A common rule before the balance-walk regime

For fewer than four flips output 1/2. For four through fifty flips take
one flip from each fresh coin and use the clipped linear rule in AGE.md.
Each recursive step integrates both children of the next independent flip.
The moment computation includes the entire sampling tree.
-/

noncomputable section
namespace ThresholdHC.Universal.Reduction
open MeasureTheory

/-- Average a terminal function of the signed sum over n more fresh flips. -/
def fresh (p : ℝ) : ℕ → ℝ → (ℝ → ℝ) → ℝ
  | 0, t, f => f t
  | n+1, t, f => p * fresh p n (t+1) f + (1-p) * fresh p n (t-1) f

theorem fresh_const (p : ℝ) (n : ℕ) (t c : ℝ) : fresh p n t (fun _ => c) = c := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => rw [fresh, ih, ih]; ring

theorem fresh_mono {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (n : ℕ) (t : ℝ)
    {f g : ℝ → ℝ} (h : ∀ u, f u ≤ g u) : fresh p n t f ≤ fresh p n t g := by
  induction n generalizing t with
  | zero => exact h _
  | succ n ih =>
    rw [fresh, fresh]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih _) hp.1)
      (mul_le_mul_of_nonneg_left (ih _) (sub_nonneg.mpr hp.2))

theorem fresh_second (p : ℝ) (n : ℕ) (t u v : ℝ) :
    fresh p n t (fun x => (u + v*x)^2) =
      (u+v*(t+n*(2*p-1)))^2 + n*v^2*(1-(2*p-1)^2) := by
  induction n generalizing t with
  | zero => simp [fresh]
  | succ n ih =>
    rw [fresh, ih, ih]
    push_cast
    ring

/-- The two tests (5) for every size m between 4 and 50 and every gap.
The parameter m can even vary continuously in this range. -/
theorem fresh_tests {m d b s : ℝ} (h₁ : 4 ≤ m) (h₂ : m ≤ 50)
    (hd : d ∈ Set.Icc (0:ℝ) (1/2)) (hs : s ∈ Set.Icc (-1:ℝ) 1)
    (hb : b = 0.074 * Real.sqrt m) :
    let T := (s*(2*b*d-1/2))^2 + 0.074^2
    T ≤ 0.5055^2 ∧ (m+1)*d^2*T ≤ 0.5055^2 := by
  obtain ⟨hl,hu⟩ := hd
  have hm : 0 < m := by linarith
  have hb₀ : 0 < b := by rw [hb]; positivity
  have hb₂ : b^2 = 0.074^2*m := by rw [hb, mul_pow, Real.sq_sqrt hm.le]
  have hb₁ : b ≤ 3/5 := by nlinarith
  have hd₁ : b*d ≤ 3/10 := by
    exact (mul_le_mul hb₁ hu hl (by norm_num)).trans (by norm_num)
  have hd₀ := mul_nonneg hb₀.le hl
  have hs₁ : s^2 ≤ 1 := by nlinarith [hs.1,hs.2]
  have hs₂ : (s*(2*b*d-1/2))^2 ≤ (2*b*d-1/2)^2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) hs₁
  dsimp only
  constructor
  · have hu₁ : (2*b*d-1/2)^2 ≤ (1/2:ℝ)^2 := by
      nlinarith only [mul_nonneg hd₀ (show 0 ≤ 1/2-b*d by linarith)]
    linarith
  have ha : b*d*(2*b*d-1/2) ≤ 1/32 := by
    linarith only [mul_nonneg hd₀ (show 0 ≤ 1/10-(2*b*d-1/2) by linarith), hd₁]
  have ha' : -1/32 ≤ b*d*(2*b*d-1/2) := by
    nlinarith only [sq_nonneg (b*d-1/8)]
  have he : b^2*d^2*(2*b*d-1/2)^2 ≤ 1/1024 := by
    have := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr ha')
    linarith only [this]
  have hd₂ : d^2 ≤ 1/4 := by nlinarith
  have hc : b^2*d^2*((s*(2*b*d-1/2))^2+0.074^2) ≤ 1/1024 + b^2*(1/4)*0.074^2 := by
    rw [mul_add]
    exact add_le_add ((mul_le_mul_of_nonneg_left hs₂ (by positivity)).trans he)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd₂ (sq_nonneg _)) (sq_nonneg _))
  have hh : (m+1)*(1/1024+b^2*(1/4)*0.074^2) ≤ b^2*0.5055^2 := by
    rw [hb₂]
    linarith only [h₁, h₂, mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hb₀)
  linarith only [(mul_le_mul_of_nonneg_left hc (show 0 ≤ m+1 by positivity)).trans hh]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def heads (μ : Measure Ω) (d s : Ω → ℝ) := 1/2 + ∫ a, s a * d a ∂μ

theorem prob_parameters {d s : Ω → ℝ} (hd : Measurable d) (hs : Measurable s)
    (hd' : ∀ a, d a ∈ Set.Ioc (0:ℝ) (1/2)) (hs' : ∀ a, s a ∈ Set.Icc (-1:ℝ) 1) :
    Integrable s μ ∧ Integrable (fun a => s a * d a) μ ∧
    target μ s ∈ Set.Icc (0:ℝ) 1 ∧ heads μ d s ∈ Set.Icc (0:ℝ) 1 := by
  have hs₁ (a : Ω) : |s a| ≤ 1 := abs_le.mpr (hs' a)
  have hd₁ (a : Ω) : |s a * d a| ≤ 1/2 := by
    rw [abs_mul, abs_of_pos (hd' a).1]
    exact (mul_le_of_le_one_left (hd' a).1.le (hs₁ a)).trans (hd' a).2
  have h {f : Ω → ℝ} {a : ℝ} (hm : Measurable f) (ha : ∀ x, |f x| ≤ a) :
      Integrable f μ ∧ |∫ x, f x ∂μ| ≤ a := by
    have hi : Integrable f μ := (integrable_const a).mono' hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact ha x)
    refine ⟨hi, ?_⟩
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hb := integral_mono hi.norm (integrable_const a) (fun x => by
      change ‖f x‖ ≤ a
      rw [Real.norm_eq_abs]
      exact ha x)
    simpa using hb
  obtain ⟨hi,hj⟩ := h hs hs₁
  obtain ⟨hk,hl⟩ := h (f := fun a => s a * d a) (hs.mul hd) hd₁
  refine ⟨hi,hk,?_,?_⟩
  · unfold target
    obtain ⟨hl',hu⟩ := abs_le.mp hj
    constructor <;> linarith
  · unfold heads
    obtain ⟨hl',hu⟩ := abs_le.mp hl
    constructor <;> linarith

theorem fresh_risk {p θ : ℝ} {m : ℕ} (hm : 0 < m)
    (hp : p ∈ Set.Icc (0:ℝ) 1) (hθ : θ ∈ Set.Icc (0:ℝ) 1) (b : ℝ) :
    fresh p m 0 (fun x => (clip (1/2+b/m*x)-θ)^2) ≤
      (1/2+b*(2*p-1)-θ)^2 + b^2/m := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  calc
    _ ≤ fresh p m 0 (fun x => (1/2-θ+b/m*x)^2) := by
      refine fresh_mono hp _ _ fun x => ?_
      rw [show 1/2-θ+b/m*x=1/2+b/m*x-θ by ring]
      exact clip_sq hθ _
    _ ≤ _ := by
      rw [fresh_second, zero_add, ← mul_assoc, div_mul_cancel₀ _ hm'.ne',
        sub_add_eq_add_sub, show m*(b/m)^2=b^2/m by field_simp]
      exact add_le_add le_rfl (mul_le_of_le_one_right (by positivity) (sub_le_self _ (sq_nonneg _)))

def smallPay (m : ℕ) (u : ℝ) : ℝ :=
  if m < 4 then 1/2 else clip (1/2+(0.074*Real.sqrt m)/m*u)

/-- The full fresh-coin guarantee for any real budget with 4 through 50 flips. -/
theorem fresh_bound {m : ℕ} (h₁ : 4 ≤ m) (h₂ : m ≤ 50) {B : ℝ}
    (hb : 0 < B) (hP : B ≤ m+1) {d s : Ω → ℝ} (hd : Measurable d) (hs : Measurable s)
    (hd' : ∀ a, d a ∈ Set.Ioc (0:ℝ) (1/2)) (hs' : ∀ a, s a ∈ Set.Icc (-1:ℝ) 1) :
    fresh (heads μ d s) m 0 (fun u => (smallPay m u - target μ s)^2) ≤
      (0.5055 * modulus μ B d)^2 := by
  let b := 0.074 * Real.sqrt m
  let X := fun a => s a * (2*b*d a-1/2)
  let y := 0.074 * Real.sqrt ((m:ℝ)+1)
  have hm : 0 < m := by omega
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  obtain ⟨hi,hj,hθ,hp⟩ := prob_parameters (μ := μ) hd hs hd' hs'
  have he : b^2/m = 0.074^2 := by
    unfold b
    rw [mul_pow, Real.sq_sqrt hm'.le, mul_div_cancel_right₀ _ hm'.ne']
  have hf : y^2/((m:ℝ)+1) = 0.074^2 := by
    unfold y
    rw [mul_pow, Real.sq_sqrt (by positivity), mul_div_cancel_right₀ _ (by positivity)]
  have heq : X = fun a => (2*b)*(s a*d a) - s a/2 := by
    ext a
    unfold X
    ring
  have hx : Integrable X μ := by
    rw [heq]
    exact (hj.const_mul _).sub (hi.div_const _)
  have hi' : (∫ a, X a ∂μ) = 1/2+b*(2*heads μ d s-1)-target μ s := by
    rw [heq, integral_sub (hj.const_mul _) (hi.div_const _), integral_const_mul, integral_div]
    unfold heads target
    ring
  have hscalar (a : Ω) :
      X a^2+y^2/((m:ℝ)+1) ≤ 0.5055^2 ∧
        ((m:ℝ)+1)*d a^2*(X a^2+y^2/((m:ℝ)+1)) ≤ 0.5055^2 := by
    rw [hf]
    exact fresh_tests (by exact_mod_cast h₁ : (4:ℝ) ≤ m) (by exact_mod_cast h₂)
      ⟨(hd' a).1.le,(hd' a).2⟩ (hs' a) rfl
  have hh := mixed hb hP (by norm_num : (0:ℝ) ≤ 0.5055) hd
    (fun a => (hd' a).1) hx (integrable_const y) hscalar
  simp only [smallPay, ite_eq_right (not_lt.mpr h₁)]
  apply (fresh_risk hm hp hθ b).trans
  rw [hi', integral_const, probReal_univ, one_smul, hf] at hh
  rw [he]
  exact hh

/-- Under four flips the modulus is one and both subtrees may simply
ignore the observed flips. -/
theorem small_budget {B : ℝ} (hb : 1 ≤ B) (hu : B < 51)
    {d s : Ω → ℝ} (hd : Measurable d) (hs : Measurable s)
    (hd' : ∀ a, d a ∈ Set.Ioc (0:ℝ) (1/2)) (hs' : ∀ a, s a ∈ Set.Icc (-1:ℝ) 1) :
    fresh (heads μ d s) ⌊B⌋₊ 0 (fun u => (smallPay ⌊B⌋₊ u - target μ s)^2) ≤
      (0.5055 * modulus μ B d)^2 := by
  have hb₀ : 0 < B := by linarith
  have hp := Nat.lt_floor_add_one B
  by_cases hm : ⌊B⌋₊ < 4
  · have hsqrt : Real.sqrt B ≤ 2 := by
      have hh : (⌊B⌋₊:ℝ) ≤ 3 := by exact_mod_cast (show ⌊B⌋₊ ≤ 3 by omega)
      exact (Real.sqrt_le_iff).mpr ⟨by norm_num, by linarith⟩
    have hw : (fun a => weight B (d a)) = fun _ => 1 := by
      ext a
      unfold weight
      rw [min_eq_left]
      have h := mul_le_mul (hd' a).2 hsqrt (Real.sqrt_nonneg B) (by norm_num)
      exact (one_le_div (mul_pos (hd' a).1 (Real.sqrt_pos.mpr hb₀))).mpr (by linarith)
    have hθ := (prob_parameters (μ := μ) hd hs hd' hs').2.2.1
    simp only [smallPay, ite_eq_left hm, fresh_const, modulus, hw]
    simp
    nlinarith only [hθ.1, hθ.2, mul_nonneg hθ.1 (sub_nonneg.mpr hθ.2)]
  have hm' : ⌊B⌋₊ < 51 := (Nat.floor_lt hb₀.le).mpr (by exact_mod_cast hu)
  exact fresh_bound (by omega) (by omega) hb₀ hp.le hd hs hd' hs'

end ThresholdHC.Universal.Reduction
end
