import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import ThresholdHC.SharpConstants.ClippedLower
import ThresholdHC.SharpConstants.NormalConvergence

/-!
# Transferring a weak limit between two statistics

The law of the whole row may change with the index. It suffices to
dominate the exceptional-event indicator by a nonnegative integrable
function of small expectation. The second lemma gives a local comparison
for a clipped estimator at an interior target.
-/

noncomputable section
namespace ThresholdHC.SharpConstants
open MeasureTheory Filter
open scoped Topology

theorem clt_transfer {A : Type*} [MeasurableSpace A] {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {P : ι → Measure A} [∀ i, IsProbabilityMeasure (P i)]
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {X Y : ι → A → ℝ}
    (hx : TendstoInDistribution X l id P ν) (hy : ∀ i, Measurable (Y i))
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∃ E : A → ℝ, Integrable E (P i) ∧
      (∀ ω, 0 ≤ E ω) ∧ (∫ ω, E ω ∂P i) < ε ∧
      ∀ ω, E ω < 1 → |Y i ω - X i ω| < ε) :
    TendstoInDistribution Y l id P ν := by
  refine ⟨fun i => (hy i).aemeasurable, hx.aemeasurable_limit, ?_⟩
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  rintro F ⟨M,hM⟩ ⟨L,hL⟩
  have ht := tendsto_iff_forall_lipschitz_integral_tendsto.mp hx.tendsto F ⟨M,hM⟩ ⟨L,hL⟩
  have hm : 0 ≤ M := (dist_nonneg (x := F 0) (y := F 0)).trans (hM 0 0)
  have hc := hL.continuous.measurable
  have hi {i : ι} {T : A → ℝ} (ht : AEMeasurable T (P i)) :
      Integrable (fun x => F (T x)) (P i) := by
    refine Integrable.of_bound (hc.comp_aemeasurable ht).aestronglyMeasurable
      (M + ‖F 0‖) (ae_of_all _ fun x => ?_)
    rw [← sub_le_iff_le_add]
    exact (norm_sub_norm_le _ _).trans ((dist_eq_norm _ _).symm.le.trans (hM _ _))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let t := ε / (L + M + 1)
  have hp : 0 < t := by unfold t; positivity
  filter_upwards [h t hp, Metric.tendsto_nhds.mp ht t hp] with i he ht'
  obtain ⟨E,hE,hE0,hE',hpath⟩ := he
  refine lt_of_le_of_lt (dist_triangle _ _ _) (add_lt_add_of_le_of_lt (b := L*t + M*t) ?_ ht' |>.trans_le ?_)
  · change dist (∫ x, F x ∂(P i).map (Y i)) (∫ x, F x ∂(P i).map (X i)) ≤
      L*t + M*t
    rw [integral_map (hy i).aemeasurable hc.aestronglyMeasurable,
      integral_map (hx.forall_aemeasurable i) hc.aestronglyMeasurable, dist_eq_norm,
      ← integral_sub (hi (hy i).aemeasurable) (hi (hx.forall_aemeasurable i))]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hbound (ω : A) : ‖F (Y i ω) - F (X i ω)‖ ≤ L*t + M*E ω := by
      rcases lt_or_ge (E ω) 1 with hω | hω
      · exact (hL.norm_sub_le_of_le (by rw [Real.norm_eq_abs]; exact (hpath ω hω).le)).trans
          (le_add_of_nonneg_right (mul_nonneg hm (hE0 _)))
      rw [← dist_eq_norm]
      exact (hM _ _).trans ((le_mul_of_one_le_right hm hω).trans
        (le_add_of_nonneg_left (by positivity)))
    have hh := integral_mono ((hi (hy i).aemeasurable).sub
      (hi (hx.forall_aemeasurable i))).norm
      ((integrable_const (L*t:ℝ)).add (hE.const_mul M)) hbound
    simp only [Pi.add_apply, integral_add (integrable_const _) (hE.const_mul M),
      integral_const,probReal_univ,one_smul,integral_const_mul] at hh
    exact hh.trans (add_le_add_right (mul_le_mul_of_nonneg_left hE'.le hm) _)
  · change L*t + M*t + t ≤ ε
    rw [← add_mul, ← add_one_mul]
    exact (mul_div_cancel₀ _ (show (L:ℝ)+M+1 ≠ 0 by positivity)).le

/-- Uniform local comparison on a bounded range of the deterministic sum.
Here k is the scaled count, w the scaled normalization, z the random sum,
and u the deterministic sum. -/
theorem clt_clip_local {a θ M ε : ℝ} (ha : 0 < a) (hθ : θ ∈ Set.Ioo (0:ℝ) 1)
    (hM : 0 < M) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ k w z u bias t : ℝ,
      |k - 1/a| < δ → |w - 1| < δ → |z-u| < δ → |u| < M →
      |bias| < δ → |t| < δ → t ≠ 0 →
      0 < k ∧ |(max 0 (min 1 (θ + t*(z/(k*w)+bias))) - θ) / t - a*u| < ε := by
  let r := 1/a
  have hr : 0 < r := by unfold r; positivity
  let F (p : ℝ × ℝ) := (p.1*p.2)⁻¹
  have hF : ContinuousAt F (r,1) :=
    (continuousAt_fst.mul continuousAt_snd).inv₀ (by dsimp; positivity)
  have he : F (r,1) = a := by simp [F, r]
  let G (p : ℝ × ℝ) := |F p-a| *M
  have hG : ContinuousAt G (r,1) := (hF.sub continuousAt_const).abs.mul continuousAt_const
  have hlim : G (r,1) < ε/3 := by simp [G, he]; positivity
  obtain ⟨d,hd,hclose⟩ := Metric.mem_nhds_iff.mp
    ((hG.eventually (gt_mem_nhds hlim)).and
      (hF.abs.eventually (gt_mem_nhds (show |F (r,1)| < a+1 by rw [he,abs_of_pos ha];linarith))))
  let B := ε + a*M
  have hB : 0 < B := by unfold B; positivity
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), t < d ∧ t < r ∧
      (a+1)*t + ε/3 + t < ε ∧ t*B < θ ∧ t*B < 1-θ ∧ 0 < t := by
    have hu : Tendsto (fun t : ℝ => (a+1)*t + ε/3 + t) (𝓝[>] (0:ℝ)) (𝓝 (ε/3)) := by
      have ht : Tendsto (fun t : ℝ => t) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
      simpa using (((ht.const_mul (a+1)).add_const (ε/3)).add ht)
    have hb : Tendsto (fun t : ℝ => t*B) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      have ht : Tendsto (fun t : ℝ => t) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
      simpa using ht.mul_const B
    exact (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hd)).and
      ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hr)).and
        ((hu.eventually (gt_mem_nhds (by linarith))).and
          ((hb.eventually (gt_mem_nhds hθ.1)).and
            ((hb.eventually (gt_mem_nhds (sub_pos.mpr hθ.2))).and self_mem_nhdsWithin))))
  obtain ⟨δ,hδ,hrδ,hε',ht₁,ht₂,hp⟩ := hsmall.exists
  refine ⟨δ,hp,?_⟩
  intro k w z u bias t hk hw hz hu hb ht ht0
  have hc : (k,w) ∈ Metric.ball (r,1) d := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    exact ⟨hk.trans hδ, hw.trans hδ⟩
  obtain ⟨hg,hf⟩ := hclose hc
  change |F (k,w)-a| *M < ε/3 at hg
  change |F (k,w)| < a+1 at hf
  let V := z/(k*w)+bias
  have hv : |V-a*u| < ε := by
    rw [show V-a*u = F (k,w)*(z-u) + (F (k,w)-a)*u + bias by
      unfold V F; dsimp; rw [div_eq_mul_inv]; ring]
    refine (abs_add_le _ _).trans_lt ((add_lt_add_of_le_of_lt (b := (a+1)*δ + ε/3)
      ((abs_add_le _ _).trans ?_) hb).trans hε')
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul hf.le hz.le (abs_nonneg _) (by positivity))
      ((mul_le_mul_of_nonneg_left hu.le (abs_nonneg _)).trans hg.le)
  have hv' : |V| ≤ B := by
    have h := (abs_sub_abs_le_abs_sub V (a*u)).trans hv.le
    rw [abs_mul, abs_of_pos ha] at h
    unfold B
    linarith [mul_le_mul_of_nonneg_left hu.le ha.le]
  have htv : |t*V| ≤ δ*B := by rw [abs_mul]; exact mul_le_mul ht.le hv' (abs_nonneg _) hp.le
  have h1 : θ + t*V ≤ 1 := by linarith [(abs_le.mp htv).2]
  have h2 : 0 ≤ θ + t*V := by linarith [(abs_le.mp htv).1]
  refine ⟨by change |k-r| < δ at hk; linarith [(abs_lt.mp hk).1], ?_⟩
  rw [min_eq_right h1,max_eq_right h2, add_sub_cancel_left, mul_div_cancel_left₀ _ ht0]
  exact hv

end ThresholdHC.SharpConstants
end

/-!
# A comparison event for a renewal sum and a fixed sum

A pair of predictable-window estimates controls the discrepancy from
the deterministic index in the middle of the window. The second estimate
is the unit-cost specialization, so no independence between the cost
and score of a single call is needed.
-/

noncomputable section
namespace ThresholdHC.SharpConstants
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology

variable {A : Type*} [MeasurableSpace A] {μ : Measure A} [IsProbabilityMeasure μ]
local notation "𝓟" => Measure.infinitePi (fun _ : ℕ => μ)

private theorem clt_window_finite {C Z : A → ℝ}
    (hC : ∀ x, 1 ≤ C x) (hc : Measurable C) (hz : Measurable Z)
    (hc2 : Integrable (fun x => C x ^ 2) μ) (hz2 : MemLp Z 2 μ)
    (h0 : (∫ x, Z x ∂μ) = 0) {b j k m : ℕ}
    (hj : j * (∫ x, C x ∂μ) < b) (hm : (b:ℝ) < m * (∫ x, C x ∂μ))
    (hjk : j ≤ k) (hkm : k ≤ m) {δ M : ℝ} (hd : 0 < δ) (hM : 0 < M) :
    let K := completedCount C b
    let T := fun (l : ℕ) (ω : ℕ → A) => (∑ i ∈ range l, Z (ω i))/√(b:ℝ)
    let v := variance Z μ
    let c := ∫ x, C x ∂μ
    let W := ∫ x, C x ^ 2 ∂μ
    ∃ E : (ℕ → A) → ℝ, Integrable E 𝓟 ∧ (∀ ω, 0 ≤ E ω) ∧
      (∫ ω, E ω ∂𝓟) ≤ j*W / (b - j*c)^2 + m*W / (m*c-b)^2 +
        16*((m:ℝ)+1-j)*v/b/δ^2 + k*v/b/M^2 ∧
      ∀ ω, E ω < 1 → j ≤ K ω ∧ K ω ≤ m ∧ |T (K ω) ω - T k ω| < δ ∧ |T k ω| < M := by
  intro K T v c W
  let U := fun (l : ℕ) (ω : ℕ → A) => ∑ i ∈ range l, Z (ω i)
  let Bad := {ω | K ω < j ∨ m < K ω}
  let I := Bad.indicator (1 : (ℕ → A) → ℝ)
  have hk : Measurable K :=
    measurable_to_countable' (fun k => completedCount_cell_measurable hC hc b k)
  have hbad : MeasurableSet Bad :=
    (measurableSet_lt hk measurable_const).union (measurableSet_lt measurable_const hk)
  have hi : Integrable I 𝓟 := (integrable_const _).indicator hbad
  have hI : (∫ ω, I ω ∂𝓟) ≤ j*W / (b - j*c)^2 + m*W / (m*c-b)^2 := by
    unfold I
    rw [integral_indicator_one hbad]
    exact budget_bad_count μ C hc hC hc2 j m b hj hm
  obtain ⟨hu,hu',hv⟩ := budget_fixed_sum μ Z hz hz2 k
  rw [h0,mul_zero] at hu'
  rw [variance_eq_sub hu,hu',zero_pow (by decide : 2 ≠ 0),sub_zero] at hv
  change (∫ ω, U k ω ^ 2 ∂𝓟) = k*v at hv
  obtain ⟨E,hE,hE0,hE',he⟩ := budget_window hC hc hz hz2 h0 b j m (hjk.trans hkm)
  obtain ⟨F,hF,hF0,hF',hf⟩ := budget_window (C := fun _ => 1) (fun _ => le_rfl)
    measurable_const hz hz2 h0 k j m (hjk.trans hkm)
  let D := fun ω => 2 * (E ω + F ω)/b/δ^2
  let R := fun ω => U k ω ^ 2/b/M^2
  have hD : Integrable D 𝓟 := (((hE.add hF).const_mul 2).div_const _).div_const _
  have hR : Integrable R 𝓟 := (hu.integrable_sq.div_const _).div_const _
  refine ⟨fun ω => I ω + D ω + R ω, (hi.add hD).add hR, ?_, ?_, ?_⟩
  · intro ω
    have hI0 : 0 ≤ I ω := Set.indicator_nonneg (fun _ _ => zero_le_one) _
    unfold D R
    have := hE0 ω
    have := hF0 ω
    positivity
  · rw [integral_add (show Integrable (fun ω => I ω + D ω) 𝓟 from hi.add hD) hR,integral_add hi hD]
    refine add_le_add (add_le_add hI ?_) ?_
    · unfold D
      rw [integral_div,integral_div,integral_const_mul,integral_add hE hF]
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      unfold v
      linarith
    · unfold R
      rw [integral_div,integral_div,hv]
  · intro ω hω
    have hI0 : 0 ≤ I ω := Set.indicator_nonneg (fun _ _ => zero_le_one) _
    have hd0 : 0 ≤ D ω := div_nonneg
      (div_nonneg (mul_nonneg (by norm_num) (add_nonneg (hE0 _) (hF0 _))) (Nat.cast_nonneg _))
      (sq_nonneg _)
    have hr0 : 0 ≤ R ω := by unfold R; positivity
    have hok : ω ∉ Bad := by
      intro h
      have h1 : I ω = 1 := Set.indicator_of_mem h _
      linarith
    have hj' : j ≤ K ω := le_of_not_gt fun h => hok (Or.inl h)
    have hm' : K ω ≤ m := le_of_not_gt fun h => hok (Or.inr h)
    have hconst : completedCount (fun _ : A => 1) k ω = k :=
      le_antisymm (completedCount_le _ _ _) (le_completedCount (fun _ => le_rfl) (by simp))
    specialize hf ω (hconst.symm ▸ hjk) (hconst.symm ▸ hkm)
    rw [hconst] at hf
    specialize he ω hj' hm'
    change (U k ω - U j ω)^2 ≤ F ω at hf
    change (U (K ω) ω - U j ω)^2 ≤ E ω at he
    have he' : (U (K ω) ω - U k ω)^2 ≤ 2 * (E ω + F ω) := by
      nlinarith only [he,hf,sq_nonneg (U (K ω) ω + U k ω - 2*U j ω)]
    refine ⟨hj',hm',?_,?_⟩
    · have hlt : D ω < 1 := by linarith
      unfold D at hlt
      rw [div_lt_iff₀ (sq_pos_of_pos hd),one_mul] at hlt
      rw [← sq_lt_sq₀ (abs_nonneg _) hd.le,sq_abs]
      change (U (K ω) ω / √(b:ℝ) - U k ω / √(b:ℝ))^2 < _
      rw [← sub_div,div_pow,sq_sqrt (Nat.cast_nonneg _)]
      exact (div_le_div_of_nonneg_right he' (Nat.cast_nonneg _)).trans_lt hlt
    · have hlt : R ω < 1 := by linarith
      unfold R at hlt
      rw [div_lt_iff₀ (sq_pos_of_pos hM),one_mul] at hlt
      rw [← sq_lt_sq₀ (abs_nonneg _) hM.le,sq_abs]
      change (U k ω / √(b:ℝ))^2 < _
      rw [div_pow,sq_sqrt (Nat.cast_nonneg _)]
      exact hlt

private theorem clt_error_normalize {b m j k c v W δ s M : ℝ} (hb : 0 < b)
    (hs : 0 < s) (h_j : j*c < b) (h_m : b < m*c) :
    let x := j*s/b
    let y := m*s/b
    let z := k*s/b
    let D := v/s
    let A := c/s
    let w := W/(b*s)
    j*W / (b - j*c)^2 + m*W / (m*c-b)^2 + 16*(m+1-j)*v/b/δ^2 + k*v/b/M^2 =
      x*w/(1-x*A)^2 + y*w/(y*A-1)^2 + 16*(y+s/b-x)*D/δ^2 + z*D/M^2 := by
  intro x y z D A w
  have he₁ : 1-x*A = (b-j*c)/b := by unfold x A; field_simp
  have he₂ : y*A-1 = (m*c-b)/b := by unfold y A; field_simp
  rw [he₁,he₂]
  unfold x y z D w
  have hu := sub_pos.mpr h_j
  have hv := sub_pos.mpr h_m
  congr 2
  · congr 1 <;> field_simp
  · congr 1; field_simp
  · field_simp

theorem clt_window {ι : Type*} {l : Filter ι}
    (P : ι → Measure A) [∀ i, IsProbabilityMeasure (P i)]
    (b : ι → ℕ) (s : ι → ℝ) (C Z : ι → A → ℝ)
    (hC : ∀ i x, 1 ≤ C i x) (hmC : ∀ i, Measurable (C i)) (hmZ : ∀ i, Measurable (Z i))
    (hgood : ∀ᶠ i in l, 0 < b i ∧ 0 < s i ∧ Integrable (fun x => C i x ^ 2) (P i) ∧
      MemLp (Z i) 2 (P i) ∧ (∫ x, Z i x ∂P i) = 0)
    {a d : ℝ} (ha : 0 < a)
    (hc : Tendsto (fun i => (∫ x, C i x ∂P i) / s i) l (𝓝 a))
    (hv : Tendsto (fun i => variance (Z i) (P i) / s i) l (𝓝 d))
    (hC2 : Tendsto (fun i => (∫ x, C i x ^ 2 ∂P i) / (b i * s i)) l (𝓝 0))
    (hs : Tendsto (fun i => s i ^ 2 / b i) l (𝓝 0))
    {δ M ε : ℝ} (hd : 0 < δ) (hM : 0 < M) (hε : (1/a)*d/M^2 < ε) :
    ∀ᶠ i in l,
      let K := completedCount (C i) (b i)
      let T := fun (n : ℕ) (ω : ℕ → A) => (∑ j ∈ range n, Z i (ω j))/√(b i:ℝ)
      let k := ⌊(1/a)*b i/s i⌋₊
      ∃ E : (ℕ → A) → ℝ, Integrable E (Measure.infinitePi (fun _ : ℕ => P i)) ∧
        (∀ ω, 0 ≤ E ω) ∧ (∫ ω, E ω ∂Measure.infinitePi (fun _ : ℕ => P i)) < ε ∧
        ∀ ω, E ω < 1 → |(K ω:ℝ)*s i/b i-1/a| < δ ∧
          |T (K ω) ω - T k ω| < δ ∧ |T k ω| < M := by
  let r := 1/a
  have hr : 0 < r := by unfold r; positivity
  have hra : r*a = 1 := one_div_mul_cancel ha.ne'
  let F (t : ℝ) := 16*((r+t)-(r-t))*d/δ^2 + r*d/M^2
  have hf : ContinuousAt F 0 := by unfold F; fun_prop
  have hf' : F 0 < ε := by simpa [F,r] using hε
  have hsml : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), F t < ε ∧ t < δ ∧ t < r ∧ 0 < t :=
    (hf.continuousWithinAt.eventually (gt_mem_nhds hf')).and
      ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hd)).and
        ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hr)).and self_mem_nhdsWithin))
  obtain ⟨t,hmain,htδ,htr,ht0⟩ := hsml.exists
  let x := r-t
  let y := r+t
  have hx : 0 < x := sub_pos.mpr htr
  have hy : 0 < y := by unfold y; positivity
  have hx' : x*a < 1 := by unfold x; nlinarith
  have hy' : 1 < y*a := by unfold y; nlinarith
  let j (i : ι) := ⌊x*b i/s i⌋₊
  let m (i : ι) := ⌊y*b i/s i⌋₊
  let k (i : ι) := ⌊r*b i/s i⌋₊
  have hg : ∀ᶠ i in l, 0 < b i ∧ 0 < s i := hgood.mono (fun _ h => ⟨h.1,h.2.1⟩)
  have ht := window_scale b s hg hs
  have hX : Tendsto (fun i => (j i:ℝ)*s i/b i) l (𝓝 x) := window_floor b s hg ht hx
  have hY : Tendsto (fun i => (m i:ℝ)*s i/b i) l (𝓝 y) := window_floor b s hg ht hy
  have hK : Tendsto (fun i => (k i:ℝ)*s i/b i) l (𝓝 r) := window_floor b s hg ht hr
  have hJ := hX.mul hc
  have hL := hY.mul hc
  have hb₁ := (hX.mul hC2).div (((hJ.const_sub 1).pow 2)) (pow_ne_zero _ (sub_pos.mpr hx').ne')
  have hb₂ := (hY.mul hC2).div (((hL.sub_const 1).pow 2)) (pow_ne_zero _ (sub_pos.mpr hy').ne')
  have h₁ := ((((hY.add ht).sub hX).const_mul 16).mul hv).div_const (δ^2)
  have h₂ := (hK.mul hv).div_const (M^2)
  have hlim := (((hb₁.add hb₂).add h₁).add h₂)
  simp only [mul_zero,add_zero,zero_add,zero_div] at hlim
  filter_upwards [hgood,hJ.eventually (gt_mem_nhds hx'),hL.eventually (lt_mem_nhds hy'),
    hX.eventually (lt_mem_nhds (show r-δ < x by unfold x;linarith)),
    hY.eventually (gt_mem_nhds (show y < r+δ by unfold y;linarith)),
    hlim.eventually (gt_mem_nhds hmain)] with i hi hj hm hlow hupp hlim'
  obtain ⟨hb,hs',hc₂,hz₂,hzero⟩ := hi
  have hb' : (0:ℝ) < b i := by exact_mod_cast hb
  have he (k : ℕ) (c : ℝ) : (k:ℝ)*s i/b i*(c/s i) = k*c/b i := by field_simp
  rw [he,div_lt_iff₀ hb',one_mul] at hj
  rw [he,lt_div_iff₀ hb',one_mul] at hm
  have hjk : j i ≤ k i := by
    have hxr : x ≤ r := sub_le_self _ ht0.le
    apply Nat.floor_mono
    gcongr
  have hkm : k i ≤ m i := by
    have hry : r ≤ y := le_add_of_nonneg_right ht0.le
    apply Nat.floor_mono
    gcongr
  obtain ⟨E,hE,hE0,hE',hpath⟩ := clt_window_finite (hC i) (hmC i) (hmZ i)
    hc₂ hz₂ hzero hj hm hjk hkm hd hM
  rw [clt_error_normalize hb' hs' hj hm] at hE'
  refine ⟨E,hE,hE0,hE'.trans_lt hlim',?_⟩
  intro ω hω
  obtain ⟨hl,hu,hpath'⟩ := hpath ω hω
  refine ⟨abs_lt.mpr ⟨?_,?_⟩,hpath'⟩
  · have hh : (j i:ℝ)*s i/b i ≤ (completedCount (C i) (b i) ω:ℝ)*s i/b i := by gcongr
    change r-δ < _ at hlow
    unfold r at hlow
    linarith
  · have hh : (completedCount (C i) (b i) ω:ℝ)*s i/b i ≤ (m i:ℝ)*s i/b i := by gcongr
    change _ < r+δ at hupp
    unfold r at hupp
    linarith

end ThresholdHC.SharpConstants
end

/-!
# Central limit theorem at a random number of completions

The argument applies row by row to a joint cost and score distribution.
Costs and scores may be dependent. The estimator includes clipping and
is centered at the fixed interior target, allowing a vanishing scaled bias.
-/

noncomputable section
namespace ThresholdHC.SharpConstants
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology

private theorem clt_normalization {b s k w : ℝ} (hb : 0 < b) (hs : 0 < s) (hw : w ≠ 0)
    (hk : 0 < k*s/b) (m u θ : ℝ) :
    u/k + 1/2 = θ + w*(((u-k*m)/√b)/((k*s/b)*(√b*w/s)) + (m+1/2-θ)/w) := by
  have hk' : k ≠ 0 := by intro h; simp [h] at hk
  have he : ((u-k*m)/√b)/((k*s/b)*(√b*w/s)) = (u-k*m)/(k*w) := by
    rw [div_div, show √b * (k*s/b*(√b*w/s)) = k*w by
      calc
        _ = (√b)^2*(k*w)/b := by field_simp
        _ = k*w := by rw [Real.sq_sqrt hb.le]; field_simp]
  rw [he]
  field_simp
  ring

/-- A Lyapunov limit for the clipped estimate on completed calls. The
normalizer may vary with the index and is asymptotic to s / √b. -/
theorem budget_triangular_clt {A : Type*} [MeasurableSpace A] {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] (P : ι → Measure A) [∀ i, IsProbabilityMeasure (P i)]
    (b : ι → ℕ) (s : ι → ℝ) (C Z : ι → A → ℝ)
    (hC : ∀ i x, 1 ≤ C i x) (hmC : ∀ i, Measurable (C i)) (hmZ : ∀ i, Measurable (Z i))
    (hgood : ∀ᶠ i in l, 0 < b i ∧ 0 < s i ∧ Integrable (fun x => C i x ^ 2) (P i) ∧
      MemLp (Z i) 2 (P i) ∧ Integrable (fun x => Z i x ^ 4) (P i))
    {a d : ℝ} (ha : 0 < a) (hd : 0 ≤ d)
    (hc : Tendsto (fun i => (∫ x, C i x ∂P i) / s i) l (𝓝 a))
    (hv : Tendsto (fun i => variance (Z i) (P i) / s i) l (𝓝 d))
    (hC2 : Tendsto (fun i => (∫ x, C i x ^ 2 ∂P i) / (b i * s i)) l (𝓝 0))
    (hZ4 : Tendsto (fun i => (∫ x, Z i x ^ 4 ∂P i) / (b i * s i)) l (𝓝 0))
    (hs : Tendsto (fun i => s i ^ 2 / b i) l (𝓝 0))
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0:ℝ) 1) (w : ι → ℝ)
    (hw : Tendsto (fun i => √(b i:ℝ) * w i / s i) l (𝓝 1))
    (hbias : Tendsto (fun i => ((∫ x, Z i x ∂P i) + 1/2 - θ) / w i) l (𝓝 0)) :
    let K := fun i => completedCount (C i) (b i)
    let avg := fun i ω => (∑ j ∈ range (K i ω), Z i (ω j)) / (K i ω : ℝ)
    TendstoInDistribution (fun i ω => (max 0 (min 1 (avg i ω + 1/2)) - θ) / w i)
      l id (fun i => Measure.infinitePi (fun _ : ℕ => P i)) (gaussianReal 0 (d*a).toNNReal) := by
  intro K avg
  let m := fun i => ∫ x, Z i x ∂P i
  let D := fun i x => Z i x - m i
  have hh := budget_centered_clt P b s Z hmZ
    (hgood.mono (fun _ h => ⟨h.1,h.2.1,h.2.2.2⟩)) ha hd hv hZ4 hs
  have hy : ∀ i, Measurable (avg i) := by
    intro i
    have hk : Measurable (K i) :=
      measurable_to_countable' (fun k => completedCount_cell_measurable (hC i) (hmC i) (b i) k)
    have hg : Measurable (fun p : (ℕ → A) × ℕ =>
        (∑ j ∈ range p.2, Z i (p.1 j)) / (p.2 : ℝ)) := by
      refine measurable_from_prod_countable_left fun k => ?_
      dsimp only
      exact (Finset.measurable_fun_sum (range k)
        (fun j _ => (hmZ i).comp (measurable_pi_apply j))).div_const _
    exact hg.comp (measurable_id.prodMk hk)
  refine clt_transfer hh (fun i => by fun_prop) ?_
  have hD : ∀ᶠ i in l, 0 < b i ∧ 0 < s i ∧ Integrable (fun x => C i x ^ 2) (P i) ∧
      MemLp (D i) 2 (P i) ∧ (∫ x, D i x ∂P i) = 0 := by
    filter_upwards [hgood] with i hi
    obtain ⟨hb,hs',hc₂,hz₂,_⟩ := hi
    refine ⟨hb,hs',hc₂,hz₂.sub (memLp_const _),?_⟩
    unfold D
    rw [integral_sub (hz₂.integrable (by norm_num)) (integrable_const _),
      integral_const,probReal_univ,one_smul]
    exact sub_self _
  have hvD : Tendsto (fun i => variance (D i) (P i) / s i) l (𝓝 d) := by
    refine hv.congr' ?_
    filter_upwards [hgood] with i hi
    unfold D
    rw [variance_sub_const hi.2.2.2.1.aestronglyMeasurable]
  have hw0 : Tendsto w l (𝓝 0) := by
    have hh' := hs.sqrt.mul hw
    rw [Real.sqrt_zero,zero_mul] at hh'
    refine hh'.congr' ?_
    filter_upwards [hgood] with i hi
    have hb : (0:ℝ) < b i := by exact_mod_cast hi.1
    have hs' := hi.2.1
    rw [Real.sqrt_div (sq_nonneg _),Real.sqrt_sq hs'.le]
    field_simp
  intro ε hε
  let M := √((1/a)*d/ε+1)
  have hM : 0 < M := by unfold M; positivity
  have hε' : (1/a)*d/M^2 < ε := by
    rw [div_lt_iff₀ (sq_pos_of_pos hM)]
    unfold M
    rw [Real.sq_sqrt (by positivity),mul_add,mul_div_cancel₀ _ hε.ne',mul_one]
    linarith
  obtain ⟨δ,hδ,hclip⟩ := clt_clip_local ha hθ hM hε
  have hwin := clt_window P b s C D hC hmC (fun i => (hmZ i).sub measurable_const)
    hD ha hc hvD hC2 hs hδ hM hε'
  filter_upwards [hwin,hgood,Metric.tendsto_nhds.mp hw δ hδ,
    Metric.tendsto_nhds.mp hbias δ hδ,Metric.tendsto_nhds.mp hw0 δ hδ,
    hw.eventually (lt_mem_nhds zero_lt_one)] with i hi hgood' hw' hbias' hw0' hpos
  obtain ⟨E,hE,hE0,hE',hpath⟩ := hi
  refine ⟨E,hE,hE0,hE',?_⟩
  have hb : (0:ℝ) < b i := by exact_mod_cast hgood'.1
  have hs' := hgood'.2.1
  have hwne : w i ≠ 0 := by intro h; simp [h] at hpos
  rw [Real.dist_eq] at hw'
  rw [Real.dist_eq,sub_zero] at hbias' hw0'
  intro ω hω
  obtain ⟨hk,hz,hu⟩ := hpath ω hω
  obtain ⟨hk',hfinal⟩ := hclip _ _ _ _ _ _ hk hw' hz hu hbias' hw0' hwne
  have he := clt_normalization hb hs' hwne hk' (m i) (∑ j ∈ range (K i ω), Z i (ω j)) θ
  change |(max 0 (min 1 ((∑ j ∈ range (K i ω), Z i (ω j)) / (K i ω : ℝ) + 1/2)) - θ)
    / w i - _| < ε
  rw [he]
  simpa only [D,m,K, Finset.sum_sub_distrib, Finset.sum_const, card_range, nsmul_eq_mul] using hfinal

end ThresholdHC.SharpConstants
end
