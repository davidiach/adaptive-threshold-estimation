import Mathlib.MeasureTheory.Integral.Pi
import ThresholdHC.SharpConstants.BudgetTrees
import ThresholdHC.SharpConstants.Experiments
import ThresholdHC.SharpConstants.Inspection
import ThresholdHC.SharpConstants.InspectionBound

/-!
# The one-flip inspection policy with a deterministic cap

Take each accepted coin once. Clipping the final average never increases
squared loss. The target uses the original law, while the flips use
the reciprocal reweighting obtained by free inspection.
-/
noncomputable section
namespace ThresholdHC.SharpConstants
open Real MeasureTheory Filter Finset
open scoped ENNReal Topology
open ThresholdHC.Tier6 (Gap signMean)

variable (μ : Measure Gap) [IsProbabilityMeasure μ]

theorem inspect_upper (hI : Integrable (fun d : Gap => (d:ℝ)⁻¹) μ) (b : ℕ) (hb : 0 < b) :
    ∃ (m : ℕ) (N K : Fin m → Fin b → ℕ) (X : Fin m → ℝ),
      SamplingTree 1 N K (fun _ => b) 1 0 0 univ ∧
      (∀ w, (∑ i, (N w i:ℝ)) = b) ∧ (∀ w, X w ∈ Set.Icc (0:ℝ) 1) ∧
      ∀ f : Gap → ℝ, Measurable f → (∀ d, f d ∈ Set.Icc (0:ℝ) 1) →
      (∑ w, ((1 : Fin m → ℝ) w * ∏ j, wordLaw (inspectGapLaw μ) f (N w j) (K w j)) *
        (X w - signMean μ f)^2) ≤ (inspectMoment μ^2/16) / b := by
  let C := fun _ : (ℕ → Bool) => (1:ℕ)
  let Z := inspectScore μ
  have hp : ∀ x y, (∀ j < C x, x j = y j) → C y = C x ∧ Z y = Z x := by
    intro x y he
    exact ⟨rfl,by simp [Z,inspectScore,he 0 (by decide : 0 < 1)]⟩
  obtain ⟨m,N,K,X,t,hn,ht⟩ := completed_sampling_tree C Z (fun _ => le_rfl) hp b
  refine ⟨m,N,K,fun w => max 0 (min 1 (1/2+X w)),t,
    fun w => by rw [← Nat.cast_sum,hn],fun w => ⟨le_max_left _ _,
      max_le zero_le_one (min_le_left _ _)⟩,?_⟩
  intro f hm hf
  let _ := inspectGapLaw_probability μ hI
  let _ := binaryTapeLaw_probability (inspectGapLaw μ) hm
  let θ := signMean μ f
  have he (ω : ℕ → (ℕ → Bool)) : completedCount (fun x => (C x:ℝ)) b ω = b :=
    le_antisymm (completedCount_le _ _ _) (le_completedCount (by simp [C]) (by simp [C]))
  have hi := ht _ _ (binaryTapeLaw_word (inspectGapLaw μ) hm hf)
    (fun z => (1/2+z-θ)^2)
  simp_rw [he] at hi
  change (∫ ω, (inspectEstimate μ b ω - θ)^2
    ∂Measure.infinitePi (fun _ : ℕ => binaryTapeLaw (inspectGapLaw μ) f)) = _ at hi
  rw [(inspect_replication μ hI hm hf b hb).2.2] at hi
  refine le_trans ?_ (hi.ge.trans (div_le_div_of_nonneg_right
    (sub_le_self _ (sq_nonneg _)) (Nat.cast_nonneg _)))
  refine sum_le_sum fun w _ => ?_
  simp only [Pi.one_apply,one_mul]
  have hw := (wordLaw_valid (inspectGapLaw μ) hm hf).2.1
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun j _ => hw _ _)
  have hy : 0 ≤ θ ∧ θ ≤ 1 := signMean_mem μ hm hf
  change (max 0 (min 1 (1/2+X w))-θ)^2 ≤ (1/2+X w-θ)^2
  rw [sq_le_sq,abs_le]
  constructor
  · have := neg_le_abs (1/2+X w-θ)
    rcases le_total (1/2+X w) 1 with h|h
    · rw [min_eq_right h]; linarith [le_max_right (0:ℝ) (1/2+X w)]
    · rw [min_eq_left h,max_eq_right zero_le_one]; linarith [abs_nonneg (1/2+X w-θ)]
  · rw [sub_le_iff_le_add]
    exact max_le (by linarith [abs_nonneg (1/2+X w-θ)])
      ((min_le_right _ _).trans (sub_le_iff_le_add.mp (le_abs_self _)))

end ThresholdHC.SharpConstants
end

/-!
# Mixing independent gap assignments in the revealed experiment

Draw one gap per label before running a finite tree. Integrating out the
assignment replaces each ordered-word probability at its assigned gap by
the mixture law. The target continues to use the original population.
-/

noncomputable section
namespace ThresholdHC.SharpConstants
open MeasureTheory Set Finset
open ThresholdHC.Tier6 (Gap signMean)

private theorem inspect_word_bounds (ν : Measure Gap) [IsProbabilityMeasure ν]
    {f : Gap → ℝ} (hf : Measurable f) (hv : ∀ d, f d ∈ Icc (0:ℝ) 1) (n k : ℕ) :
    Integrable (fun d : Gap => wordLaw (Measure.dirac d) f n k) ν ∧
    (∫ d : Gap, wordLaw (Measure.dirac d) f n k ∂ν) = wordLaw ν f n k := by
  constructor
  · refine Integrable.of_mem_Icc 0 1 (Measurable.aemeasurable ?_) (ae_of_all _ fun d => ?_)
    · simp only [wordLaw, integral_dirac]
      fun_prop
    refine ⟨(wordLaw_valid (Measure.dirac d) hf hv).2.1 n k, ?_⟩
    have hp : (1/2:ℝ) + d.val ∈ Icc (0:ℝ) 1 := by
      constructor <;> linarith [d.property.1,d.property.2]
    have hq : (1/2:ℝ) - d.val ∈ Icc (0:ℝ) 1 := by
      constructor <;> linarith [d.property.1,d.property.2]
    have h₁ {p q : ℝ} (h : p ∈ Icc (0:ℝ) 1) (h' : q ∈ Icc (0:ℝ) 1) :
        p^k*q^(n-k) ≤ 1 :=
      (mul_le_of_le_one_left (pow_nonneg h'.1 _) (pow_le_one₀ h.1 h.2)).trans (pow_le_one₀ h'.1 h'.2)
    simp only [wordLaw,integral_dirac]
    exact (add_le_add (mul_le_of_le_one_right (hv d).1 (h₁ hp hq))
      (mul_le_of_le_one_right (sub_nonneg.mpr (hv d).2) (h₁ hq hp))).trans_eq (by ring)
  · simp only [wordLaw,integral_dirac]

private theorem inspect_average (ν : Measure Gap) [IsProbabilityMeasure ν]
    {b m : ℕ} (q : Fin m → ℝ) (N K : Fin m → Fin b → ℕ)
    {f : Gap → ℝ} (hf : Measurable f) (hv : ∀ d, f d ∈ Icc (0:ℝ) 1) (g : Fin m → ℝ) :
    let P := Measure.pi (fun _ : Fin b => ν)
    let w := fun (D : Fin b → Gap) i =>
      q i * ∏ j, wordLaw (Measure.dirac (D j)) f (N i j) (K i j)
    Integrable (fun D => ∑ i, w D i * g i) P ∧
    (∫ D, ∑ i, w D i * g i ∂P) =
      ∑ i, (q i * ∏ j, wordLaw ν f (N i j) (K i j)) * g i := by
  intro P w
  let W := fun (i : Fin m) (j : Fin b) (d : Gap) => wordLaw (Measure.dirac d) f (N i j) (K i j)
  have hi (i : Fin m) : Integrable (fun D => w D i * g i) P := by
    have h := Integrable.fintype_prod (f := W i) (μ := fun _ => ν)
      (fun j => (inspect_word_bounds ν hf hv (N i j) (K i j)).1)
    exact (h.const_mul (q i)).mul_const (g i)
  refine ⟨integrable_finsetSum _ (fun i _ => hi i),?_⟩
  rw [integral_finsetSum _ (fun i _ => hi i)]
  refine sum_congr rfl fun i _ => ?_
  unfold w P
  rw [integral_mul_const, integral_const_mul,
    integral_fintype_prod_eq_prod (E := fun _ : Fin b => Gap) (W i)]
  simp only [W,(inspect_word_bounds ν hf hv _ _).2]

theorem inspectRevealed (μ ν : Measure Gap) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {b m : ℕ} {q X : Fin m → ℝ} {N K : Fin m → Fin b → ℕ} {a : Fin b → ℕ} {R : ℝ}
    (tree : SamplingTree q N K a 1 0 0 univ)
    (hN : ∀ w, (∑ i, (N w i:ℝ)) = b)
    (hX : ∀ w, X w ∈ Icc (0:ℝ) 1)
    (hR : ∀ f : Gap → ℝ, Measurable f → (∀ d, f d ∈ Icc (0:ℝ) 1) →
      (∑ w, (q w * ∏ j, wordLaw ν f (N w j) (K w j)) * (X w - signMean μ f)^2) ≤ R) :
    RevealedRisk μ b R := by
  intro ε hε
  let P := Measure.pi (fun _ : Fin b => ν)
  let T := fun D : Fin b → Gap => (⟨m,b,D,q,X,N,K,a,tree,hX,fun w => (hN w).le⟩ : RevealedTree b)
  refine ⟨Fin b → Gap,inferInstance,P,inferInstance,b,T,?_,?_⟩
  · intro g hg t y
    let U := fun w j (D : Fin b → Gap) => wordLaw (Measure.dirac (D j))
      (fun d => (1+t*g d)/2) (N w j) (K w j)
    let V := fun w j (D : Fin b → Gap) => wordPosterior (Measure.dirac (D j)) g (N w j) (K w j)
    have hu (w j) : Measurable (U w j) := by
      simp only [U,wordLaw,integral_dirac]
      fun_prop
    have hv (w j) : Measurable (V w j) := by
      simp only [V,wordPosterior,wordProb,integral_dirac,wordMass,wordSigned]
      fun_prop
    have hh (w : Fin m) : Measurable (fun D => (T D).mass (fun d => (1+t*g d)/2) w *
        (∑ j, V w j D / (1+t*V w j D)) * (X w-y)) := by
      have ha := Finset.measurable_fun_prod (f := U w) univ (fun j _ => hu w j)
      have hd := Finset.measurable_fun_sum
        (f := fun j D => V w j D / (1+t*V w j D)) univ
        (fun j _ => (hv w j).div (measurable_const.add (measurable_const.mul (hv w j))))
      exact ((measurable_const.mul ha).mul hd).mul measurable_const
    exact (Finset.measurable_fun_sum univ (fun w _ => hh w)).aestronglyMeasurable
  · intro f hf hv θ
    have h₁ := inspect_average ν q N K hf hv (fun w => X w - θ)
    have h₂ := inspect_average ν q N K hf hv (fun w => (X w - θ)^2)
    have h₃ := inspect_average ν q N K hf hv (fun w => ∑ j, (N w j:ℝ))
    refine ⟨h₁.1,h₂.1,h₃.1,h₂.2.trans_le ((hR f hf hv).trans (le_add_of_nonneg_right hε.le)),
      h₃.2.trans_le ?_⟩
    obtain ⟨hr,_,hc⟩ := wordLaw_valid ν hf hv
    simp only [hN,← Finset.sum_mul,tree.normalized _ hr hc,one_mul,le_refl]

end ThresholdHC.SharpConstants
end

/-!
# Exact minimax coefficient with free inspection

The lower bound admits an arbitrary exogenous assignment of gaps. Even
this extra freedom gives the same first-order coefficient as independently
selecting a gap per label and making exactly one charged flip on it.
-/
noncomputable section
namespace ThresholdHC.SharpConstants
open Real MeasureTheory Filter
open scoped ENNReal Topology
open ThresholdHC.Tier6 (Gap)

def revealedMinimax (μ : Measure Gap) (B : ℝ) :=
  √(sInf {R : ℝ | 0 ≤ R ∧ RevealedRisk μ B R})

variable (μ : Measure Gap) [IsProbabilityMeasure μ]

theorem inspect_feasible (hI : Integrable (fun d : Gap => (d:ℝ)⁻¹) μ)
    (B : ℝ) (hB : 1 ≤ B) :
    RevealedRisk μ B ((inspectMoment μ^2/16) / ⌊B⌋₊) := by
  obtain ⟨m,N,K,X,t,hn,hx,h⟩ :=
    inspect_upper μ hI ⌊B⌋₊ (Nat.le_floor (by simpa using hB))
  let _ := inspectGapLaw_probability μ hI
  intro ε he
  obtain ⟨Ω,ms,P,hp,b,T,hm,hf⟩ := inspectRevealed μ (inspectGapLaw μ) t hn hx h ε he
  refine ⟨Ω,ms,P,hp,b,T,hm,?_⟩
  intro f hmf hv
  obtain ⟨u,v,w,r,s⟩ := hf f hmf hv
  exact ⟨u,v,w,r,s.trans (Nat.floor_le (zero_le_one.trans hB))⟩

theorem revealed_minimax (hI : Integrable (fun d : Gap => (d:ℝ)⁻¹) μ) :
    Tendsto (fun B => B * (revealedMinimax μ B)^2) atTop (𝓝 (inspectMoment μ^2/16)) := by
  let C := inspectMoment μ^2/16
  have hc : 0 < C := by have := inspectMoment_pos μ hI; unfold C; positivity
  have bounds (B : ℝ) (hb : 1 ≤ B) :
      RevealedRisk μ B ((revealedMinimax μ B)^2) ∧ (revealedMinimax μ B)^2 ≤ C / ⌊B⌋₊ := by
    let S := {R : ℝ | 0 ≤ R ∧ RevealedRisk μ B R}
    have hs : C / ⌊B⌋₊ ∈ S := ⟨by positivity,inspect_feasible μ hI B hb⟩
    have hl : 0 ∈ lowerBounds S := fun _ h => h.1
    have hu : S.Nonempty := ⟨_,hs⟩
    rw [show (revealedMinimax μ B)^2 = sInf S from Real.sq_sqrt (le_csInf hu hl)]
    refine ⟨?_,csInf_le ⟨0,hl⟩ hs⟩
    intro ε he
    obtain ⟨r,⟨_,hr⟩,hr'⟩ := exists_lt_of_csInf_lt (s := S) hu (lt_add_of_pos_right _ he)
    have h : 0 < sInf S + ε - r := sub_pos.mpr hr'
    simpa [add_sub_cancel] using hr _ h
  have hlim := inspection_lower μ hI (fun B => (revealedMinimax μ B)^2)
    ((eventually_ge_atTop (1:ℝ)).mono fun B hb => (bounds B hb).1)
  refine tendsto_order.2 ⟨fun x hx => ?_,fun x hx => ?_⟩
  · have hh := lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hc).mpr hx) hlim
    filter_upwards [eventually_lt_of_lt_liminf hh] with B hb
    exact lt_of_not_ge (fun he => (not_le_of_gt hb) (ENNReal.ofReal_le_ofReal he))
  · have ht : Tendsto (fun B : ℝ => C + C/(⌊B⌋₊:ℝ)) atTop (𝓝 C) := by
      simpa using ((tendsto_const_nhds (x := C)).div_atTop
        (tendsto_natCast_atTop_atTop.comp (tendsto_nat_floor_atTop (α := ℝ)))).const_add C
    filter_upwards [ht.eventually (gt_mem_nhds hx),eventually_ge_atTop (1:ℝ)] with B hh hb
    have hp : (0:ℝ) < ⌊B⌋₊ := by exact_mod_cast (show 0 < ⌊B⌋₊ from Nat.le_floor (by simpa using hb))
    calc
      _ ≤ B * (C/⌊B⌋₊) := mul_le_mul_of_nonneg_left (bounds B hb).2 (zero_le_one.trans hb)
      _ ≤ ((⌊B⌋₊:ℝ)+1) * (C/⌊B⌋₊) := mul_le_mul_of_nonneg_right
        (Nat.lt_floor_add_one B).le (div_nonneg hc.le hp.le)
      _ = C + C/(⌊B⌋₊:ℝ) := by rw [add_mul, mul_div_cancel₀ _ hp.ne', one_mul]
      _ < x := hh

end ThresholdHC.SharpConstants
end
