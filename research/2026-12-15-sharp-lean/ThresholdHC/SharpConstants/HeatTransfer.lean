import ThresholdHC.SharpConstants.HeatUpper

/-!
# Transporting the completed heat average through the joint one-call law

The cost and score are mapped together on each coordinate of the infinite
product. The random number of completed calls, the average, and clipping
are then measurable functions of this product.
-/

noncomputable section
namespace ThresholdHC.SharpConstants
open MeasureTheory Finset

theorem measurable_completed_loss {A : Type*} [MeasurableSpace A] {C Z : A → ℝ}
    (hc : Measurable C) (hz : Measurable Z) (hl : ∀ a, 1 ≤ C a) (b : ℕ) (θ : ℝ) :
    let K := completedCount C b
    let avg := fun ω => (∑ j ∈ range (K ω), Z (ω j)) / (K ω : ℝ)
    Measurable (fun ω => (max 0 (min 1 (avg ω + 1/2)) - θ)^2) := by
  intro K avg
  have hk : Measurable K :=
    measurable_to_countable' (fun k => completedCount_cell_measurable hl hc b k)
  have hg : Measurable (fun p : (ℕ → A) × ℕ =>
      (∑ j ∈ range p.2, Z (p.1 j)) / (p.2 : ℝ)) := by
    refine measurable_from_prod_countable_left fun k => ?_
    dsimp only
    apply Measurable.div_const
    refine Finset.measurable_fun_sum (range k) (fun j _ => ?_)
    exact hz.comp (measurable_pi_apply j)
  have ha : Measurable avg := hg.comp (measurable_id.prodMk hk)
  fun_prop

theorem heat_completed_risk_map {A : Type*} [MeasurableSpace A] {ν : Measure A}
    [IsProbabilityMeasure ν] {P : Measure (ℝ × ℝ)} {N : ℕ} {C : A → ℕ} {Z : A → ℝ}
    (hc : Measurable C) (hz : Measurable Z) (hl : ∀ a, 1 ≤ C a) (hu : ∀ a, C a ≤ N)
    (he : ν.map (fun x => ((C x:ℝ), Z x)) = P) (b : ℕ) (θ : ℝ) :
    (let K := completedCount (fun x => (C x:ℝ)) b
     let avg := fun ω => (∑ j ∈ range (K ω), Z (ω j)) / (K ω : ℝ)
     ∫ ω, (max 0 (min 1 (avg ω + 1/2)) - θ)^2 ∂Measure.infinitePi (fun _ : ℕ => ν)) =
    (let K := completedCount (heatCallCost N) b
     let avg := fun ω => (∑ j ∈ range (K ω), heatCallScore (ω j)) / (K ω : ℝ)
     ∫ ω, (max 0 (min 1 (avg ω + 1/2)) - θ)^2 ∂Measure.infinitePi (fun _ : ℕ => P)) := by
  let f := fun x => ((C x:ℝ), Z x)
  have hf : Measurable f := ((measurable_from_nat (f := fun n => (n:ℝ))).comp hc).prodMk hz
  have hm : Measurable (fun (ω : ℕ → A) i => f (ω i)) :=
    Measurable.of_eval (fun i => hf.comp (measurable_pi_apply i))
  have heq : (Measure.infinitePi (fun _ : ℕ => ν)).map (fun ω i => f (ω i)) =
      Measure.infinitePi (fun _ : ℕ => P) := by
    rw [← he]
    exact Measure.infinitePi_map_pi _ (f := fun _ => f) (fun _ => hf)
  have h₁ (x : A) : heatCallCost N (f x) = C x := by
    unfold heatCallCost f
    dsimp only
    rw [min_eq_right (by exact_mod_cast hu x), max_eq_right (by exact_mod_cast hl x)]
  have h₂ (x : ℝ × ℝ) : 1 ≤ heatCallCost N x := le_max_left _ _
  have hK (ω : ℕ → A) : completedCount (heatCallCost N) b (fun i => f (ω i)) =
      completedCount (fun x => (C x:ℝ)) b ω := by
    apply (completedCount_eq_iff h₂ b _ _).mpr
    simp only [h₁]
    exact (completedCount_eq_iff (C := fun x => (C x:ℝ))
      (fun x => by exact_mod_cast hl x) b _ ω).mp rfl
  have hL := measurable_completed_loss (measurable_heatCallCost N)
    measurable_heatCallScore h₂ b θ
  dsimp only at hL ⊢
  rw [← heq, integral_map hm.aemeasurable hL.aestronglyMeasurable]
  simp only [hK]
  rfl

end ThresholdHC.SharpConstants
end
