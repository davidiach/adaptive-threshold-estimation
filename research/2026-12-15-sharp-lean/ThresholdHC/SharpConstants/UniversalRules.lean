import ThresholdHC.SharpConstants.BalanceWalk
import ThresholdHC.SharpConstants.FlowTapes
import ThresholdHC.SharpConstants.HeatRealization
import ThresholdHC.SharpConstants.Information

/-! Independent continuation choices for the balance walk. -/

noncomputable section
namespace ThresholdHC.SharpConstants
open MeasureTheory

def balCont (n k : ℕ) :=
  1 - (2*k-(n+1):ℝ)^2/((n+1:ℝ)^2+(2*k-(n+1):ℝ)^2)

def balChance (i : ℕ × ℕ) := balCont (i.1-1) i.2

theorem balCont_mem (n k : ℕ) : balCont n k ∈ Set.Icc (0:ℝ) 1 := by
  unfold balCont
  exact ⟨sub_nonneg.mpr ((div_le_one (by positivity)).mpr
    (le_add_of_nonneg_left (sq_nonneg _))),sub_le_self _ (by positivity)⟩

theorem balChance_mem (i : ℕ × ℕ) : balChance i ∈ Set.Icc (0:ℝ) 1 :=
  balCont_mem _ _

def balSurvive (x : ℕ → Bool) (n : ℕ) :=
  ∏ j ∈ Finset.range n, balCont j (heatHeads x (j+1))

def balSeedLaw (N : ℕ) : Measure (HeatSeed N) :=
  flowSeedLaw N balChance balChance_mem

theorem balSeedLaw_probability (N : ℕ) : IsProbabilityMeasure (balSeedLaw N) :=
  flowSeedLaw_probability _ _ _

theorem balActive_mass {N n : ℕ} (x : ℕ → Bool) (hn : n ≤ N) :
    (balSeedLaw N).real (heatActive x n) = balSurvive x n :=
  flowActive_mass balChance balChance_mem x hn

end ThresholdHC.SharpConstants
end

/-!
# Balance walk on binary words

Appending an independent flip accounts for the two terms in the incoming
mass. Continuation after this flip depends only on the new head count.
-/

noncomputable section
namespace ThresholdHC.SharpConstants
open Finset

private theorem balPad_snoc {n : ℕ} (w : Fin n → Bool) (a : Bool) :
    let y := heatPad (Fin.snoc w a : Fin (n+1) → Bool)
    balSurvive y n = balSurvive (heatPad w) n ∧
      heatHeads y (n+1) = heatHeads (heatPad w) n + (if a then 1 else 0) := by
  intro y
  have he (j : ℕ) (hj : j < n) : y j = heatPad w j := by
    unfold y heatPad
    rw [dite_eq_left (show j < n+1 by omega), dite_eq_left hj]
    exact Fin.snoc_castSucc (α := fun _ : Fin (n+1) => Bool) a w ⟨j,hj⟩
  have hl : y n = a := by
    unfold y heatPad
    rw [dite_eq_left (Nat.lt_succ_self _)]
    exact Fin.snoc_last (α := fun _ : Fin (n+1) => Bool) a w
  constructor
  · apply Finset.prod_congr rfl
    intro j hj
    have hu := Finset.mem_range.mp hj
    rw [heatHeads_congr (x := y) (y := heatPad w) (n := j+1) (fun i hi => he i (by omega))]
  · rw [heatHeads, Finset.sum_range_succ, hl]
    exact congrArg (· + (if a then 1 else 0)) (heatHeads_congr he)

private theorem bal_sum_arrive (t : ℝ) (n : ℕ) (g : ℕ → ℝ) :
    (∑ w : Fin (n+1) → Bool, let x := heatPad w; let u := heatHeads x (n+1);
      balSurvive x n * (((1+t)/2)^u*((1-t)/2)^(n+1-u)*g u)) =
    ∑ w : Fin n → Bool, let x := heatPad w; let u := heatHeads x n;
      balSurvive x n * (((1+t)/2)^u*((1-t)/2)^(n-u)*
        (((1+t)/2)*g (u+1)+((1-t)/2)*g u)) := by
  rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (n+1) => Bool)), Fintype.sum_prod_type,
    Fintype.sum_bool, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [Fin.snocEquiv_apply, (balPad_snoc w true).1, (balPad_snoc w true).2,
    (balPad_snoc w false).1, (balPad_snoc w false).2, ite_true, Bool.false_eq_true, ite_false,
    Nat.add_zero, Nat.add_sub_add_right]
  have hi := heatHeads_le (heatPad w) n
  rw [show n+1-heatHeads (heatPad w) n = n-heatHeads (heatPad w) n+1 by omega,
    pow_succ, pow_succ]
  ring

private theorem bal_live_cont (t : ℝ) (n k : ℕ) (hk : k ≤ n+1) :
    balLive t (n+1) k = balArrive t n k * balCont n k := by
  rw [← balStop_add_live t n k hk, balStop, balS, balCont, Nat.cast_add, Nat.cast_one]
  have hn : 0 < (n+1:ℝ)^2 + (2*k-(n+1):ℝ)^2 := by positivity
  field_simp
  ring

theorem bal_sum_live (t : ℝ) (n : ℕ) (g : ℕ → ℝ) :
    (∑ w : Fin n → Bool, let x := heatPad w; let u := heatHeads x n;
      balSurvive x n * (((1+t)/2)^u*((1-t)/2)^(n-u)*g u)) =
    ∑ k ∈ range (n+1), balLive t n k * g k := by
  induction n generalizing g with
  | zero => simp [balLive, balSurvive, heatHeads]
  | succ n ih =>
    let G (k : ℕ) := balCont n k * g k
    have h : (∑ k ∈ range (n+2), balLive t (n+1) k * g k) =
        ∑ k ∈ range (n+2), balArrive t n k * G k := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [bal_live_cont t n k (by have := mem_range.mp hk; omega), mul_assoc]
    rw [h, balArrive_sum, ← ih, ← bal_sum_arrive]
    refine Finset.sum_congr rfl fun w _ => ?_
    dsimp only [G, balSurvive]
    rw [Finset.prod_range_succ]
    ring

theorem bal_sum_stop (t : ℝ) (n : ℕ) (g : ℕ → ℝ) :
    (∑ w : Fin (n+1) → Bool, let x := heatPad w; let u := heatHeads x (n+1);
      (balSurvive x n - balSurvive x (n+1)) * (((1+t)/2)^u*((1-t)/2)^(n+1-u)*g u)) =
    ∑ k ∈ range (n+2), balStop t n k * g k := by
  simp only [sub_mul, Finset.sum_sub_distrib]
  rw [bal_sum_arrive, bal_sum_live t (n+1) g,
    bal_sum_live t n (fun u => ((1+t)/2)*g (u+1)+((1-t)/2)*g u),
    ← balArrive_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [← balStop_add_live t n k (by have := mem_range.mp hk; omega), add_mul, add_sub_cancel_right]

end ThresholdHC.SharpConstants
end

/-! # A single heat estimator valid simultaneously for all gap laws -/

noncomputable section
namespace ThresholdHC.SharpConstants
open MeasureTheory Finset
open ThresholdHC.Tier6 (Gap signMean)

/-- For each budget the very same tree works for every gap law and every
measurable sign kernel. Discarding the last unfinished call still counts
all its flips in the tree. -/
theorem heat_sampling_tree (B : ℝ) (hB : 4 ≤ B) :
    let b := ⌊B⌋₊
    ∃ (m : ℕ) (p Y : Fin m → ℝ) (N K : Fin m → Fin b → ℕ),
      SamplingTree p N K (fun _ => b) 1 0 0 univ ∧
      (∀ w, (∑ i, N w i) = b) ∧
      ∀ (μ : Measure Gap) [IsProbabilityMeasure μ] (q : Gap → ℝ), Measurable q →
        (∀ d, q d ∈ Set.Icc (0:ℝ) 1) →
        (∑ w, (p w * ∏ i, wordLaw μ q (N w i) (K w i)) * (Y w-signMean μ q)^2) =
          heatRiskSq μ q B := by
  intro b
  let n := b/4
  have hn : 0 < n := by
    have h₄ : 4 ≤ b := Nat.le_floor (by simpa using hB)
    unfold n
    omega
  let _ := heatSeedLaw_probability n
  obtain ⟨m,p,N,K,X,t,hN,hX⟩ := completed_seed_sampling_tree_all (heatSeedLaw n)
    (heatTapeCost n) (heatTapeScore n) (heatTapeCost_pos hn) heatTape_stopped b
  refine ⟨m,p,fun w => max 0 (min 1 (X w + 1/2)),N,K,t,hN,?_⟩
  intro μ _ q hm hq
  let _ := binaryTapeLaw_probability μ hm
  have he := heat_completed_risk_map (measurable_heatTape n).1 (measurable_heatTape n).2
    (heatTapeCost_pos hn) heatTapeCost_le (heatTape_map μ hm hq n) b (signMean μ q)
  exact (hX μ q hm hq (fun z => (max 0 (min 1 (z + 1/2))-signMean μ q)^2)).symm.trans he

end ThresholdHC.SharpConstants
end

/-!
# Mixture of the balance path probabilities

At each fixed depth the same survival weight applies under either sign.
Consequently every surviving or naturally stopped path contributes its
private seed weight times the ordinary hidden-coin word probability.
-/

noncomputable section
namespace ThresholdHC.SharpConstants
open MeasureTheory Finset
open ThresholdHC.Tier6 (Gap)

private def balWordMix (q : Gap → ℝ) (n k : ℕ) (d : Gap) : ℝ :=
  q d*((1/2+(d:ℝ))^k * (1/2-(d:ℝ))^(n-k)) +
    (1-q d)*((1/2-(d:ℝ))^k * (1/2+(d:ℝ))^(n-k))

variable (μ : Measure Gap) [IsProbabilityMeasure μ]
    {q : Gap → ℝ} (hm : Measurable q) (hq : ∀ d, q d ∈ Set.Icc (0:ℝ) 1)

include hm hq

private theorem balWordMix_integrable (n k : ℕ) : Integrable (balWordMix q n k) μ := by
  apply ((integrable_wordMass μ n k).mul_const 2).mono'
  · unfold balWordMix
    fun_prop
  filter_upwards [] with d
  have he : balWordMix q n k d = wordMass n k d + (2*q d-1)*wordSigned n k d := by
    unfold balWordMix wordMass wordSigned
    ring
  have hb : |2*q d-1| ≤ 1 := by rw [abs_le]; constructor <;> linarith [(hq d).1,(hq d).2]
  rw [Real.norm_eq_abs,he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg (wordMass_nonneg n k d),abs_mul]
  linarith only [mul_le_mul hb (word_bounds n k d).1 (abs_nonneg _) zero_le_one]

private theorem balWord_row (n : ℕ) (W : (ℕ → Bool) → ℝ) (F : ℝ → ℝ) (g : ℕ → ℝ)
    (he : ∀ t : ℝ, (∑ w : Fin n → Bool, let x := heatPad w; let u := heatHeads x n;
      W x * (((1+t)/2)^u*((1-t)/2)^(n-u)*g u)) = F t) :
    let T := fun d : Gap => q d * F (2*d.val) + (1-q d) * F (-(2*d.val))
    Integrable T μ ∧ (∫ d, T d ∂μ) =
      ∑ w : Fin n → Bool, let x := heatPad w; let u := heatHeads x n;
        W x * (wordLaw μ q n u * g u) := by
  intro T
  let L := fun (w : Fin n → Bool) (d : Gap) =>
    let x := heatPad w
    let u := heatHeads x n
    W x * (balWordMix q n u d * g u)
  have hi (w) : Integrable (L w) μ :=
    ((balWordMix_integrable μ hm hq n (heatHeads (heatPad w) n)).mul_const _).const_mul _
  have ht : T = fun d => ∑ w, L w d := by
    funext d
    unfold T
    rw [← he,← he,mul_sum,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun w _ => ?_
    have hp : (1+2*d.val)/2 = 1/2+d.val := by ring
    have hn : (1-2*d.val)/2 = 1/2-d.val := by ring
    simp only [L,balWordMix,sub_neg_eq_add,← sub_eq_add_neg,hp,hn]
    ring
  rw [ht]
  refine ⟨integrable_finsetSum _ (fun w _ => hi w),?_⟩
  rw [integral_finsetSum _ (fun w _ => hi w)]
  refine sum_congr rfl fun w _ => ?_
  dsimp only [L]
  rw [integral_const_mul,integral_mul_const]
  rfl

theorem balCallLaw_word (N : ℕ) (g : ℝ × ℝ → ℝ) :
    (∫ a, g a ∂balCallLaw μ q N) =
      (∑ n ∈ range N, ∑ w : Fin (n+1) → Bool, let x := heatPad w; let u := heatHeads x (n+1);
        (balSurvive x n - balSurvive x (n+1)) *
          (wordLaw μ q (n+1) u * g ((n:ℝ)+1,balS (n+1) u/4))) +
      ∑ w : Fin N → Bool, let x := heatPad w; let u := heatHeads x N;
        balSurvive x N * (wordLaw μ q N u * g ((N:ℝ),balS N u/4)) := by
  let F (n : ℕ) (x : ℝ) :=
    ∑ k ∈ range (n+2), balStop x n k * g ((n:ℝ)+1,balS (n+1) k/4)
  let G (x : ℝ) := ∑ k ∈ range (N+1), balLive x N k * g (N,balS N k/4)
  have hs (n : ℕ) := balWord_row μ hm hq (n+1) (fun x => balSurvive x n - balSurvive x (n+1))
    (F n) (fun k => g ((n:ℝ)+1,balS (n+1) k/4)) (fun t => bal_sum_stop t n (fun k => g ((n:ℝ)+1,balS (n+1) k/4)))
  have hl := balWord_row μ hm hq N (fun x => balSurvive x N) G
    (fun k => g (N,balS N k/4)) (fun t => bal_sum_live t N (fun k => g (N,balS N k/4)))
  have he (d : Gap) :
      q d * balValue (2*d.val) N g + (1-q d) * balValue (-(2*d.val)) N g =
      (∑ n ∈ range N, (q d * F n (2*d.val) + (1-q d) * F n (-(2*d.val)))) +
        (q d * G (2*d.val) + (1-q d) * G (-(2*d.val))) := by
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    unfold balValue F G
    ring
  rw [balCallLaw_expectation μ q hm hq N g]
  simp_rw [he]
  rw [integral_add (integrable_finsetSum _ (fun n _ => (hs n).1)) hl.1,
    integral_finsetSum _ (fun n _ => (hs n).1), hl.2]
  exact congrArg (· + _) (sum_congr rfl fun n _ => (hs n).2)

end ThresholdHC.SharpConstants
end

/-!
# An observable implementation of the balance comparator

The seed addresses and stopping convention coincide with those of the
heat call. The continuation probabilities and payout are specific to
the balance walk. The same seed law is used for every gap distribution.
-/

noncomputable section
namespace ThresholdHC.SharpConstants
open MeasureTheory Finset
open scoped Classical
open ThresholdHC.Tier6 (Gap signMean)
local notation "Tape" => ℕ → Bool
variable {N : ℕ}

def balTapeScore (N : ℕ) (a : HeatSeed N × (Tape)) : ℝ :=
  let n := heatTapeCost N a
  balS n (heatHeads a.2 n)/4

theorem balTape_stopped (s : HeatSeed N) (x y : Tape)
    (h : ∀ j < heatTapeCost N (s,x), x j = y j) :
    heatTapeCost N (s,y) = heatTapeCost N (s,x) ∧
    balTapeScore N (s,y) = balTapeScore N (s,x) := by
  have hc := (heatTape_stopped s x y h).1
  refine ⟨hc,?_⟩
  simp only [balTapeScore,hc,heatHeads_congr h]

theorem measurable_balTapeScore (N : ℕ) : Measurable (balTapeScore N) := by
  let cut := fun a : HeatSeed N × (Tape) => (a.1,heatTapePrefix N a.2)
  have hc : Measurable cut := measurable_fst.prodMk ((heatTapePrefix_measurable N).comp measurable_snd)
  let pad := fun a : HeatSeed N × (Fin N → Bool) => (a.1,heatPad a.2)
  have he : (balTapeScore N ∘ pad) ∘ cut = balTapeScore N := by
    funext a
    exact (balTape_stopped a.1 a.2 (heatPad (heatTapePrefix N a.2))
      (fun j hj => heatTapePrefix_pad a.2 N j (hj.trans_le (heatTapeCost_le a)))).2
  rw [← he]
  exact (measurable_of_finite _).comp hc

/-- On the event of reaching the cap the score still uses all N flips. -/
theorem balTape_partition (g : ℝ × ℝ → ℝ) (s : HeatSeed N) (x : Tape) :
    g ((heatTapeCost N (s,x):ℝ),balTapeScore N (s,x)) =
    (∑ j ∈ range N, if heatFirst s x = j then
      g ((j:ℝ)+1,balS (j+1) (heatHeads x (j+1))/4) else 0) +
      (if N ≤ heatFirst s x then g (N,balS N (heatHeads x N)/4) else 0) := by
  by_cases h : heatFirst s x < N
  · rw [sum_eq_single_of_mem (heatFirst s x) (mem_range.mpr h)
        (fun j _ hj => ite_eq_right (Ne.symm hj))]
    simp only [balTapeScore,heatTapeCost,not_le.mpr h,min_eq_right (Nat.succ_le_of_lt h),
      ↓reduceIte,Nat.cast_succ,add_zero]
  · rw [sum_eq_zero (fun j hj => ite_eq_right
        (show heatFirst s x ≠ j by have := mem_range.mp hj; omega))]
    simp only [balTapeScore,heatTapeCost,le_of_not_gt h,min_eq_left (show N ≤ heatFirst s x+1
      by omega),↓reduceIte,zero_add]

theorem balFirst_mass (x : Tape) {j : ℕ} (hj : j < N) :
    (balSeedLaw N).real {s | heatFirst s x = j} =
      balSurvive x j - balSurvive x (j+1) := by
  let _ := balSeedLaw_probability N
  have hs : heatActive (N := N) x (j+1) ⊆ heatActive x j :=
    fun s h => (heatActive_iff s x j).mpr ((Nat.le_succ j).trans ((heatActive_iff s x _).mp h))
  rw [heatFirst_event, measureReal_sdiff hs (Set.toFinite _).measurableSet,
    balActive_mass x hj.le,balActive_mass x hj]

section OneCall
variable (μ : Measure Gap) [IsProbabilityMeasure μ]
    {q : Gap → ℝ} (hm : Measurable q) (hq : ∀ d, q d ∈ Set.Icc (0:ℝ) 1)

include hm hq

theorem balTape_stop_expectation (g : ℝ × ℝ → ℝ) (j : ℕ) (hj : j < N) :
    let ν := (balSeedLaw N).prod (binaryTapeLaw μ q)
    let L := fun a : HeatSeed N × (Tape) =>
      if heatFirst a.1 a.2 = j then
        g ((j:ℝ)+1,balS (j+1) (heatHeads a.2 (j+1))/4) else 0
    Integrable L ν ∧
    (∫ a, L a ∂ν) = ∑ w : Fin (j+1) → Bool, let x := heatPad w; let u := heatHeads x (j+1);
      (balSurvive x j-balSurvive x (j+1)) *
        (wordLaw μ q (j+1) u * g ((j:ℝ)+1,balS (j+1) u/4)) := by
  let _ := balSeedLaw_probability N
  let _ := binaryTapeLaw_probability μ hm
  let A := fun x => heatActive (N := N) x j \ heatActive x (j+1)
  have ha (x y : Tape) (h : ∀ i < j+1, x i = y i) : A x = A y := by
    unfold A
    rw [heatActive_congr (N := N)
      (fun i (hi : i < j) => h i (by omega)),heatActive_congr (N := N) h]
  have he := seeded_prefix_integral (balSeedLaw N) (binaryTapeLaw μ q) (wordLaw μ q)
    (binaryTapeLaw_word μ hm hq) (j+1) A ha (fun u _ => g ((j:ℝ)+1,balS (j+1) u/4))
  have hA (x) : A x = {s | heatFirst s x = j} := (heatFirst_event x j).symm
  have ee (s : HeatSeed N) (x : Tape) : s ∈ A x ↔ heatFirst s x = j := by rw [hA]; rfl
  have hmass (x) : (balSeedLaw N).real (A x) =
      balSurvive x j - balSurvive x (j+1) := by rw [hA,balFirst_mass x hj]
  simpa only [ee,hmass] using he

theorem balTape_cap_expectation (g : ℝ × ℝ → ℝ) (N : ℕ) :
    let ν := (balSeedLaw N).prod (binaryTapeLaw μ q)
    let L := fun a : HeatSeed N × (Tape) =>
      if N ≤ heatFirst a.1 a.2 then g (N,balS N (heatHeads a.2 N)/4) else 0
    Integrable L ν ∧
    (∫ a, L a ∂ν) = ∑ w : Fin N → Bool, let x := heatPad w; let u := heatHeads x N;
      balSurvive x N * (wordLaw μ q N u * g ((N:ℝ),balS N u/4)) := by
  let _ := balSeedLaw_probability N
  let _ := binaryTapeLaw_probability μ hm
  have he := seeded_prefix_integral (balSeedLaw N) (binaryTapeLaw μ q) (wordLaw μ q)
    (binaryTapeLaw_word μ hm hq) N (fun x => heatActive (N := N) x N)
    (fun _ _ h => heatActive_congr h) (fun u _ => g (N,balS N u/4))
  simpa only [heatActive_iff,balActive_mass _ (le_refl N)] using he

theorem balTape_expectation (N : ℕ) (g : ℝ × ℝ → ℝ) :
    (∫ a, g ((heatTapeCost N a:ℝ),balTapeScore N a) ∂(balSeedLaw N).prod (binaryTapeLaw μ q)) =
    ∫ y, g y ∂balCallLaw μ q N := by
  have exit (j : ℕ) (hj : j ∈ range N) := balTape_stop_expectation μ hm hq g j (mem_range.mp hj)
  have cap := balTape_cap_expectation μ hm hq g N
  have part (a : HeatSeed N × (Tape)) := balTape_partition g a.1 a.2
  simp only [Prod.mk.eta] at part
  simp_rw [part]
  rw [integral_add (integrable_finsetSum _ (fun j hj => (exit j hj).1)) cap.1,
      integral_finsetSum _ (fun j hj => (exit j hj).1),cap.2,
      balCallLaw_word μ hm hq N g]
  exact congrArg (· + _) (sum_congr rfl fun j hj => (exit j hj).2)

theorem balTape_map (N : ℕ) :
    ((balSeedLaw N).prod (binaryTapeLaw μ q)).map
      (fun a => ((heatTapeCost N a:ℝ),balTapeScore N a)) = balCallLaw μ q N := by
  let _ := balSeedLaw_probability N
  let _ := binaryTapeLaw_probability μ hm
  let _ := balCallLaw_probability μ q hm hq N
  have hc : Measurable (fun a => (heatTapeCost N a:ℝ)) :=
    (measurable_from_nat (f := fun n => (n:ℝ))).comp (measurable_heatTape N).1
  have hf : Measurable (fun a => ((heatTapeCost N a:ℝ),balTapeScore N a)) :=
    hc.prodMk (measurable_balTapeScore N)
  ext s hs
  apply (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp
  rw [← integral_indicator_one hs,← integral_indicator_one hs,
      integral_map (f := s.indicator (1 : ℝ × ℝ → ℝ)) hf.aemeasurable
        (measurable_one.indicator hs).aestronglyMeasurable]
  exact balTape_expectation μ hm hq N _

end OneCall

/-- For each budget the very same tree works for every gap law and every
measurable sign kernel. Discarding the last unfinished call still counts
all its flips in the tree. -/
theorem balance_sampling_tree (B : ℝ) (hB : 51 ≤ B) :
    let b := ⌊B⌋₊
    ∃ (m : ℕ) (p Y : Fin m → ℝ) (N K : Fin m → Fin b → ℕ),
      SamplingTree p N K (fun _ => b) 1 0 0 univ ∧
      (∀ w, (∑ i, N w i) = b) ∧
      ∀ (μ : Measure Gap) [IsProbabilityMeasure μ] (q : Gap → ℝ), Measurable q →
        (∀ d, q d ∈ Set.Icc (0:ℝ) 1) →
        (∑ w, (p w * ∏ i, wordLaw μ q (N w i) (K w i)) * (Y w-signMean μ q)^2) =
          balanceRiskSq μ q B := by
  intro b
  let n := (b+10)/15
  have hn : 0 < n := by
    have h₅₁ : 51 ≤ b := Nat.le_floor (by simpa using hB)
    unfold n
    omega
  let _ := balSeedLaw_probability n
  obtain ⟨m,p,N,K,X,t,hN,hX⟩ := completed_seed_sampling_tree_all (balSeedLaw n)
    (heatTapeCost n) (balTapeScore n) (heatTapeCost_pos hn) balTape_stopped b
  refine ⟨m,p,fun w => max 0 (min 1 (X w + 1/2)),N,K,t,hN,?_⟩
  intro μ _ q hm hq
  let _ := binaryTapeLaw_probability μ hm
  have he := heat_completed_risk_map (measurable_heatTape n).1 (measurable_balTapeScore n)
    (heatTapeCost_pos hn) heatTapeCost_le (balTape_map μ hm hq n) b (signMean μ q)
  exact (hX μ q hm hq (fun z => (max 0 (min 1 (z + 1/2))-signMean μ q)^2)).symm.trans he

/-- Any uniform upper bound for the balance comparator is attained by
an observable randomized tree with the stated hard flip budget. -/
theorem balance_hard_tree_risk (μ : Measure Gap) [IsProbabilityMeasure μ]
    {B R : ℝ} (hB : 51 ≤ B) (hR : 0 ≤ R)
    (h : ∀ q : Gap → ℝ, Measurable q → (∀ d, q d ∈ Set.Icc (0:ℝ) 1) →
      balanceRiskSq μ q B ≤ R) : R ∈ hardTreeRiskSet μ B := by
  obtain ⟨m,p,Y,N,K,t,hn,hX⟩ := balance_sampling_tree B hB
  refine ⟨hR,m,⌊B⌋₊,p,Y,N,K,fun _ => ⌊B⌋₊,t,?_,?_⟩
  · intro w
    rw [← Nat.cast_sum,hn]
    exact Nat.floor_le (by linarith)
  · intro q hm hq
    exact (hX μ q hm hq).trans_le (h q hm hq)

end ThresholdHC.SharpConstants
end
