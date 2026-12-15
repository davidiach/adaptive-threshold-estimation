import ThresholdHC.SharpConstants.Experiments
import ThresholdHC.SharpConstants.FiveCoins

/-!
# Known-law upper envelopes on the five-flip window

Use the same linear payments throughout the small-mass region.
Three polynomial identities suffice since the normalized endpoint
loss is convex in the clipping slope. The larger-mass rule uses only
the five-equal outcome.
-/

noncomputable section
namespace ThresholdHC.SharpConstants.Five.Fixed
open MeasureTheory
open ThresholdHC.Tier6 (Gap modulus)

def small (t : ℝ) : Pay := ⟨36/5*t,2*t,t,t/2,t/2⟩
def payments (t : ℝ) := if t ≤ 27/1000 then small t else large

theorem feasible {t : ℝ} (ht : 0 ≤ t) : Feasible (payments t) t := by
  unfold payments
  split_ifs
  · constructor <;> simp only [small] <;> nlinarith
  · constructor <;> norm_num [large]

private theorem endpoint_105 {t : ℝ} (ht : 0 ≤ t) :
    P t (payments t) ≤ 250158/10^6 * (1-105/1000*t)^2 := by
  unfold payments
  rw [← sub_nonneg]
  split_ifs with h
  · have hh := sub_nonneg.mpr h
    rw [show 250158/10^6 * (1-105/1000*t)^2 - P t (small t) =
        (t-6247/1000000)^2 *
          (t^3/8 + 5756247/4000000*t^2 +
            406906201924973/8000000000000*(27/1000-t) + 3345315280398288473/2000000000000000000) +
        (t-6247/1000000+3295798085859050081/3200000000000000000000000)^2 +
        1218607198752915055381239464243188333893439/10240000000000000000000000000000000000000000000000 by unfold P small;ring]
    positivity
  · have hh := sub_pos.mpr (lt_of_not_ge h)
    rw [show 250158/10^6 * (1-105/1000*t)^2 - P t large =
        55159839/20000000000*(t-27/1000)^2 +
        882407515653/10000000000000*(t-27/1000) + 144428148903679/180000000000000000 by
      unfold P large;ring]
    positivity

private theorem endpoint_145 {t : ℝ} (ht : 0 ≤ t) :
    P t (payments t) ≤ 250320/10^6 * (1-145/1000*t)^2 := by
  unfold payments
  rw [← sub_nonneg]
  split_ifs with h
  · have hh := sub_nonneg.mpr h
    rw [show 250320/10^6 * (1-145/1000*t)^2 - P t (small t) =
        (t-9097/1000000)^2 *
          (t^3/8 + 5759097/4000000*t^2 +
            406840520733773/8000000000000*(27/1000-t) + 2771100034275612923/2000000000000000000) +
        (t-9097/1000000+590701951110357281/3200000000000000000000000)^2 +
        91707749479007131055518205560310808530287039/10240000000000000000000000000000000000000000000000 by unfold P small;ring]
    positivity
  · have hh := sub_pos.mpr (lt_of_not_ge h)
    rw [show 250320/10^6 * (1-145/1000*t)^2 - P t large =
        2631489/500000000*(t-27/1000)^2 +
        17079100203/250000000000*(t-27/1000) + 1910677499329/4500000000000000 by
      unfold P large;ring]
    positivity

private theorem endpoint_185 {t : ℝ} (ht : 0 ≤ t) :
    P t (payments t) ≤ 250530/10^6 * (1-185/1000*t)^2 := by
  unfold payments
  rw [← sub_nonneg]
  split_ifs with h
  · have hh := sub_nonneg.mpr h
    rw [show 250530/10^6 * (1-185/1000*t)^2 - P t (small t) =
        (t-387/31250)^2 *
          (t^3/8 + 360149/250000*t^2 +
            99307790017/1953125000*(27/1000-t) + 8241633043636809/7812500000000000) +
        (t-387/31250+12520540463151/48828125000000000000)^2 +
        10283573815609586275911042411151199/2384185791015625000000000000000000000000 by unfold P small;ring]
    positivity
  · have hh := sub_pos.mpr (lt_of_not_ge h)
    rw [show 250530/10^6 * (1-185/1000*t)^2 - P t large =
        34297557/4000000000*(t-27/1000)^2 +
        96783834039/2000000000000*(t-27/1000) + 3391917071477/36000000000000000 by
      unfold P large;ring]
    positivity


private theorem interpolate {p x y a b r : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (h₁ : p ≤ a*x^2) (h₂ : p ≤ b*y^2) :
    p ≤ ((1-r)*a+r*b)*((1-r)*x+r*y)^2 := by
  have hr₀ := sub_nonneg.mpr hr'
  have hxy : x*y ≤ ((1-r)*x+r*y)*((1-r)*y+r*x) := by
    linarith only [mul_nonneg (mul_nonneg hr hr₀) (sq_nonneg (x-y))]
  have hq : ((1-r)*y+r*x)^2 ≤ (1-r)*y^2+r*x^2 := by
    linarith only [mul_nonneg (mul_nonneg hr hr₀) (sq_nonneg (x-y))]
  have hs : (x*y)^2 ≤ ((1-r)*x+r*y)^2*((1-r)*y^2+r*x^2) :=
    (pow_le_pow_left₀ (by positivity) hxy 2).trans
      ((mul_pow _ _ _).le.trans (mul_le_mul_of_nonneg_left hq (sq_nonneg _)))
  have hp : 0 < (1-r)*y^2+r*x^2 := by
    rcases hr.eq_or_lt with h|h
    · subst r;simpa using sq_pos_of_pos hy
    · positivity
  apply le_of_mul_le_mul_right _ hp
  linarith only [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (1-r)*y^2 by positivity),
    mul_le_mul_of_nonneg_left h₂ (show 0 ≤ r*x^2 by positivity),
    mul_le_mul_of_nonneg_left hs (show 0 ≤ (1-r)*a+r*b by positivity)]

def envelope (a : ℝ) :=
  if a ≤ 145/1000 then 250158/10^6+(a-105/1000)*405/100000
  else 250320/10^6+(a-145/1000)*525/100000

theorem upper_endpoint {t a : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1)
    (hl : 105/1000 ≤ a) (hh : a ≤ 185/1000) :
    P t (payments t) ≤ envelope a * (1-a*t)^2 := by
  unfold envelope
  split_ifs with h
  · refine (interpolate (by linarith : 0 < 1-105/1000*t)
      (by linarith : 0 < 1-145/1000*t) (by norm_num) (by norm_num)
      (by linarith : 0 ≤ 25*(a-105/1000)) (by linarith)
      (endpoint_105 ht) (endpoint_145 ht)).trans_eq ?_
    ring
  · refine (interpolate (by linarith : 0 < 1-145/1000*t)
      (by linarith : 0 < 1-185/1000*t) (by norm_num) (by norm_num)
      (by linarith : 0 ≤ 25*(a-145/1000)) (by linarith)
      (endpoint_145 ht) (endpoint_185 ht)).trans_eq ?_
    ring

def a (B : ℝ) := 1-2/Real.sqrt B

theorem slope_range {B : ℝ} (hB : 5 ≤ B) (hB' : B < 6) :
    105/1000 ≤ a B ∧ a B ≤ 185/1000 := by
  have hp := Real.sqrt_pos.mpr (by linarith : 0 < B)
  have he := Real.sq_sqrt (by linarith : 0 ≤ B)
  unfold a
  rw [le_sub_comm,sub_le_comm,div_le_iff₀ hp,le_div_iff₀ hp]
  constructor <;> nlinarith

theorem known_upper {B : ℝ} (hB : 5 ≤ B) (hB' : B < 6)
    (μ : Measure Gap) [IsProbabilityMeasure μ]
    {q : Gap → ℝ} (hq : Measurable q) (hb : ∀ d, q d ∈ Set.Icc (0:ℝ) 1) :
    treeRisk μ q (payments (mass μ (a B))) ≤ envelope (a B)*(modulus μ (1/Real.sqrt B))^2 := by
  obtain ⟨hl,hh⟩ := slope_range hB hB'
  have ha : 0 < a B := by linarith
  have ha' : a B ≤ 1/5 := by linarith
  obtain ⟨ht,hu⟩ := mass_bounds μ ha ha'
  have hm : Measurable (fun d => 2*q d-1) := by fun_prop
  have hm' (d : Gap) : |2*q d-1| ≤ 1 := by rw [abs_le]; constructor <;> linarith [(hb d).1,(hb d).2]
  rw [treeRisk_eq μ hq hb]
  apply (endpoint_law μ ha ha' hm hm' (feasible ht)).trans
  have h := upper_endpoint ht hu hl hh
  rwa [mass_modulus μ ha ha',show (1-a B)/2=1/Real.sqrt B by unfold a;ring] at h

end ThresholdHC.SharpConstants.Five.Fixed
end

/-!
# Weighted Bayes lower bounds for each five-flip budget

The two priors use the same gap laws at endpoint masses 0 and 3/5.
Changing their relative weight at slope 0.145 keeps the lower bound
strictly above the entire known-law envelope.
-/
noncomputable section
namespace ThresholdHC.SharpConstants.Five.Fixed
open Filter MeasureTheory Topology

def lowPrior : Prior := ⟨3,5,200,3,200⟩
def highPrior : Prior := ⟨3,5,50,1,50⟩

set_option maxHeartbeats 3000000 in
theorem low_check : 253459741 * 10^13 ≤ lowPrior.bellman 5 [] := by
  decide +kernel

set_option maxHeartbeats 3000000 in
theorem high_check : 254504931 * 10^13 ≤ highPrior.bellman 5 [] := by
  decide +kernel

def excess : ℝ := 71 / 10^7

theorem excess_gt : 7/10^6 < excess := by norm_num [excess]

private theorem left_bound {x : ℝ} (hl : 105/1000 ≤ x) (hh : x ≤ 145/1000) :
    (envelope x + excess) * (1 + 3/200 * (1-x*(3/5))^2) ≤ 25345974/10^8 := by
  have ha := sub_nonneg.mpr hl
  have hb := sub_nonneg.mpr hh
  have hx : 0 ≤ x := by linarith
  rw [← sub_nonneg,show 25345974/10^8 - (envelope x + excess) *
      (1 + 3/200 * (1-x*(3/5))^2) =
      (x-105/1000)*(145/1000-x)*(2187/10^8*x+128116269/10^11) +
        163919543/80000000000000*(145/1000-x) +
        5332687403/80000000000000*(x-105/1000) by
      rw [envelope,ite_eq_left hh,excess]
      ring]
  positivity

private theorem right_bound {x : ℝ} (hl : 145/1000 < x) (hh : x ≤ 185/1000) :
    (envelope x + excess) * (1 + 1/50 * (1-x*(3/5))^2) ≤ 25450493/10^8 := by
  have ha := sub_nonneg.mpr hl.le
  have hb := sub_nonneg.mpr hh
  have hx : 0 ≤ x := by linarith
  rw [← sub_nonneg,show 25450493/10^8 - (envelope x + excess) *
      (1 + 1/50 * (1-x*(3/5))^2) =
      (x-145/1000)*(185/1000-x)*(189/5000000*x+42083703/25000000000) +
        2265895801/20000000000000*(185/1000-x) +
        3867685909/20000000000000*(x-145/1000) by
      rw [envelope,ite_eq_right (not_le.mpr hl),excess]
      ring]
  positivity

theorem ordered_pair :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ ∧ δ ≤ 1/4 ∧
      ∀ p : Sparse.Policy 5 5, ∀ z : Sparse.Pay 5,
        25345974/10^8 < loss 0 δ 5 p z [] + 3/200*loss (3/5) δ 5 p z [] ∧
        25450493/10^8 < loss 0 δ 5 p z [] + 1/50*loss (3/5) δ 5 p z [] := by
  have hl : 25345974/10^8 < (lowPrior.bellman 5 []:ℝ)/precision := by
    apply lt_of_lt_of_le _ (div_le_div_of_nonneg_right (Nat.cast_le.mpr low_check)
      (by positivity : 0 ≤ (precision:ℝ)))
    norm_num [precision]
  have hh : 25450493/10^8 < (highPrior.bellman 5 []:ℝ)/precision := by
    apply lt_of_lt_of_le _ (div_le_div_of_nonneg_right (Nat.cast_le.mpr high_check)
      (by positivity : 0 ≤ (precision:ℝ)))
    norm_num [precision]
  filter_upwards [lowPrior.bayes_lower (by norm_num [Prior.valid,lowPrior]) hl,
    highPrior.bayes_lower (by norm_num [Prior.valid,highPrior]) hh,
    Ioc_mem_nhdsGT (by norm_num : (0:ℝ)<1/4)] with δ h₁ h₂ hd
  refine ⟨hd.1,hd.2,fun p z => ⟨?_,?_⟩⟩
  · have h := h₁ p z
    simp only [lowPrior,Nat.cast_ofNat] at h
    linarith only [h]
  · have h := h₂ p z
    simp only [highPrior,Nat.cast_ofNat,Nat.cast_one] at h
    linarith only [h]

private theorem separate {x u v : ℝ} (hl : 105/1000 ≤ x) (hh : x ≤ 185/1000)
    (hu : 25345974/10^8 ≤ u + 3/200*v)
    (hv : 25450493/10^8 ≤ u + 1/50*v) :
    (envelope x + excess) ≤ u ∨ (envelope x + excess)*(1-x*(3/5))^2 ≤ v := by
  rcases le_or_gt (envelope x + excess) u with he|he
  · exact Or.inl he
  right
  rcases le_or_gt x (145/1000) with h|h
  · linarith only [left_bound hl h,he,hu]
  · linarith only [right_bound h hh,he,hv]

/-- The gap pair and range of δ work simultaneously for all budgets,
all sampling and payment trees, and all private seed distributions. -/
theorem randomized_pair :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ ∧ δ ≤ 1/4 ∧
      ∀ B : ℝ, 5 ≤ B → B < 6 →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
      (p : Ω → Sparse.Policy 5 5) (z : Ω → Sparse.Pay 5),
      let L := fun t ω => loss t δ 5 (p ω) (z ω) []
      Integrable (L 0) ν → Integrable (L (3/5)) ν →
      ∃ t ∈ ({0,3/5} : Set ℝ), (envelope (a B) + excess)*(1-a B*t)^2 ≤ ∫ ω, L t ω ∂ν := by
  filter_upwards [ordered_pair] with δ hd
  refine ⟨hd.1,hd.2.1,?_⟩
  intro B hB hB' Ω _ ν _ p z L h₀ hc
  have hi {b c : ℝ} (h : ∀ ω, c ≤ L 0 ω + b*L (3/5) ω) :
      c ≤ (∫ ω, L 0 ω ∂ν) + b*(∫ ω, L (3/5) ω ∂ν) := by
    have hh : Integrable (fun ω => L 0 ω + b*L (3/5) ω) ν := h₀.add (hc.const_mul _)
    have h' := integral_mono (integrable_const c) hh h
    rwa [integral_const,probReal_univ,one_smul,integral_add h₀ (hc.const_mul b),integral_const_mul] at h'
  obtain ⟨hl,hh⟩ := slope_range hB hB'
  rcases separate hl hh (hi (fun ω => (hd.2.2 (p ω) (z ω)).1.le))
      (hi (fun ω => (hd.2.2 (p ω) (z ω)).2.le)) with hu|hv
  · exact ⟨0,by simp,by simpa using hu⟩
  · exact ⟨3/5,by simp,hv⟩

end ThresholdHC.SharpConstants.Five.Fixed
end

/-!
# Five-flip risk on the ordered sampling tree

Each bit chooses the next branch, with a different label choice possible
at every node. The leaf probability is the product over labels of the
actual ordered word probabilities. The leaf payments are arbitrary real
numbers. This is the same sampling index type used in the Bayes bound.
-/
noncomputable section
namespace ThresholdHC.SharpConstants.Five.Fixed
open MeasureTheory
open scoped ENNReal
open ThresholdHC.Tier6 (Gap signMean modulus clippedGap)
open Sparse (Tape Policy)

def heads : List Bool → ℕ
  | [] => 0
  | true::w => heads w + 1
  | false::w => heads w

def tapeProb (W : ℕ → ℕ → ℝ) (T : Tape) :=
  (T.map (fun w => W w.length (heads w))).prod

def ordered (W : ℕ → ℕ → ℝ) (θ : ℝ) :
    (r : ℕ) → Policy 5 r → Sparse.Pay r → Tape → ℝ
  | 0,_,z,T => tapeProb W T * ((show ℝ from z)-θ)^2
  | r+1,(i,p,q),(x,y),T =>
    ordered W θ r p x (Sparse.read T i true) + ordered W θ r q y (Sparse.read T i false)

def orderedRisk (μ : Measure Gap) (q : Gap → ℝ) (p : Policy 5 5) (z : Sparse.Pay 5) :=
  ordered (wordLaw μ q) (signMean μ q) 5 p z []

def pairLaw (d : Gap) (t : ℝ) :=
  ENNReal.ofReal (1-t) • Measure.dirac d +
    ENNReal.ofReal t • Measure.dirac (⟨1/2, by norm_num⟩ : Gap)

theorem pair_probability (d : Gap) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    IsProbabilityMeasure (pairLaw d t) := by
  constructor
  simp [pairLaw,← ENNReal.ofReal_add (sub_nonneg.mpr ht.2) ht.1]

theorem pair_expectation (d : Gap) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (f : Gap → ℝ) :
    (∫ x, f x ∂pairLaw d t) = (1-t)*f d+t*f ⟨1/2,by norm_num⟩ := by
  have ha : Integrable f (ENNReal.ofReal (1-t) • Measure.dirac d) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  have hb : Integrable f (ENNReal.ofReal t • Measure.dirac (⟨1/2,by norm_num⟩ : Gap)) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  rw [pairLaw,integral_add_measure ha hb,integral_smul_measure,integral_smul_measure,
    integral_dirac,integral_dirac,ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2),
    ENNReal.toReal_ofReal ht.1,smul_eq_mul,smul_eq_mul]

theorem pair_modulus {B : ℝ} (hB : 5 ≤ B) (hB' : B < 6)
    (d : Gap) (hd : d.val ≤ 1/4) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    modulus (pairLaw d t) (1/Real.sqrt B) = 1-a B*t := by
  have hp := Real.sqrt_pos.mpr (by linarith : 0 < B)
  have he := Real.sq_sqrt (by linarith : 0 ≤ B)
  have ha : d.val ≤ 1/Real.sqrt B := hd.trans ((le_div_iff₀ hp).mpr (by nlinarith))
  have hb : 1/Real.sqrt B ≤ 1/2 := (div_le_iff₀ hp).mpr (by nlinarith)
  rw [modulus,pair_expectation d ht,clippedGap,clippedGap,
    min_eq_left ((one_le_div d.property.1).mpr ha),
    min_eq_right ((div_le_one (by norm_num : (0:ℝ)<1/2)).mpr hb)]
  unfold a
  norm_num
  ring

private theorem heads_le (w : List Bool) : heads w ≤ w.length := by
  induction w with
  | nil => simp [heads]
  | cons b w ih => cases b <;> simp [heads] <;> omega

private theorem raw_word (x : ℝ) (w : List Bool) :
    Sparse.word x w =
      2^w.length * ((1/2+x)^heads w * (1/2-x)^(w.length-heads w)) := by
  induction w with
  | nil => simp [Sparse.word,heads]
  | cons b w ih =>
    cases b
    · simp only [Sparse.word,ih,List.length_cons,heads,
        show w.length+1-heads w = w.length-heads w+1 by have := heads_le w;omega,pow_succ]
      ring
    · simp only [Sparse.word,ih,List.length_cons,heads,Nat.add_sub_add_right,pow_succ]
      ring

def signKernel (b : Bool) (_ : Gap) : ℝ := if b then 1 else 0

private theorem likelihood_eq (d : Gap) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (b : Bool) (T : Tape) :
    likelihood t d.val b T = 2^(T.map List.length).sum *
      tapeProb (wordLaw (pairLaw d t) (signKernel b)) T := by
  have h (w : List Bool) :
      (1-t)*Sparse.word (if b then d.val else -d.val) w +
        t*Sparse.word (if b then 1/2 else -1/2) w =
        2^w.length*wordLaw (pairLaw d t) (signKernel b) w.length (heads w) := by
    rw [wordLaw,pair_expectation d ht,raw_word,raw_word]
    cases b <;> simp [signKernel] <;> ring
  induction T with
  | nil => simp [likelihood,tapeProb]
  | cons w T ih =>
    unfold likelihood tapeProb at ih ⊢
    rw [List.map_cons,List.prod_cons,h,ih,List.map_cons,List.sum_cons,List.map_cons,List.prod_cons,
      pow_add]
    ring

private theorem read_size (T : Tape) (i : ℕ) (b : Bool) :
    ((Sparse.read T i b).map List.length).sum = (T.map List.length).sum+1 := by
  by_cases h : i < T.length
  · have hs := ((List.getElem_cons_eraseIdx_perm h).map List.length).sum_eq
    simp only [Sparse.read,List.getElem?_eq_getElem h,Option.getD_some,List.map_cons,
      List.length_cons,List.sum_cons] at hs ⊢
    omega
  · simp [Sparse.read,List.getElem?_eq_none (le_of_not_gt h),
      List.eraseIdx_of_length_le (le_of_not_gt h),Nat.add_comm]

private theorem weighted_loss (d : Gap) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (r : ℕ) (p : Policy 5 r) (z : Sparse.Pay r) (T : Tape) :
    loss t d.val r p z T = 2^(T.map List.length).sum *
      (ordered (wordLaw (pairLaw d t) (signKernel true)) 1 r p z T +
        ordered (wordLaw (pairLaw d t) (signKernel false)) 0 r p z T)/2 := by
  induction r generalizing T with
  | zero =>
    rw [loss,ordered,ordered,likelihood_eq d ht,likelihood_eq d ht]
    ring
  | succ r ih =>
    obtain ⟨i,p,q⟩ := p
    obtain ⟨x,y⟩ := z
    rw [loss,ordered,ordered,ih p x,ih q y,read_size,read_size,pow_succ]
    ring

theorem loss_eq (d : Gap) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (p : Policy 5 5) (z : Sparse.Pay 5) :
    loss t d.val 5 p z [] =
      (orderedRisk (pairLaw d t) (signKernel true) p z +
        orderedRisk (pairLaw d t) (signKernel false) p z)/2 := by
  have h₁ : signMean (pairLaw d t) (signKernel true) = 1 := by
    rw [signMean,pair_expectation d ht];simp [signKernel]
  have h₀ : signMean (pairLaw d t) (signKernel false) = 0 := by
    rw [signMean,pair_expectation d ht];simp [signKernel]
  simp only [weighted_loss d ht,orderedRisk,h₁,h₀,List.map_nil,List.sum_nil,pow_zero,one_mul]

end ThresholdHC.SharpConstants.Five.Fixed
end

/-!
# The explicit five-flip rule as an ordered tree

Index zero follows the last coin. Index five always starts a new one
because at most four labels have appeared before the final choice.
The ordered sum checks all 32 leaves against the word probabilities.
-/
noncomputable section
namespace ThresholdHC.SharpConstants.Five.Fixed
open MeasureTheory
open ThresholdHC.Tier6 (Gap signMean modulus)
open Sparse (Policy)

abbrev Plan (r : ℕ) := Policy 5 r × Sparse.Pay r

def pay (z : ℝ) : Plan 0 := ((),(1/2+z:ℝ))

def ask {r : ℕ} (i : Fin 6) (p q : Plan r) : Plan (r+1) :=
  ((i,p.1,q.1),(p.2,q.2))

def fresh (x : ℝ) : Plan 1 := ask 5 (pay x) (pay (-x))

def twoFresh (x : ℝ) : Plan 2 :=
  ask 5 (ask 5 (pay x) (pay 0)) (ask 5 (pay 0) (pay (-x)))

def threeLeft (z : Pay) : Plan 3 :=
  ask 5 (ask 0 (ask 0 (pay z.B) (pay 0)) (fresh z.E))
    (ask 0 (fresh z.E) (ask 0 (pay 0) (pay (-z.B))))

def plan (z : Pay) : Plan 5 :=
  ask 5
    (ask 0
      (ask 0 (ask 0 (ask 0 (pay z.A) (pay 0)) (fresh z.D)) (twoFresh z.C))
      (threeLeft z))
    (ask 0
      (threeLeft z)
      (ask 0 (twoFresh z.C) (ask 0 (fresh z.D) (ask 0 (pay 0) (pay (-z.A))))))

private theorem pay_eval (W : ℕ → ℕ → ℝ) (θ z : ℝ) (T : Sparse.Tape) :
    ordered W θ 0 (pay z).1 (pay z).2 T =
      tapeProb W T * ((1/2-θ)^2 + increment θ z) := by
  change tapeProb W T * (1/2+z-θ)^2 = _
  unfold increment
  ring

private theorem ask_eval {r : ℕ} (W : ℕ → ℕ → ℝ) (θ : ℝ) (i : Fin 6)
    (p q : Plan r) (T : Sparse.Tape) :
    ordered W θ (r+1) (ask i p q).1 (ask i p q).2 T =
      ordered W θ r p.1 p.2 (Sparse.read T i true) +
      ordered W θ r q.1 q.2 (Sparse.read T i false) := by
  unfold ask
  rw [ordered]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
theorem plan_risk (μ : Measure Gap) [IsProbabilityMeasure μ]
    {q : Gap → ℝ} (hq : Measurable q) (hb : ∀ d, q d ∈ Set.Icc (0:ℝ) 1) (z : Pay) :
    orderedRisk μ q (plan z).1 (plan z).2 = treeRisk μ q z := by
  let W := wordLaw μ q
  obtain ⟨hr,_,h⟩ := wordLaw_valid μ hq hb
  have ht (n : ℕ) : W (n+1) 1 = W n 0 - W (n+1) 0 :=
    eq_sub_of_add_eq' (h n 0 (by omega))
  have hh (n : ℕ) : W (n+1) n = W n n - W (n+1) (n+1) :=
    eq_sub_of_add_eq (h n n le_rfl)
  have he : W 1 0 = 1 - W 1 1 := eq_sub_of_add_eq ((h 0 0 le_rfl).trans hr)
  have hm : W 2 1 = (1-W 2 0-W 2 2)/2 := by linarith only [ht 1,hh 1,he]
  have h₂ := ht 2
  have h₃ := ht 3
  have h₄ := ht 4
  have h₂' := hh 2
  have h₃' := hh 3
  have h₄' := hh 4
  norm_num [W] at h₂ h₃ h₄ h₂' h₃' h₄' he hm
  have e₀ : increment (signMean μ q) 0 = 0 := by simp [increment]
  simp only [orderedRisk,plan,threeLeft,twoFresh,fresh,pay_eval,ask_eval,e₀]
  norm_num [Sparse.read,tapeProb,heads,treeRisk,changeProb,pair,
    h₂,h₃,h₄,h₂',h₃',h₄',he,hm]
  ring

end ThresholdHC.SharpConstants.Five.Fixed
end
