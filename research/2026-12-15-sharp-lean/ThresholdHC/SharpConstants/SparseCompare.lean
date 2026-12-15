import ThresholdHC.SharpConstants.SparseBounds
import ThresholdHC.SharpConstants.SparseSignal
import ThresholdHC.SharpConstants.SparseWindow

/-!
# Comparing the fair posterior signal with the optimal long-run reward

The relative error after averaging depends on the expectation of the
excess mass. Its exact value is the number of labels times the rarity.
-/
noncomputable section
namespace ThresholdHC.SharpConstants.Sparse
open Set Finset

def criticalInformation (e : ℝ) (m : ℕ) (T : Tape) :=
  criticalSignal e T ^ 2 / criticalMass e m T

private theorem fair_compare {e : ℝ} (he : e ∈ Ioo (0:ℝ) (1/2)) {m k : ℕ}
    (hm : 1 ≤ m) (hk : m < 2*(k+2))
    (r : ℕ) (p : Policy m r) (T : Tape) (hl : T.length+r ≤ m) (hf : flips T+r ≤ m) :
    0 ≤ fair m (criticalInformation e m) r p T ∧
    |fair m (criticalInformation e m) r p T - fair m (criticalPayoff e k) r p T| ≤
      4 * (e * (m:ℝ) * 2^(k+1)) * (criticalMass e m T - 1) := by
  induction r generalizing T with
  | zero =>
    simp only [Nat.add_zero] at hl hf
    have hh : 0 < criticalMass e m T :=
      lt_of_lt_of_le (by positivity) (critical_signal_le he.1.le hl)
    exact ⟨div_nonneg (sq_nonneg _) hh.le,critical_approx he.1 he.2.le hm hk hf hl⟩
  | succ r ih =>
    obtain ⟨i,p,q⟩ := p
    have hlen (b : Bool) : (read T i b).length + r ≤ m := by
      simp only [read,List.length_cons,List.length_eraseIdx]
      split <;> omega
    obtain ⟨ha,hc⟩ := ih p (read T i true) (hlen _) (by rw [flips_read]; omega)
    obtain ⟨hb,hd⟩ := ih q (read T i false) (hlen _) (by rw [flips_read]; omega)
    rw [fair,fair,← criticalMass_split e m T i]
    refine ⟨by positivity,abs_le.mpr ?_⟩
    constructor <;> linarith only [(abs_le.mp hc).1,(abs_le.mp hc).2,(abs_le.mp hd).1,(abs_le.mp hd).2]

theorem critical_best {e : ℝ} (he : e ∈ Ioo (0:ℝ) (1/2)) {m k : ℕ}
    (hm : 1 ≤ m) (hk : m < 2*(k+2)) {V : ℝ}
    (ho : IsGreatest (Set.range fun a : Policy m m => fair m (criticalPayoff e k) m a []) (e*V)) :
    ∃ v : ℝ, 0 ≤ v ∧
      IsGreatest (Set.range fun a : Policy m m => fair m (criticalInformation e m) m a []) (e*v) ∧
      |v-V| ≤ 4 * (e * (m:ℝ)^2 * 2^(k+1)) := by
  classical
  obtain ⟨u,hu⟩ := ho.1
  let _ := policies m m
  let _ := Fintype.ofFinite (Policy m m)
  let F := fun a : Policy m m => fair m (criticalInformation e m) m a []
  obtain ⟨p,_,hp⟩ := Finset.exists_max_image univ F ⟨u,mem_univ _⟩
  have hh (a : Policy m m) := fair_compare he hm hk m a [] (by simp) (by simp [flips])
  simp only [criticalMass,H,List.map_nil,List.sum_nil,add_zero,add_sub_cancel_left] at hh
  have hx := he.1
  refine ⟨F p/e,div_nonneg (hh p).1 he.1.le,?_,?_⟩
  · rw [mul_div_cancel₀ _ hx.ne']
    exact ⟨⟨p,rfl⟩,by rintro _ ⟨q,rfl⟩; exact hp q (mem_univ q)⟩
  · have hb := ho.2 (show fair m (criticalPayoff e k) m p [] ∈
        Set.range (fun a : Policy m m => fair m (criticalPayoff e k) m a []) from ⟨p,rfl⟩)
    have hq := hp u (mem_univ _)
    unfold F at hq ⊢
    rw [div_sub' hx.ne',abs_div,abs_of_pos hx,div_le_iff₀ hx,abs_le]
    constructor <;> linarith only [hu,hb,hq,(abs_le.mp (hh p).2).2,(abs_le.mp (hh u).2).1]

end ThresholdHC.SharpConstants.Sparse
end

/-!
# Critical hard-cap minimax risk from the optimal long-run reward

The finite comparison is quantitative. In particular the error in the
normalized risk goes to zero uniformly for bounded values of e times
two to the power of the cap. No convergence of that product is needed.
-/
noncomputable section
namespace ThresholdHC.SharpConstants.Sparse
open Filter Set Finset
open scoped Topology

theorem critical_game {e v : ℝ} (he : e ∈ Ioo (0:ℝ) (1/2)) {m : ℕ}
    (hm : 1 ≤ m) (hv : 0 ≤ v)
    (ho : IsGreatest (Set.range fun a : Policy m m => fair m (criticalInformation e m) m a [])
      (e*v)) :
    |hardGain m e/e - criticalG v| ≤ 21*e*(m:ℝ)^2 := by
  obtain ⟨p,hp⟩ := ho.1
  have ha (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (h : t*v ≤ 1) :
      criticalFloor e m*(2*t-t^2)*(e*v) - e^2 - 4*(1-criticalFloor e m*(1+e*m)) ∈
        improvements m e := by
    have hh := critical_attain he ht m p
    change t * fair m (criticalInformation e m) m p [] ≤ e → _ at hh
    change fair m (criticalInformation e m) m p [] = e*v at hp
    unfold criticalInformation at hp hh
    rw [hp] at hh
    exact hh (by linarith only [mul_le_mul_of_nonneg_left h he.1.le])
  have hb (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (g : ℝ) (hg : g ∈ improvements m e) :
      g ≤ 1 - criticalFloor e m * (1-e+e*t)^2 * (1+e*m - t^2*(e*v)) :=
    critical_bayes ⟨he.1,he.2.le⟩ ht (fun q => ho.2 ⟨q,rfl⟩) hg
  have h₀ : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  exact critical_squeeze he hm hv (fun t ht =>
    csSup_le ⟨_,ha 0 h₀ (by simp)⟩ (hb t ht)) (fun t ht h =>
    le_csSup ⟨_,hb 0 h₀⟩ (ha t ht h))

theorem critical_game_error {e M : ℝ} (he : e ∈ Ioo (0:ℝ) (1/2)) {m k j : ℕ}
    (hm : 1 ≤ m) (hk : m < 2*(k+2)) (hM : e * 2^m ≤ M)
    (ho : IsGreatest (Set.range fun a : Policy m m => fair m (criticalPayoff e k) m a [])
      (e * ∑ i ∈ range (j+1), term (e*2^m/(1-e)) i)) :
    |hardGain m e/e - criticalG (J (e*2^m))| ≤
      25 * (e * (m:ℝ)^2 * 2^(k+1)) + (2*M)*((1/2:ℝ)^(j+1) + e) := by
  obtain ⟨v,hv,hq,hw⟩ := critical_best he hm hk ho
  have he' := he.1
  have hz : 0 < e*2^m := by positivity
  have hh : e*2^m/(1-e) ≤ 2*M := by
    rw [div_le_iff₀ (by linarith [he.2])]
    linarith only [hM,mul_le_mul_of_nonneg_left he.2.le (hz.le.trans hM)]
  refine (abs_sub_le _ (criticalG v) _).trans
    ((add_le_add (critical_game he hm hv hq) (criticalG_lipschitz hv (J_positive hz).le)).trans ?_)
  have ha := critical_uniform_error he.1.le (show e < 1 by linarith [he.2]) hz.le (j+1)
  have hb := ha.trans (mul_le_mul_of_nonneg_right hh (by positivity))
  have hc := (abs_sub_le _ _ _).trans (add_le_add hw hb)
  have hd : e*(m:ℝ)^2 ≤ e*(m:ℝ)^2*2^(k+1) :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
  linarith only [hc,hd]

theorem critical_window_of_optimal
    (ho : ∀ {e : ℝ}, 0 ≤ e → e < 1 → ∀ k j : ℕ, j ≤ k+1 →
      let m := j+k+2
      IsGreatest (Set.range fun a : Policy m m => fair m (criticalPayoff e k) m a [])
        (e * ∑ i ∈ range (j+1), term (e*2^m/(1-e)) i))
    {ι : Type*} {l : Filter ι} {m : ι → ℕ} {e : ι → ℝ} {M : ℝ}
    (hm : Tendsto m l atTop) (he : Tendsto e l (𝓝[>] 0)) (hM : ∀ᶠ i in l, e i * 2^m i ≤ M) :
    Tendsto (fun i => hardGain (m i) (e i) / e i - criticalG (J (e i * 2^m i))) l (𝓝 0) := by
  let k := fun i => m i / 2 - 1
  let j := fun i => (m i - 1) / 2
  obtain ⟨he',he₀⟩ := tendsto_nhdsWithin_iff.mp he
  have hk : ∀ᶠ i in l, 2*(k i+1) ≤ m i+1 := by
    filter_upwards [hm.eventually (eventually_ge_atTop 2)] with i hi
    unfold k
    omega
  have hj : Tendsto (fun i => j i + 1) l atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [hm.eventually (eventually_ge_atTop (2*b+1))] with i hi
    unfold j
    omega
  have hr := critical_scale hm hk (e := e) he₀ hM
  have hd := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).comp hj
  have ht := (hr.const_mul 25).add ((hd.add he').const_mul (2*M))
  rw [zero_add,mul_zero,mul_zero,zero_add] at ht
  apply squeeze_zero_norm' _ ht
  filter_upwards [hm.eventually (eventually_ge_atTop 2),he₀,hM,
    he'.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with i hi (hp : 0 < e i) hu hh
  have ha : j i + k i + 2 = m i := by unfold k j; omega
  have hb := ho hp.le (by linarith) (k i) (j i) (by unfold k j; omega)
  rw [ha] at hb
  rw [Real.norm_eq_abs]
  exact critical_game_error ⟨hp,hh⟩ (by omega) (by unfold k; omega) hu hb

end ThresholdHC.SharpConstants.Sparse
end
