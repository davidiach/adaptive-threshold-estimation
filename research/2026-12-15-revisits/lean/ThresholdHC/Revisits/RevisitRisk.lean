import ThresholdHC.Revisits.RevisitState
import ThresholdHC.Revisits.CapBayes
import ThresholdHC.Revisits.CapLeaf
import ThresholdHC.Revisits.CapEnvelope

/-!
# Lower bound under arbitrary interleaving

Induct on the actual decision tree. A step updates one label in all four
vectors. Both continuations can choose their next label independently.
The two tests have the same known gap law and opposite signs.
-/

noncomputable section
namespace ThresholdHC.Revisits.Envelope

variable {m N t : ℕ} {a : Fin m → ℕ} {x y u v : Fin m → ℝ} {w : ℕ → ℝ}
    {r η : ℝ}

/-- Squared loss under the signed two-gap experiment, expressed relative
to the fair binary tree. Every flip multiplies that label's two likelihoods.
Only at the leaf are the two likelihoods mixed, once per label. -/
def Plan.risk (r η θ : ℝ) : Plan m → (Fin m → ℝ) → (Fin m → ℝ) → ℝ
  | .report z, x, u => shifted x u * (z-θ)^2
  | .flip i p q, x, u =>
      (p.risk r η θ (up x i r) (up u i η) + q.risk r η θ (up x i (-r)) (up u i (-η)))/2

def Plan.mse (p : Plan m) (r η θ : ℝ) := p.risk r η θ (fun _ => 1) (fun _ => 1)

private theorem cert_step (r : ℝ) (t : ℕ) (hr : r^2 ≤ 1)
    {P Q V W P₁ Q₁ V₁ W₁ P₂ Q₂ V₂ W₂ : ℝ}
    (hp : (P₁+P₂)/2=P) (hq : (Q₂+Q₁)/2=Q)
    (hv : (V₁+V₂)/2 ≤ (1+8*r^2/125^2)*V) (hw : (W₂+W₁)/2 ≤ (1+8*r^2/125^2)*W)
    (hc : (1-r^2/125^2)*P*Q ≤ (P₁*Q₁+P₂*Q₂)/2) :
    cert r (t+1) P Q V W ≤ (cert r t P₁ Q₁ V₁ W₁ + cert r t P₂ Q₂ V₂ W₂)/2 := by
  have ha : 0 ≤ (1+8*r^2/125^2)^t := by positivity
  have hb : 0 ≤ (1-r^2/125^2)^t := pow_nonneg (by linarith) _
  unfold cert
  rw [pow_succ _ t, pow_succ _ t]
  generalize (1+8*r^2/125^2)^t = A at ha ⊢
  generalize (1-r^2/125^2)^t = B at hb ⊢
  have hvw := mul_le_mul_of_nonneg_left (add_le_add hv hw) ha
  have hpq := mul_le_mul_of_nonneg_left hc hb
  norm_num at hvw hpq ⊢
  ring_nf at hvw hpq ⊢
  linarith only [hp, hq, hvw, hpq]


theorem bound_tree (p : Plan m)
    (hr : 0 < r) (hr' : r < 1) (he : 0 ≤ η) (he' : η ≤ 1)
    (hprod : (0.957:ℝ)^250 ≤ (1-r^2)^m)
    (hw : ∀ j ≤ N, 1 ≤ w j)
    (hs : ∀ j < N, w (j+1) < 8 ∧ w (j+1)*8*r^2 ≤ (w j - w (j+1))*(8 - w (j+1)))
    (s : Prefix m N t r η a x y u v) (hp : p.legal N a t) :
    (1-η)^m * cert r t (mass x) (mass y) (phi w a x) (phi w a y) ≤
      (p.risk r η 1 x u + p.risk (-r) (-η) 0 y v)/2 := by
  have hpow := pow_nonneg (sub_nonneg.mpr he') m
  have hr₂ : r^2 ≤ 1 := by nlinarith
  induction p generalizing a t x y u v with
  | report z =>
    change t = 0 at hp
    subst t
    have ht : ∑ i, a i = m := by simpa using s.total
    have hh := cert_leaf r z (mass_pos s.xpos) (mass_pos s.ypos)
      (mass_product s.xpos s.ypos s.pair ht hprod)
      (mass_sq_le_phi hw s.cap x) (mass_sq_le_phi hw s.cap y)
    refine (mul_le_mul_of_nonneg_left hh hpow).trans ?_
    have h₁ := shifted_ge s.xpos s.weakP ht he he'
    have h₂ := shifted_ge s.ypos s.weakQ ht he he'
    simp only [Plan.risk, sub_zero]
    linarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg (z-1)),
      mul_le_mul_of_nonneg_right h₂ (sq_nonneg z)]
  | flip i p q ih₁ ih₂ =>
    rw [Plan.legal] at hp
    obtain ⟨ht,hi,hp,hq⟩ := hp
    cases t with
    | zero => omega
    | succ t =>
      have s₁ := s.next i hi hr hr' he he' (Or.inl rfl) (Or.inl rfl)
      have s₂ := s.next i hi hr hr' he he' (Or.inr rfl) (Or.inr rfl)
      simp only [neg_neg] at s₂
      have h₁ := ih₁ s₁ hp
      have h₂ := ih₂ s₂ hq
      have hxy : ∀ j, x j * y j ≤ 1 := fun j => by
        rw [s.pair]
        exact pow_le_one₀ (by linarith) (by nlinarith)
      have hh := cert_step r t hr₂ (mass_step x i r) (mass_step y i r)
        (phi_step hw hs s.cap s.xpos i hi) (phi_step hw hs s.cap s.ypos i hi)
        (mass_cross s.xpos s.ypos hxy i)
      refine (mul_le_mul_of_nonneg_left hh hpow).trans ?_
      simp only [Plan.risk, neg_neg]
      linarith only [h₁,h₂]

/-- Every legal decision tree has the same lower bound on its average
squared error. The right side in cert_root is independent of the tree. -/
theorem revisit_bound (p : Plan m) (hm : 39 ≤ m) (hN : 7*N ≤ m)
    (hr : 0 < r) (he : (m:ℝ)*r^2 = (2.9:ℝ)^2) (hη : η = 1/(1000000*m))
    (hp : p.legal N (fun _ => 0) m) :
    (1-η)^m * cert r m 1 1 1 1 ≤ (p.mse r η 1 + p.mse (-r) (-η) 0)/2 := by
  obtain ⟨w,hw,hs⟩ := schedule hm hN hr he
  have hm' : (39:ℝ) ≤ m := by exact_mod_cast hm
  have h₁ : r < 1 := by
    by_contra! h
    linarith [mul_le_mul_of_nonneg_left (show 1 ≤ r^2 by nlinarith)
      (show (0:ℝ) ≤ m by linarith)]
  have he₁ : 0 ≤ η := by rw [hη]; positivity
  have he₂ : η ≤ 1 := by
    rw [hη]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  simpa only [Plan.mse, mass_init, phi_init] using
    bound_tree p hr h₁ he₁ he₂ (rates hm hr he).2 hw hs (start m N r η) hp

end ThresholdHC.Revisits.Envelope
end
