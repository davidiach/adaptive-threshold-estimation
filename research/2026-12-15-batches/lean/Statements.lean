import ThresholdHC.Batches.Allocation
import ThresholdHC.Batches.BatchedRisk
import ThresholdHC.Batches.Collision
import ThresholdHC.Batches.Posterior
import ThresholdHC.Batches.Scale

/-! Restatements of key inputs to the two written proofs. -/
set_option autoImplicit false
open Finset ThresholdHC.Batches

variable {ι κ : Type*}

example {x y p q D : ℝ} (hx : |x| ≤ y) (hy : y ≤ 1/2)
    (k l : ℕ) (hn : ((k:ℝ)+l)*y^2 ≤ 1/2) (hp : 0 < p) (hq : 0 ≤ q)
    (hD : p/2 * (like y k l + like (-y) k l) ≤ D) :
    q * like x k l / D ≤ 4*q/p :=
  posterior_le hx hy k l hn hp hq hD

example {R j : ℕ} {u : ℝ} (hu : 0 < u) (hj : j < R) :
    ((2:ℝ)^(R-1-j))^2 * Scale.t R u (j+1)^2 ≤ 4*u^(2^R : ℕ)*Scale.t R u j :=
  Scale.t_step hu hj

example {R j : ℕ} {u : ℝ} (hu : 0 < u) (hj : j < R) :
    2^(R-1-j)*Scale.δ R u*Scale.n R u (j+1)*(2^(R-j)*Scale.v R u j) = 2/u :=
  Scale.n_step hu hj

example (s : Finset ι) (q : ι → ℝ) (H : ι → Finset κ) (n : ι → ℕ → κ → ℕ)
    (t : ℕ → ℝ) {R : ℕ} {B δ L : ℝ}
    (hB : 0 < B) (hd : 0 < δ) (hL : 0 ≤ L)
    (ht : ∀ j ≤ R, 0 < t j) (hend : t R = δ)
    (hmono : ∀ j < R, t (j+1) ≤ t j)
    (hscale : ∀ j < R, ((2:ℝ)^(R-1-j))^2 * (t (j+1))^2 ≤ 4*L*t j)
    (hq : ∀ i ∈ s, 0 ≤ q i) (h0 : ∀ i ∈ s, ∀ k ∈ H i, n i 0 k = 0)
    (hexp : ∀ j < R, (∑ i ∈ s, q i * lightExposure (H i) (n i) t j) ≤
      (4*B*δ/t j)*2^(R-1-j))
    (p r : ι → ℝ) (hd' : δ ≤ 1) (h1 : ∑ i ∈ s, q i = 1)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hr : ∀ i ∈ s, 0 ≤ r i)
    (hp1 : ∑ i ∈ s, q i * p i = 1) (hr1 : ∑ i ∈ s, q i * r i = 1)
    (hprod : ∀ i ∈ s, p i * r i = (1-δ^2/4)^(∑ k ∈ H i, n i R k))
    (hbudget : 32*B*δ*L ≤ 1/8) (z : ι → ℝ) {a b : ℝ} (hab : b ≤ a) :
    (7/8*(a-b)/2)^2 ≤
      ((∑ i ∈ s, q i * p i * (z i-a)^2) + (∑ i ∈ s, q i * r i * (z i-b)^2))/2 :=
  batched_mse s q H n t hB hd hL ht hend hmono hscale hq h0 hexp
    p r hd' h1 hp hr hp1 hr1 hprod hbudget z hab

example (B : Bucket ι) (F : ι → ℝ) :
    ∑ i ∈ B.s, B.prob i * B.output F i = B.total F := B.unbiased F

example [DecidableEq ι] (B : Bucket ι) (F : ι → ℝ) :
    B.variance F ≤ 2 * ∑ i ∈ B.s, ∑ j ∈ B.s.erase i,
      B.w i * B.w j * F i ^ 2 * B.g j / B.g i := B.variance_le F

example {x S H M s A n K : ℝ} (hx : 0 ≤ x) (hxs : x ≤ S)
    (hH : 0 ≤ H) (hS : 0 < S) (hM : 0 < M) (hs : 0 < s) (hA : 0 < A)
    (hn : 0 < n) (hK : 0 < K) (ha : A * (S/(M*s)) ≤ K*n*(H+S/(M*s))) :
    (S-x)/K ≤ n*M*s/A*(H+(S-x)/(M*s)) :=
  self_exclusion hx hxs hH hS hM hs hA hn hK ha

example (L : Finset ι) (n c : ι → ℝ) {A : ℝ} (hA : 0 < A)
    (hn : ∀ i ∈ L, 0 < n i) (hc : ∀ i ∈ L, 0 < c i) :
    (∑ i ∈ L, (bucketCount A (n i) (c i) (∑ j ∈ L, c j) : ℝ) * n i) ≤
      A + ∑ i ∈ L, n i := allocation_cost L n c hA hn hc
