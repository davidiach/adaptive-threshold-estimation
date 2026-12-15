import ThresholdHC.SharpConstants.FiveRootSecants
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# A two-dimensional fixed point test

All numbers here use the scale of FiveRootIntervals. Each coordinate map
is tested for a center displacement at most half the square's radius and
for absolute secant coefficients at most one eighth. Thus the whole map
is a contraction of the closed square in the maximum norm.
-/
noncomputable section
namespace ThresholdHC.SharpConstants.Five.Fixed.Enclosure

def radius : ℝ := 10^11 / (scale:ℝ)
theorem radius_pos : 0 < radius := by norm_num [radius,scale]

def X₀ : ℤ := 54804287030084340042 * 10^6
def Y₀ : ℤ := 2580615175504384315 * 10^6
def val (k : ℤ) := (k:ℝ) / scale
def origin : Point := (val X₀,val Y₀)
def square := Metric.closedBall origin radius

theorem mem_square {x : Point} :
    x ∈ square ↔ |x.1-val X₀| ≤ radius ∧ |x.2-val Y₀| ≤ radius := by
  simp only [square,Metric.mem_closedBall,Prod.dist_eq,Real.dist_eq,origin,max_le_iff]

private theorem at_point (k : ℤ) : (Box.mk k k).Holds (val k) := by
  simp only [Box.Holds,val,div_mul_cancel₀ _ scale_pos.ne',le_refl,and_self]

private theorem coordinate {x : ℝ} {k : ℤ} (h : |x - val k| ≤ radius) :
    (Box.mk (k-10^11) (k+10^11)).Holds x := by
  have hh := mul_le_mul_of_nonneg_right h scale_pos.le
  rw [←abs_of_pos scale_pos] at hh
  rw [←abs_mul,sub_mul,abs_of_pos scale_pos,radius,val,div_mul_cancel₀ _ scale_pos.ne',
    div_mul_cancel₀ _ scale_pos.ne',abs_le] at hh
  simp only [Box.Holds,Int.cast_add,Int.cast_sub,Int.cast_pow,Int.cast_ofNat]
  constructor <;> linarith

def X : Packet origin square where
  f x := x.1
  v := ⟨X₀-10^11,X₀+10^11⟩
  center := ⟨X₀,X₀⟩
  dx := Box.int 1
  dy := Box.int 0
  ok := true
  sound _ := by
    refine ⟨at_point X₀,fun _ hx => coordinate (mem_square.mp hx).1,
      fun _ _ _ _ => ⟨_,_,Box.Holds.int 1,Box.Holds.int 0,?_⟩⟩
    simp

def Y : Packet origin square where
  f x := x.2
  v := ⟨Y₀-10^11,Y₀+10^11⟩
  center := ⟨Y₀,Y₀⟩
  dx := Box.int 0
  dy := Box.int 1
  ok := true
  sound _ := by
    refine ⟨at_point Y₀,fun _ hx => coordinate (mem_square.mp hx).2,
      fun _ _ _ _ => ⟨_,_,Box.Holds.int 0,Box.Holds.int 1,?_⟩⟩
    simp

def eighth (i : Box) : Bool := decide (-scale ≤ 8*i.lo ∧ 8*i.hi ≤ scale)

def check (A : Packet origin square) (k : ℤ) : Bool :=
  A.ok && eighth A.dx && eighth A.dy &&
    decide (k-5*10^10 ≤ A.center.lo ∧ A.center.hi ≤ k+5*10^10)

private theorem abs_eighth {a : ℝ} {i : Box} (h : eighth i = true) (ha : i.Holds a) :
    |a| ≤ 1/8 := by
  obtain ⟨h₁,h₂⟩ := of_decide_eq_true h
  have hl : -(scale:ℝ) ≤ 8*i.lo := by exact_mod_cast h₁
  have hu : 8*(i.hi:ℝ) ≤ scale := by exact_mod_cast h₂
  rw [abs_le]
  constructor <;> apply (mul_le_mul_iff_left₀ scale_pos).mp <;> linarith only [hl,hu,ha.1,ha.2]

private theorem checked {A : Packet origin square} {k : ℤ} (h : check A k = true) :
    |A.f origin-val k| ≤ radius / 2 ∧
    ∀ x ∈ square, ∀ y ∈ square, |A.f x-A.f y| ≤ (1/4) * dist x y := by
  simp only [check,Bool.and_eq_true_iff,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hok,hdx⟩,hdy⟩,hl,hu⟩ := h
  obtain ⟨hc,_,hs⟩ := A.sound hok
  constructor
  · have hl' : (k:ℝ)-5*10^10 ≤ A.center.lo := by exact_mod_cast hl
    have hu' : (A.center.hi:ℝ) ≤ k+5*10^10 := by exact_mod_cast hu
    rw [abs_le]
    constructor <;> apply (mul_le_mul_iff_left₀ scale_pos).mp <;>
      rw [sub_mul, val,div_mul_cancel₀ _ scale_pos.ne'] <;>
      have hr : radius * (scale:ℝ) = 10^11 := div_mul_cancel₀ _ scale_pos.ne'
    all_goals linarith only [hl',hu',hc.1,hc.2,hr]
  · intro x hx y hy
    obtain ⟨a,b,ha,hb,e⟩ := hs x hx y hy
    have ha' := abs_eighth hdx ha
    have hb' := abs_eighth hdy hb
    rw [e]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,Prod.dist_eq,Real.dist_eq,Real.dist_eq]
    exact (add_le_add (mul_le_mul ha' (le_max_left _ _) (abs_nonneg _) (by norm_num))
      (mul_le_mul hb' (le_max_right _ _) (abs_nonneg _) (by norm_num))).trans_eq (by ring)

theorem fixed_square {A B : Packet origin square}
    (hA : check A X₀ = true) (hB : check B Y₀ = true) :
    ∃ x ∈ square, A.f x = x.1 ∧ B.f x = x.2 := by
  let F : Point → Point := fun x => (A.f x,B.f x)
  obtain ⟨ha,la⟩ := checked hA
  obtain ⟨hb,lb⟩ := checked hB
  have h₀ : origin ∈ square := Metric.mem_closedBall_self radius_pos.le
  have h : dist (F origin) origin ≤ radius/2 := by
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
    exact max_le ha hb
  have hm (x : Point) (hx : x ∈ square) (y : Point) (hy : y ∈ square) :
      dist (F x) (F y) ≤ (1/4) * dist x y := by
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
    exact max_le (la x hx y hy) (lb x hx y hy)
  have hmaps : Set.MapsTo F square square := by
    intro x hx
    apply Metric.mem_closedBall.mpr
    have he : dist x origin ≤ radius := Metric.mem_closedBall.mp hx
    linarith only [h,hm x hx origin h₀,he,dist_triangle (F x) (F origin) origin,radius_pos]
  have hcon : ContractingWith (1/4 : NNReal) (hmaps.restrict F square square) := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    change dist (F x.val) (F y.val) ≤ (↑(1/4 : NNReal) : ℝ) * dist x.val y.val
    simpa using hm x.val x.property y.val y.property
  obtain ⟨x,hx,e,_⟩ := ContractingWith.exists_fixedPoint'
    Metric.isClosed_closedBall.isComplete hmaps hcon h₀ (edist_ne_top _ _)
  exact ⟨x,hx,congrArg Prod.fst e,congrArg Prod.snd e⟩

end ThresholdHC.SharpConstants.Five.Fixed.Enclosure
end
