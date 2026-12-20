import Lebl.BasicAnalysis2.Chapter10.Green
import Lebl.BasicAnalysis2.Chapter09.Circle

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter10
open Set Metric Filter Real Chapter08 Chapter09 Lebl.BasicAnalysis1.Chapter05
open scoped Matrix Topology Classical

def p099_l15 (z : ℂ) := -z.re * (max (1-‖z‖^2) 0)^2
abbrev DiscPolynomial := p099_l15 -- 99:14-23 Truncate the squared polynomial at the circle.

lemma translateRight (z : ℂ) :
    Tendsto (fun t : ℝ => z + (t:ℂ)) (𝓝[>] 0) (𝓝 z) := by
  simpa using (show ContinuousWithinAt (fun t : ℝ => z + (t:ℂ)) (Ioi 0) 0 by fun_prop).tendsto

theorem example_10_1_16 :
    Continuous DiscPolynomial ∧ RelativeSupport univ DiscPolynomial = closedBall 0 1 ∧
    CompactIn univ DiscPolynomial ∧ (∀ z : ℂ, z.re = 0 ∨ ‖z‖ = 1 → DiscPolynomial z = 0) := by
  have e : Function.support DiscPolynomial = ball 0 1 ∩ {z : ℂ | z.re ≠ 0} := by
    ext z
    rw [Function.mem_support,mem_inter_iff,mem_ball,dist_zero_right]
    by_cases h : ‖z‖ < 1
    · have p : 0 < 1-‖z‖^2 := by nlinarith [norm_nonneg z]
      simp [DiscPolynomial,p099_l15,h,max_eq_left p.le,p.ne']
    have p : 1-‖z‖^2 ≤ 0 := by nlinarith [norm_nonneg z]
    simp [DiscPolynomial,p099_l15,h,max_eq_right p]
  have d : Dense {z : ℂ | z.re ≠ 0} := by
    intro z
    by_cases h : z.re = 0
    · apply mem_closure_of_tendsto (translateRight z)
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp [h,(show 0 < t from ht).ne']
    exact subset_closure h
  have s : RelativeSupport univ DiscPolynomial = closedBall 0 1 := by
    simp only [RelativeSupport,p099_l05,univ_inter,e]
    rw [← closure_ball 0 one_ne_zero]
    exact Subset.antisymm (closure_mono inter_subset_left)
      (closure_minimal (d.open_subset_closure_inter isOpen_ball) isClosed_closure)
  refine ⟨by unfold DiscPolynomial p099_l15; fun_prop,s,by
    rw [CompactIn,p099_l13,s]; exact isCompact_closedBall _ _,?_⟩
  intro z l; rcases l with h|h <;> simp [DiscPolynomial,p099_l15,h]
abbrev ClosedDiscSupport := example_10_1_16 -- 99:14-39 The zero axis and rim are retained by closure; the support is compact.

def p099_l44 (z : ℂ) := max (1/2-‖z‖) 0
abbrev HalfCone := p099_l44 -- 99:42-100:4 Cut the cone off at radius one half.
def p100_l05 (z : ℂ) := max z.re 0
abbrev RightRamp := p100_l05 -- 100:5-11 Keep only the positive horizontal coordinate.
abbrev unitDisc := ball (0:ℂ) 1
theorem example_10_1_17 :
    ContinuousOn HalfCone unitDisc ∧ RelativeSupport unitDisc HalfCone = closedBall 0 (1/2) ∧
    CompactIn unitDisc HalfCone ∧ ContinuousOn RightRamp unitDisc ∧
    RelativeSupport unitDisc RightRamp = unitDisc ∩ {z : ℂ | 0 ≤ z.re} ∧
    ¬CompactIn unitDisc RightRamp := by
  have a : Function.support HalfCone = ball 0 (1/2) := by
    ext z; rw [Function.mem_support,mem_ball,dist_zero_right]
    rcases lt_or_ge ‖z‖ (1/2) with h|h
    · simp [HalfCone,p099_l44,max_eq_left (sub_nonneg.mpr h.le),h,(sub_pos.mpr h).ne']
    simp [HalfCone,p099_l44,max_eq_right (sub_nonpos.mpr h),h.not_gt]
  have k : RelativeSupport unitDisc HalfCone = closedBall 0 (1/2) := by
    rw [RelativeSupport,p099_l05,a,inter_eq_self_of_subset_right (ball_subset_ball (by norm_num)),
      closure_ball _ (by norm_num),inter_eq_self_of_subset_right (closedBall_subset_ball (by norm_num))]
  have b : Function.support RightRamp = {z : ℂ | 0 < z.re} := by
    ext z; rw [Function.mem_support]
    rcases lt_or_ge 0 z.re with h|h
    · simp [RightRamp,p100_l05,max_eq_left h.le,h,h.ne']
    simp [RightRamp,p100_l05,max_eq_right h,h.not_gt]
  have e : RelativeSupport unitDisc RightRamp = unitDisc ∩ {z : ℂ | 0 ≤ z.re} := by
    rw [RelativeSupport,p099_l05,b]
    refine inter_subset_inter_right _ (closure_minimal (fun (z : ℂ) hz => show 0 ≤ z.re from le_of_lt hz.2)
      (isClosed_le continuous_const Complex.continuous_re)) |>.antisymm ?_
    intro z hz
    refine ⟨hz.1,isOpen_ball.inter_closure ⟨hz.1,mem_closure_of_tendsto (translateRight z) ?_⟩⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    simpa using add_pos_of_nonneg_of_pos hz.2 (show 0 < t from ht)
  refine ⟨by unfold HalfCone p099_l44; fun_prop,k,by
    rw [CompactIn,p099_l13,k]; exact isCompact_closedBall _ _,by
    unfold RightRamp p100_l05; fun_prop,e,?_⟩
  rw [CompactIn,p099_l13,e]
  intro c
  have l : (1:ℂ) ∈ closure (unitDisc ∩ {z : ℂ | 0 ≤ z.re}) := by
    have h : (1:ℂ) ∈ closure unitDisc := by
      rw [unitDisc,closure_ball _ one_ne_zero]; simp
    have v : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    exact closure_mono (inter_subset_inter Subset.rfl (fun (z : ℂ) h => show 0 ≤ z.re from le_of_lt h))
      (v.closure_inter ⟨h,by simp⟩)
  have n := (c.isClosed.closure_eq ▸ l : (1:ℂ) ∈ unitDisc ∩ {z : ℂ | 0 ≤ z.re}).1
  simpa [unitDisc] using n
abbrev RelativeDiscSupports := example_10_1_17 -- 99:42-100:17 The cone has compact support but the half-disc ramp accumulates at the omitted rim.

def p100_l23 (z : ℂ) := sin (1/(1-‖z‖^2))
abbrev Ripple := p100_l23 -- 100:23-25 The phase grows without bound near the unit circle.
theorem p100_l26 : ContinuousOn Ripple unitDisc := by
  unfold Ripple p100_l23
  apply continuous_sin.comp_continuousOn
  refine continuousOn_const.div (by fun_prop) fun x hx => ?_
  rw [unitDisc,mem_ball,dist_zero_right] at hx
  nlinarith [norm_nonneg x]
abbrev RippleContinuous := p100_l26 -- 100:23-26 The phase denominator is positive on the open disc.

def p133_l09 (p : E 2) (r t : ℝ) := p + r • circle t
abbrev DiscPath := p133_l09 -- 133:8-11 Translate and dilate a single counterclockwise turn.
def disc (p : Plane) (r : ℝ) := {x : Plane | (x 0-p 0)^2 + (x 1-p 1)^2 < r^2}
lemma discStrip (p : Plane) {r : ℝ} (h : 0 < r) : TypeI (disc p r) := by
  refine ⟨p 0-r,p 0+r,fun x => p 1-sqrt (r^2-(x-p 0)^2),
    fun x => p 1+sqrt (r^2-(x-p 0)^2),by linarith,by fun_prop,by fun_prop,?_⟩
  ext x
  simp only [disc,Strip,p126_l09,mem_setOf_eq,mem_Ioo]
  constructor
  · intro u
    have d : 0 ≤ r^2-(x 0-p 0)^2 := by nlinarith [sq_nonneg (x 1-p 1)]
    have e := sq_sqrt d
    have k := sqrt_nonneg (r^2-(x 0-p 0)^2)
    constructor
    · constructor <;> nlinarith [sq_nonneg (x 1-p 1)]
    constructor <;> nlinarith
  rintro ⟨⟨l,u⟩,a,b⟩
  have d : 0 ≤ r^2-(x 0-p 0)^2 := by nlinarith [mul_pos (sub_pos.mpr l) (sub_pos.mpr u)]
  nlinarith [sq_sqrt d,mul_pos (sub_pos.mpr a) (sub_pos.mpr b)]

lemma discDeriv (p : E 2) (r t : ℝ) :
    HasDerivAt (DiscPath p r) (r • tangent t) t :=
  ((circleD t).const_smul r).const_add p

theorem exercise_10_6_1 (p : E 2) {r : ℝ} (h : 0 < r) :
    TypeIII (disc (xy p) r) ∧
    ∀ t : ℝ, ∀ᶠ ε in 𝓝[>] (0:ℝ),
      xy (DiscPath p r t) + ε • LeftNormal (xy (deriv (DiscPath p r) t)) ∈ disc (xy p) r := by
  refine ⟨⟨discStrip _ h,?_⟩,fun t => ?_⟩
  · have m : (fun x : Plane => ![x 1,x 0]) ⁻¹' disc (xy p) r = disc ![p 1,p 0] r := by
      ext x; simp [disc,xy,add_comm]
    rw [TypeII,p129_l49,m]
    exact discStrip _ h
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε he
  rw [(discDeriv p r t).deriv]
  simp [disc,xy,DiscPath,p133_l09,circle,LeftNormal,p128_l25,tangent,plane]
  have k : (1-ε)^2*r^2 < r^2 := by
    nlinarith [mul_pos (sq_pos_of_pos h) (mul_pos he.1 (show 0 < 2-ε by linarith [he.2]))]
  change (p 0 + r*cos t + -(ε * (r*cos t)) - p 0)^2 + (p 1 + r*sin t + -(ε * (r*sin t)) - p 1)^2 < r^2
  linear_combination k + ((1-ε)^2*r^2)*(sin_sq_add_cos_sq t)
abbrev DiscAndLeftNormal := @exercise_10_6_1 -- 133:8-12 Both graph representations exist and every small left-normal offset of the standard circle lies inside.

lemma circleWork (p : E 2) (r : ℝ) (ω : Form 2) (f : ℝ → ℝ) (c : Continuous f)
    (e : ∀ t, pairing ω (DiscPath p r t) (r • tangent t) = f t) :
    Work ω (DiscPath p r) 0 (2*π) = ∫ t in 0..2*π, f t := by
  have d : Velocity (DiscPath p r) (fun t => r • tangent t) 0 (2*π) :=
    ⟨fun t _ => (discDeriv p r t).hasDerivWithinAt,by apply continuousCoords.mpr; exact (by intro i; fin_cases i <;> simp [tangent,plane] <;> fun_prop)⟩
  have b := (Chapter09.p077_l53 (L := pairing ω) two_pi_pos.le d
    (c.continuousOn.congr (fun t _ => e t))).2
  simp_rw [e] at b
  exact b.trans (continuousBridge two_pi_pos.le c.continuousOn)

theorem exercise_10_6_4_a (p : E 2) {r : ℝ} (_h : 0 < r) :
    Work (fun x => ![-x 1,0]) (DiscPath p r) 0 (2*π) = π*r^2 := by
  rw [circleWork p r _ (fun t => (p 1*r)*sin t + r^2*sin t^2) (by fun_prop) (by
    intro t; simp [pairing,Fin.sum_univ_two,DiscPath,p133_l09,circle,tangent,plane]; ring)]
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous (fun t => (p 1*r)*sin t)).intervalIntegrable _ _)
    ((by fun_prop : Continuous (fun t => r^2*sin t^2)).intervalIntegrable _ _)]
  simp [intervalIntegral.integral_const_mul,integral_sin,integral_sin_sq]; ring
abbrev DiscNegativeYdx := @exercise_10_6_4_a -- 133:22-26 The constant offset integrates away and the squared sine contributes the area.

theorem exercise_10_6_4_b (p : E 2) {r : ℝ} (_h : 0 < r) :
    Work (fun x => ![0,x 0]) (DiscPath p r) 0 (2*π) = π*r^2 := by
  rw [circleWork p r _ (fun t => (p 0*r)*cos t + r^2*cos t^2) (by fun_prop) (by
    intro t; simp [pairing,Fin.sum_univ_two,DiscPath,p133_l09,circle,tangent,plane]; ring)]
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous (fun t => (p 0*r)*cos t)).intervalIntegrable _ _)
    ((by fun_prop : Continuous (fun t => r^2*cos t^2)).intervalIntegrable _ _)]
  simp [intervalIntegral.integral_const_mul,integral_cos,integral_cos_sq]; ring
abbrev DiscXdy := @exercise_10_6_4_b -- 133:27-30 The squared cosine has the same full-turn integral.

theorem exercise_10_6_4_c (p : E 2) {r : ℝ} (_h : 0 < r) :
    Work (fun x => ![-x 1/2,x 0/2]) (DiscPath p r) 0 (2*π) = π*r^2 := by
  rw [circleWork p r _ (fun t => (p 1*r/2)*sin t + (p 0*r/2)*cos t + r^2/2)
    (by fun_prop) (by
      intro t; simp [pairing,Fin.sum_univ_two,DiscPath,p133_l09,circle,tangent,plane]
      linear_combination (r^2/2)*(sin_sq_add_cos_sq t))]
  have a : Continuous (fun t => (p 1*r/2)*sin t) := by fun_prop
  have b : Continuous (fun t => (p 0*r/2)*cos t) := by fun_prop
  have ab := a.add b
  simp only [Pi.add_def] at ab
  rw [intervalIntegral.integral_add (ab.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
    intervalIntegral.integral_add (a.intervalIntegrable _ _) (b.intervalIntegrable _ _)]
  simp [intervalIntegral.integral_const_mul,integral_sin,integral_cos,smul_eq_mul]; ring
abbrev DiscSymmetricArea := @exercise_10_6_4_c -- 133:31-36 The balanced form has constant radial contribution and two zero-mean terms.

end Lebl.BasicAnalysis2.Chapter10
