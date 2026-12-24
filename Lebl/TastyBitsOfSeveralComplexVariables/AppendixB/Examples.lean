import Lebl.TastyBitsOfSeveralComplexVariables.AppendixB.Stability
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Topology.ContinuousMap.Weierstrass

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.AppendixB
open Set Function Complex Filter Metric Bornology
open scoped Topology ComplexConjugate Polynomial ContDiff
variable {U W : Set ℂ} {f : ℂ → ℂ} {a : ℂ}

theorem p212_l49 (h : Essential U f a) (w : W ∈ 𝓝 a) (s : W ⊆ U) :
    Dense (f '' (W \ {a})) := by
  intro y
  rw [Metric.mem_closure_iff]
  intro ε p
  by_contra m
  let G (z : ℂ) := (f z - y)⁻¹
  have b (z) (hz : z ∈ W \ {a}) : ε ≤ ‖f z-y‖ :=
    le_of_not_gt fun t => m ⟨_,mem_image_of_mem f hz,by rw [dist_comm,dist_eq_norm_sub]; exact t⟩
  have l : ∀ᶠ z in 𝓝[≠] a, z ∈ W \ {a} :=
    (eventually_mem_set.mpr (mem_nhdsWithin_of_mem_nhds w)).and eventually_mem_nhdsWithin
  have n (z) (hz : z ∈ W \ {a}) := norm_pos_iff.mp (p.trans_le (b z hz))
  have d : ∀ᶠ z in 𝓝[≠] a, DifferentiableAt ℂ G z :=
    ((punctured h.1).and l).mono fun z hz => (hz.1.sub_const y).inv (n z hz.2)
  have g : Tendsto G (𝓝[≠] a) (𝓝 (limUnder (𝓝[≠] a) G)) := by
    refine tendsto_limUnder_of_differentiable_on_punctured_nhds_of_bounded_under d
      ⟨ε⁻¹ + ‖G a‖,eventually_map.mpr (l.mono fun z hz => norm_sub_le_of_le ?_ le_rfl)⟩
    unfold G; rw [norm_inv]
    exact inv_anti₀ p (b z hz)
  by_cases e : limUnder (𝓝[≠] a) G = 0
  · rw [e] at g
    have t : Tendsto G (𝓝[≠] a) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨g,l.mono fun z hz => inv_ne_zero (n z hz)⟩
    exact h.2.2 (by simpa [Pole,p210_l13,comp_def,G] using
      (tendsto_add_const_cobounded y).comp (tendsto_inv₀_nhdsNE_zero.comp t))
  exact h.2.1 (extend_limit h.1 (v := (limUnder (𝓝[≠] a) G)⁻¹ + y)
    (by simpa [G] using (g.inv₀ e).add_const y))
abbrev CasoratiWeierstrass := @p212_l49

theorem p212_l60 : Essential univ (fun z => exp (z⁻¹)) 0 ∧ ∀ z : ℂ, exp (z⁻¹) ≠ 0 := by
  have t (c : ℂ) (n : ‖c‖ = 1) :
      Tendsto (fun x : ℝ => ((x:ℂ)*c)⁻¹) atTop (𝓝[≠] 0) := by
    apply tendsto_inv₀_cobounded'.comp
    rw [← tendsto_norm_atTop_iff_cobounded]
    simpa [norm_mul,n] using tendsto_abs_atTop_atTop
  have plus : Tendsto (fun x : ℝ => ‖exp ((((x:ℂ)*1)⁻¹)⁻¹)‖) atTop atTop := by
    simpa [Complex.norm_exp] using Real.tendsto_exp_atTop
  refine ⟨⟨⟨isOpen_univ,mem_univ _,(differentiableOn_id.inv fun _ h => h.2).cexp⟩,
    ?_,?_⟩,fun z => exp_ne_zero _⟩
  · rintro ⟨g,d,q⟩
    have l := ((d.differentiableAt (univ_mem (f := 𝓝 (0:ℂ)))).continuousAt.tendsto.comp
      ((t 1 norm_one).mono_right nhdsWithin_le_nhds)).norm
    obtain ⟨x,v,h,b⟩ := (((t 1 norm_one).eventually eventually_mem_nhdsWithin).and
      ((l.eventually (gt_mem_nhds (lt_add_one _))).and
        (plus.eventually (eventually_ge_atTop (‖g 0‖+1))))).exists
    change ‖g (((x:ℂ)*1)⁻¹)‖ < _ at h
    rw [q ⟨mem_univ _,v⟩] at h
    exact h.not_ge b
  intro p
  have q := (p210_l16.mp p).comp (t I norm_I)
  obtain ⟨x,v⟩ := (q.eventually (eventually_gt_atTop 1)).exists
  simp [comp_def,Complex.norm_exp] at v
abbrev ExponentialEssentialOmitsZero := p212_l60

theorem theorem_B_29 (P : ℂ[X]) (n : P ≠ 0) : P.roots.card = P.natDegree :=
  (IsAlgClosed.splits P).natDegree_eq_card_roots.symm
abbrev PolynomialRootCount := theorem_B_29

theorem p213_l11 (P : ℂ[X]) (n : 0 < P.degree) :
    Tendsto P.eval (cobounded ℂ) (cobounded ℂ) :=
  tendsto_norm_atTop_iff_cobounded.mp (P.tendsto_norm_atTop n tendsto_norm_cobounded_atTop)
abbrev PolynomialPoleAtInfinity := p213_l11

abbrev p213_l29 := exists_polynomial_near_of_continuousOn
abbrev IntervalPolynomialApproximation := p213_l29
def p213_l31 (U : Set ℂ) := MapsTo conj U U
abbrev SymmetricDomain := p213_l31
def p213_l33 (U : Set ℂ) := {z ∈ U | 0 < z.im}
abbrev Upper := p213_l33
def p213_l34 (U : Set ℂ) := {z ∈ U | z.im = 0}
abbrev Axis := p213_l34
def p213_l35 (U : Set ℂ) := {z ∈ U | z.im < 0}
abbrev Lower := p213_l35

theorem p213_l32 (U : Set ℂ) : U = Upper U ∪ Axis U ∪ Lower U := by
  ext z
  simp only [Upper,Axis,Lower,p213_l33,p213_l34,p213_l35,mem_union,mem_setOf_eq]
  rcases lt_trichotomy z.im 0 with t|t|t <;> tauto
abbrev SplitAtRealAxis := p213_l32

def p213_l40 (f : ℂ → ℂ) (z : ℂ) := if z.im < 0 then conj (f (conj z)) else f z
abbrev SchwarzExtension := p213_l40
def p214_l06 (u : ℂ → ℝ) (z : ℂ) := if z.im < 0 then -u (conj z) else u z
abbrev OddExtension := p214_l06

theorem theorem_B_32_off_axis (o : IsOpen U) (s : SymmetricDomain U)
    (d : DifferentiableOn ℂ f (Upper U)) :
    DifferentiableOn ℂ (SchwarzExtension f) (U \ Axis U) := by
  have v : IsOpen (Upper U) := o.inter (isOpen_lt continuous_const continuous_im)
  intro z hz
  have n : z.im ≠ 0 := fun t => hz.2 ⟨hz.1,t⟩
  rcases n.lt_or_gt with l|l
  · have m : conj z ∈ Upper U := ⟨s hz.1,by simp [l]⟩
    have h : DifferentiableAt ℂ (conj ∘ f ∘ conj) z := by
      simpa using (d.differentiableAt (v.mem_nhds m)).hasDerivAt.conj_conj.differentiableAt
    refine (h.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [continuous_im.continuousAt.eventually (gt_mem_nhds l)] with w hw using if_pos hw
  refine ((d.differentiableAt (v.mem_nhds ⟨hz.1,l⟩)).congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [continuous_im.continuousAt.eventually (lt_mem_nhds l)] with w hw
  exact if_neg (not_lt.mpr hw.le)
abbrev ReflectedAwayFromAxis := @theorem_B_32_off_axis

local notation "𝔻" => ball (0:ℂ) 1

-- Compress just the real coordinate, preserving the differential at zero.
theorem p214_l26 :
    ∃ g : ℂ → ℂ, ContDiff ℝ ∞ g ∧ InjOn g 𝔻 ∧ g 0 = 0 ∧ HasDerivAt g 1 0 ∧
      ¬ ball (g 0) (‖deriv g 0‖/4) ⊆ g '' 𝔻 := by
  let A (x : ℝ) := Real.arctan (16*x) / 16
  let g (z : ℂ) := (A z.re : ℂ) + I * z.im
  have smooth : ContDiff ℝ ∞ A := by
    have m : ContDiff ℝ ∞ (fun x : ℝ => 16*x) := by fun_prop
    exact m.arctan.div_const _
  have r (z : ℂ) : (g z).re = A z.re := by simp [g]
  have i (z : ℂ) : (g z).im = z.im := by simp [g]
  have e : g 0 = 0 := by simp [g,A]
  have h : HasDerivAt A 1 0 := by
    simpa [A] using (((hasDerivAt_id' (0:ℝ)).const_mul 16).arctan.div_const 16)
  have l := (ofRealCLM.hasFDerivAt.comp (0:ℂ)
    (h.comp_hasFDerivAt (0:ℂ) reCLM.hasFDerivAt)).add
      ((ofRealCLM.hasFDerivAt.comp (0:ℂ) imCLM.hasFDerivAt).const_smul I)
  have dg : HasFDerivAt g (1 : ℂ →L[ℝ] ℂ) 0 := by
    convert! l using 1
    ext v <;> simp [ContinuousLinearMap.comp_apply,mul_comm I]
  have D : HasDerivAt g 1 0 := by
    apply hasDerivAt_iff_hasFDerivAt.mpr
    exact hasFDerivAt_of_restrictScalars ℝ dg (by ext v <;> simp)
  refine ⟨g,?_,fun x _ y _ eq => ?_,e,D,fun s => ?_⟩
  · exact (ofRealCLM.contDiff.comp (smooth.comp reCLM.contDiff)).add
      ((ofRealCLM.contDiff.comp imCLM.contDiff).const_smul I)
  · have q := congrArg re eq
    rw [r,r] at q
    simp [A,Real.arctan_inj] at q
    exact Complex.ext q (by simpa only [i] using congrArg im eq)
  obtain ⟨z,_,hz⟩ := s (show ((1/8:ℝ):ℂ) ∈ ball (g 0) (‖deriv g 0‖/4) by
    rw [e,D.deriv,mem_ball_zero_iff,norm_one,norm_real,Real.norm_eq_abs]; norm_num)
  have b := congrArg re hz
  rw [r,ofReal_re] at b
  unfold A at b
  linarith [Real.arctan_lt_pi_div_two (16*z.re),Real.pi_lt_four]
abbrev SmoothQuarterCounterexample := p214_l26

def koebe (z : ℂ) := z / (1-z)^2

theorem theorem_B_35_sharp :
    DifferentiableOn ℂ koebe 𝔻 ∧ InjOn koebe 𝔻 ∧ koebe 0 = 0 ∧ deriv koebe 0 = 1 ∧
    ∀ c : ℝ, 1/4 < c → ¬ ball (koebe 0) (c * ‖deriv koebe 0‖) ⊆ koebe '' 𝔻 := by
  have n (z) (hz : z ∈ 𝔻) : 1-z ≠ 0 := sub_ne_zero.mpr fun h =>
    (by simpa [← h] using mem_ball_zero_iff.mp hz)
  have d : deriv koebe 0 = 1 := by
    have h := (hasDerivAt_id' (0:ℂ)).div (((hasDerivAt_id' (0:ℂ)).const_sub 1).pow 2)
      (by norm_num)
    simpa [koebe] using! h.deriv
  have e : koebe 0 = 0 := by simp [koebe]
  refine ⟨differentiableOn_id.div (by fun_prop) (fun z hz => pow_ne_zero _ (n z hz)),
    fun x hx y hy eq => ?_,e,d,fun c hc t => ?_⟩
  · have h := (div_eq_div_iff (pow_ne_zero 2 (n x hx)) (pow_ne_zero 2 (n y hy))).mp eq
    have u : (x-y)*(1-x*y) = 0 := by linear_combination h
    have m : ‖x*y‖ < 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (mem_ball_zero_iff.mp hy).le).trans_lt
        (mem_ball_zero_iff.mp hx)
    exact sub_eq_zero.mp ((mul_eq_zero.mp u).resolve_right fun l => by
      rw [← sub_eq_zero.mp l,norm_one] at m; exact lt_irrefl _ m)
  obtain ⟨x,hx,h⟩ := t (show (-1/4:ℂ) ∈ ball (koebe 0) (c * ‖deriv koebe 0‖) by
    rw [e,d,norm_one,mul_one,mem_ball_zero_iff,norm_div,norm_neg,norm_one]
    norm_num; exact hc)
  have j := (div_eq_iff (pow_ne_zero 2 (n x hx))).mp h
  have u : (x+1)^2 = 0 := by linear_combination 4*j
  have l := eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp u)
  simpa [l] using mem_ball_zero_iff.mp hx
abbrev SharpQuarterExample := theorem_B_35_sharp

namespace Picard

-- A small Bloch estimate. Maximize the product of the derivative and
-- the remaining radius. On a smaller disc Schwarz's lemma then keeps the
-- derivative close to the maximizing value. A value omitted nearby
-- bounds that product by the minimum modulus principle.
private lemma derivativeBound {R : ℝ} (pos : 0 < R)
    (d : DifferentiableOn ℂ f (ball a (2*R)))
    (misses : ∀ z ∈ ball a (2*R), ∃ w, dist (f z) w ≤ 10 ∧ ∀ x ∈ ball a (2*R), f x ≠ w) :
    R * ‖deriv f a‖ ≤ 528 := by
  have dd := d.deriv isOpen_ball
  let q (z : ℂ) := (R - dist z a) * ‖deriv f z‖
  have sub : closedBall a R ⊆ ball a (2*R) := closedBall_subset_ball (by linarith)
  have cq : ContinuousOn q (closedBall a R) :=
    (continuousOn_const.sub (continuous_id.dist continuous_const).continuousOn).mul
      (dd.continuousOn.mono sub).norm
  obtain ⟨b,hb,maximal⟩ := (isCompact_closedBall a R).exists_isMaxOn
    (nonempty_closedBall.mpr pos.le) cq
  have center : R * ‖deriv f a‖ ≤ q b := by
    simpa [q] using maximal (mem_closedBall_self pos.le)
  apply center.trans
  by_contra! big
  let r := R - dist b a
  let M := ‖deriv f b‖
  change 528 < r * M at big
  have hr : 0 < r := by
    by_contra! e
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg e (norm_nonneg _)))
      (lt_trans (by norm_num) big)
  have inner (z) (hz : z ∈ ball b (r/2)) : r/2 ≤ R - dist z a := by
    have h := mem_ball.mp hz
    dsimp [r] at h ⊢
    linarith [dist_triangle z b a]
  have small : ball b (r/2) ⊆ closedBall a R := by
    intro z hz
    exact mem_closedBall.mpr (by linarith [inner z hz])
  have bound : MapsTo (deriv f) (ball b (r/2)) (closedBall (deriv f b) (3*M)) := by
    intro z hz
    have max : (R - dist z a) * ‖deriv f z‖ ≤ r * M := maximal (small hz)
    have less := mul_le_mul_of_nonneg_right (inner z hz) (norm_nonneg (deriv f z))
    have derivBound : ‖deriv f z‖ ≤ 2*M :=
      le_of_mul_le_mul_left (by linarith) hr
    rw [mem_closedBall,dist_eq_norm_sub]
    exact (norm_sub_le _ _).trans (by unfold M at *; linarith)
  have inside : ball b (r/2) ⊆ ball a (2*R) := small.trans sub
  have near : closedBall b (r/12) ⊆ ball b (r/2) := closedBall_subset_ball (by linarith)
  have close (z) (hz : z ∈ closedBall b (r/12)) : ‖deriv f z - deriv f b‖ ≤ M/2 := by
    rw [← dist_eq_norm_sub]
    refine (dist_le_div_mul_dist_of_mapsTo_ball (dd.mono inside) bound (near hz)).trans ?_
    calc
      _ ≤ 3*M / (r/2) * (r/12) := mul_le_mul_of_nonneg_left (mem_closedBall.mp hz)
        (by dsimp [M]; positivity)
      _ = M/2 := by field_simp; ring
  obtain ⟨w,distance,missing⟩ := misses b (sub hb)
  have positive : 0 < r/12 := by positivity
  have far (z) (hz : z ∈ frontier (ball b (r/12))) : 11 < ‖f z - w‖ := by
    rw [frontier_ball _ positive.ne'] at hz
    have rim := mem_sphere.mp hz
    have dh (x) (hx : x ∈ closedBall b (r/12)) :
        HasDerivWithinAt (fun t => f t - t * deriv f b) (deriv f x - deriv f b)
          (closedBall b (r/12)) x := by
      have dx := d.differentiableAt (isOpen_ball.mem_nhds (inside (near hx)))
      simpa using! (dx.hasDerivAt.sub ((hasDerivAt_id' x).mul_const (deriv f b))).hasDerivWithinAt
    have error := (convex_closedBall b (r/12)).norm_image_sub_le_of_norm_hasDerivWithin_le
      dh close (mem_closedBall_self positive.le) (sphere_subset_closedBall hz)
    have linear : ‖(z-b) * deriv f b‖ = r/12 * M := by
      rw [norm_mul,← dist_eq_norm_sub,rim]
    have identity : (z-b) * deriv f b =
        (f z - f b) - ((f z - z * deriv f b) - (f b - b * deriv f b)) := by ring
    rw [identity] at linear
    rw [← dist_eq_norm_sub z b,rim] at error
    rw [dist_eq_norm_sub] at distance
    have tri := norm_sub_le (f z - f b) ((f z - z * deriv f b) - (f b - b * deriv f b))
    have tri' := norm_sub_le (f z - w) (f b - w)
    rw [sub_sub_sub_cancel_right] at tri'
    linarith
  let g (z : ℂ) := (f z - w)⁻¹
  have dg : DifferentiableOn ℂ g (ball a (2*R)) :=
    (d.sub_const w).inv fun x hx => sub_ne_zero.mpr (missing x hx)
  have upper := norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (dg.diffContOnCl_ball (near.trans inside)) (C := (11 : ℝ)⁻¹)
    (fun z hz => by unfold g; rw [norm_inv]; exact inv_anti₀ (by norm_num) (far z hz).le)
    (subset_closure (mem_ball_self positive))
  unfold g at upper
  rw [norm_inv,inv_le_inv₀ (norm_pos_iff.mpr (sub_ne_zero.mpr (missing b (sub hb))))
    (by norm_num)] at upper
  rw [dist_eq_norm_sub] at distance
  linarith

open scoped Real

-- The preimages of integers under cosh form a uniformly dense array:
-- successive nonnegative real preimages are at most two apart, and
-- translation by a multiple of the imaginary period costs at most 2π.
private lemma realNet (x : ℝ) : ∃ (t : ℝ) (n : ℤ), |x - t| ≤ 2 ∧ Real.cosh t = n := by
  let n : ℤ := ⌈Real.cosh x⌉
  have lo : Real.cosh x ≤ n := Int.le_ceil _
  have ge : 1 ≤ (n : ℝ) := (Real.one_le_cosh x).trans lo
  let y := Real.arcosh n
  have value : Real.cosh y = n := Real.cosh_arcosh ge
  have pos : 0 ≤ y := Real.arcosh_nonneg ge
  have lower : |x| ≤ y := by
    simpa [abs_of_nonneg pos] using Real.cosh_le_cosh.mp (lo.trans_eq value.symm)
  have c : 2 ≤ Real.cosh 2 := by
    have ex : 4 ≤ Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num,Real.exp_add]
      nlinarith [Real.add_one_le_exp 1]
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-2)]
  have upper : y ≤ |x| + 2 := by
    have bound : Real.cosh y ≤ Real.cosh (|x| + 2) := by
      rw [value,Real.cosh_add,Real.cosh_abs]
      have h : (n : ℝ) < Real.cosh x + 1 := Int.ceil_lt_add_one _
      nlinarith [Real.one_le_cosh x, mul_nonneg (Real.sinh_nonneg_iff.mpr (abs_nonneg x))
        (Real.sinh_nonneg_iff.mpr (show (0 : ℝ) ≤ 2 by norm_num))]
    simpa [abs_of_nonneg pos,abs_of_nonneg (show 0 ≤ |x| + 2 by positivity)] using
      Real.cosh_le_cosh.mp bound
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h] at upper lower
    exact ⟨y,n,abs_le.mpr (by constructor <;> linarith),value⟩
  rw [abs_of_nonpos h] at upper lower
  exact ⟨-y,n,abs_le.mpr (by constructor <;> linarith),by rw [Real.cosh_neg,value]⟩

private lemma net (z : ℂ) : ∃ (w : ℂ) (n : ℤ), dist z w ≤ 10 ∧ cosh w = n := by
  obtain ⟨t,n,b,v⟩ := realNet z.re
  let k : ℤ := ⌊z.im / (2*π)⌋
  have pos : 0 < 2*π := by positivity
  have low : (k : ℝ) * (2*π) ≤ z.im := (le_div_iff₀ pos).mp (Int.floor_le _)
  have high : z.im < (k + 1 : ℝ) * (2*π) := (div_lt_iff₀ pos).mp (Int.lt_floor_add_one _)
  refine ⟨t + k • (2 * (π : ℂ) * I),n,?_,?_⟩
  · rw [dist_eq_norm_sub]
    apply (norm_le_abs_re_add_abs_im _).trans
    simp only [sub_re,add_re,ofReal_re,sub_im,add_im,ofReal_im,zero_add,zsmul_eq_mul]
    simp [mul_re,mul_im,abs_of_nonneg (sub_nonneg.mpr low)]
    linarith [Real.pi_lt_four]
  rw [cosh_periodic.zsmul k t,← ofReal_cosh,v]
  simp

private def period : ℂ := 2 * π * I

private lemma period_ne : period ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero

-- Lift a map omitting zero and one first through the exponential,
-- then through cosh. The latter uses the two reciprocal roots of
-- T² - 2gT + 1. Neither discriminant nor either root vanishes.
private lemma lift {a : ℂ} (o : IsOpen U) (sc : IsSimplyConnected U) (ha : a ∈ U)
    (d : DifferentiableOn ℂ f U) (nz : ∀ z ∈ U, f z ≠ 0) (one : ∀ z ∈ U, f z ≠ 1) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h U ∧
      (∀ z ∈ U, exp (cosh (h z) * period) = f z) ∧
      cosh (h a) = log (f a) / period := by
  obtain ⟨L,dL,eL⟩ := theorem_B_16 o sc d nz
  let g (z : ℂ) := (L z - L a + log (f a)) / period
  have dg : DifferentiableOn ℂ g U := ((dL.sub_const _).add_const _).div_const _
  have expg (z) (hz : z ∈ U) : exp (g z * period) = f z := by
    unfold g
    rw [div_mul_cancel₀ _ period_ne,exp_add,exp_sub,exp_log (nz a ha),
      show exp (L a) = f a from eL ha,div_mul_cancel₀ _ (nz a ha)]
    exact eL hz
  have avoids (z) (hz : z ∈ U) (n : ℤ) : g z ≠ n := by
    intro e
    apply one z hz
    rw [← expg z hz,e]
    exact exp_eq_one_iff.mpr ⟨n,rfl⟩
  have disc (z) (hz : z ∈ U) : g z ^ 2 - 1 ≠ 0 := by
    have p := avoids z hz 1
    have q := avoids z hz (-1)
    norm_num at p q
    rw [show g z ^ 2 - 1 = (g z - 1) * (g z + 1) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr p) (mt eq_neg_of_add_eq_zero_left q)
  obtain ⟨s,ds,sq⟩ := p209_l08 o sc ((dg.pow 2).sub_const 1) disc (k := 2) (by decide)
  have product (z) (hz : z ∈ U) : (g z + s z) * (g z - s z) = 1 := by
    have t : s z ^ 2 = g z ^ 2 - 1 := sq z hz
    linear_combination -t
  obtain ⟨h,dh,eh⟩ := theorem_B_16 o sc (dg.add ds) (by
    intro z hz zero
    have t := product z hz
    change g z + s z = 0 at zero
    simp [zero] at t)
  have identity (z) (hz : z ∈ U) : cosh (h z) = g z := by
    have inv : (g z + s z)⁻¹ = g z - s z := inv_eq_of_mul_eq_one_right (product z hz)
    rw [cosh,exp_neg,show exp (h z) = g z + s z from eh hz,inv]
    ring
  refine ⟨h,dh,fun z hz => ?_,?_⟩
  · rw [identity z hz,expg z hz]
  rw [identity a ha]
  simp [g]

private lemma boundLift {h : ℂ → ℂ} {R : ℝ} (pos : 0 < R)
    (dh : DifferentiableOn ℂ h (ball a (2*R)))
    (ex : ∀ z ∈ ball a (2*R), exp (cosh (h z) * period) ≠ 1) :
    R * ‖deriv h a‖ ≤ 528 := by
  apply derivativeBound pos dh
  intro z _
  obtain ⟨w,n,dist,e⟩ := net (h z)
  refine ⟨w,dist,fun x hx equal => ex x hx ?_⟩
  rw [equal,e]
  exact exp_eq_one_iff.mpr ⟨n,rfl⟩

private lemma constant (d : Differentiable ℂ f) (nz : ∀ z, f z ≠ 0) (one : ∀ z, f z ≠ 1) :
    ∀ z, f z = f 0 := by
  have sc : IsSimplyConnected (univ : Set ℂ) := by
    haveI := (convex_univ (𝕜 := ℝ) (E := ℂ)).contractibleSpace univ_nonempty
    unfold IsSimplyConnected
    infer_instance
  obtain ⟨h,dh,e,_⟩ := lift isOpen_univ sc (mem_univ 0) d.differentiableOn
    (fun z _ => nz z) (fun z _ => one z)
  have zero (z) : deriv h z = 0 := by
    by_contra ne
    have pos := norm_pos_iff.mpr ne
    let R := 529 / ‖deriv h z‖
    have bound := boundLift (a := z) (R := R) (by unfold R; positivity)
      (dh.mono (subset_univ _)) (fun x _ => by rw [e x (mem_univ _)]; exact one x)
    rw [show R * ‖deriv h z‖ = 529 from div_mul_cancel₀ _ pos.ne'] at bound
    norm_num at bound
  intro z
  rw [← e z (mem_univ _),← e 0 (mem_univ _),
    is_const_of_deriv_eq_zero (differentiableOn_univ.mp dh) zero z 0]

end Picard

theorem theorem_B_28 (d : p207_l06 f) (nonconstant : ¬ ∃ c, ∀ z, f z = c) :
    range f = univ ∨ ∃ a : ℂ, range f = {a}ᶜ := by
  by_cases surj : range f = univ
  · exact Or.inl surj
  obtain ⟨a,missing⟩ := Set.nonempty_compl.mpr surj
  right
  refine ⟨a,Subset.antisymm (fun z hz eq => missing ((show z = a from eq) ▸ hz)) ?_⟩
  intro b hb
  by_contra outside
  have ne : b - a ≠ 0 := sub_ne_zero.mpr hb
  let g (z : ℂ) := (f z - a) / (b - a)
  have off (z) : g z ≠ 0 := div_ne_zero (sub_ne_zero.mpr
    (fun e => missing ⟨z,e⟩)) ne
  have one (z) : g z ≠ 1 := by
    intro eq
    exact outside ⟨z,sub_left_inj.mp ((div_eq_one_iff_eq ne).mp eq)⟩
  have const := Picard.constant (f := g) ((d.sub_const _).div_const _) off one
  exact nonconstant ⟨f 0,fun z => sub_left_inj.mp ((div_left_inj' ne).mp (const z))⟩
abbrev LittlePicard := @theorem_B_28

end Lebl.TastyBitsOfSeveralComplexVariables.AppendixB
