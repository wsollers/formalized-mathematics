import Lebl.TastyBitsOfSeveralComplexVariables.AppendixB.Stability
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Real.Pi.Bounds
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

end Lebl.TastyBitsOfSeveralComplexVariables.AppendixB
