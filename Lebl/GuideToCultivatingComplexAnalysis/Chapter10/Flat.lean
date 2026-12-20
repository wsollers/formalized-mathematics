import Lebl.GuideToCultivatingComplexAnalysis.Chapter10.Sheets
import Lebl.GuideToCultivatingComplexAnalysis.Chapter02.Roots
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.TangentCone.DimOne
import Mathlib.Analysis.Calculus.TangentCone.Real

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter10
open Complex Filter Set Metric Chapter01 Chapter02 Chapter05
open scoped Topology ContDiff
variable {g : ℂ → ℂ} {z : ℂ}

def PositiveRoot (g : ℂ → ℂ) :=
  Holomorphic g right ∧ (∀ z ∈ right, g z ^ 2 = z) ∧ g 1 = 1

def ClosedRight : Set ℂ := {z | 0 ≤ z.re}

lemma PositiveRoot.eq (h : PositiveRoot g) : EqOn g sqrt right := by
  have a : (1:ℂ) ∈ right := by simp [right]
  have b : PlaneDomain right := ⟨isOpen_lt continuous_const continuous_re,⟨1,a⟩,
    (convex_halfSpace_gt reCLM.toLinearMap.isLinear 0).isPreconnected⟩
  apply example_10_2_8.unique b h.1 (fun _ hz => differentiableAt_sqrt (.inl hz))
    _ _ a (by simp [h.2.2])
  · intro x hx n
    have k := h.2.1 x hx
    rw [show g x = 0 from n,zero_pow (by decide)] at k
    exact slitPlane_ne_zero (show x ∈ slitPlane from .inl hx) k.symm
  exact fun x hx => (h.2.1 x hx).trans (rootSquare x).symm

lemma sector (h : z ∈ ClosedRight) : |(sqrt z).im| ≤ (sqrt z).re := by
  have a : 0 ≤ (sqrt z).re := by rw [sqrt,cpow_inv_two_re]; exact Real.sqrt_nonneg _
  have e := congrArg re (rootSquare z)
  rw [sq,mul_re] at e
  nlinarith [show 0 ≤ z.re from h,sq_abs (sqrt z).im,abs_nonneg (sqrt z).im]

theorem exercise_10_1_6_a (h : PositiveRoot g) (hz : z ∈ right) :
    |(g z).im| ≤ (g z).re := by
  rw [h.eq hz]
  exact sector (show 0 < z.re from hz).le
abbrev NormalizedRootSector := @exercise_10_1_6_a

def invRoot (z : ℂ) := (sqrt z)⁻¹
def jetTerm (n : ℕ) (z : ℂ) :=
  if z = 0 then 0 else invRoot z ^ n * exp (-invRoot z)

lemma invRoot_sq (z : ℂ) : invRoot z ^ 2 = z⁻¹ := by rw [invRoot,inv_pow,rootSquare]

lemma root_ne (n : z ≠ 0) : sqrt z ≠ 0 := by
  intro e; apply n; rw [← rootSquare z,e]; simp

lemma rightSlit (h : z ∈ ClosedRight) (n : z ≠ 0) : z ∈ slitPlane := by
  rcases (show 0 ≤ z.re from h).eq_or_lt with e|e
  · exact .inr fun j => n (Complex.ext e.symm j)
  exact .inl e

lemma sectorBound (h : z ∈ ClosedRight) (n : z ≠ 0) :
    ‖invRoot z‖ ≤ 2 * (invRoot z).re := by
  have a := sector h
  have k := norm_le_abs_re_add_abs_im (sqrt z)
  rw [abs_of_nonneg ((abs_nonneg _).trans a)] at k
  have p := norm_pos_iff.mpr (root_ne n)
  rw [invRoot,norm_inv,inv_re,normSq_eq_norm_sq]
  field_simp
  linarith

lemma rapid (n : ℕ) : Tendsto (jetTerm n) (𝓝[ClosedRight \ {0}] 0) (𝓝 0) := by
  let L := 𝓝[ClosedRight \ {0}] (0:ℂ)
  have t : Tendsto (fun z => ‖sqrt z‖) L (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using ((continuousAt_sqrt (z := 0) (.inl (by simp))).norm.tendsto.mono_left
        (show L ≤ 𝓝 0 from nhdsWithin_le_nhds))
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact norm_pos_iff.mpr (root_ne hz.2)
  have T : Tendsto (fun z => (invRoot z).re) L atTop := by
    refine tendsto_atTop_mono' L ?_ ((tendsto_inv_nhdsGT_zero.comp t).const_mul_atTop
      (show (0:ℝ) < 1/2 by norm_num))
    filter_upwards [self_mem_nhdsWithin] with z hz
    have a := sectorBound hz.1 hz.2
    rw [invRoot,norm_inv] at a
    change 1/2 * ‖sqrt z‖⁻¹ ≤ ((sqrt z)⁻¹).re
    linarith
  have b : Tendsto (fun z => (2 * (invRoot z).re)^n * Real.exp (-(invRoot z).re)) L (𝓝 0) := by
    simpa only [Function.comp_def,mul_pow,mul_assoc,mul_zero] using
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp T).const_mul (2^n)
  apply squeeze_zero_norm' _ b
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [jetTerm,if_neg (show z ≠ 0 from hz.2),norm_mul,norm_pow,norm_exp,neg_re]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (sectorBound hz.1 hz.2) n)
    (Real.exp_pos _).le

lemma invRootDeriv (h : z ∈ ClosedRight) (n : z ≠ 0) :
    HasDerivAt invRoot (-(invRoot z)^3/2) z := by
  have k := (differentiableAt_sqrt (rightSlit h n)).hasDerivAt
  have e : 2 * sqrt z * deriv sqrt z = 1 := by
    simpa using (k.pow 2).unique
      ((hasDerivAt_id' z).congr_of_eventuallyEq (Eventually.of_forall rootSquare))
  convert! k.inv (root_ne n) using 1
  unfold invRoot
  field_simp [root_ne n]
  linear_combination e

lemma termDeriv (n : ℕ) (h : z ∈ ClosedRight) :
    HasDerivWithinAt (jetTerm n) ((jetTerm (n+3) z - n * jetTerm (n+2) z)/2) ClosedRight z := by
  by_cases a : z = 0
  · subst z
    rw [hasDerivWithinAt_iff_tendsto_slope]
    simp only [jetTerm,ite_true,mul_zero,sub_zero,zero_div]
    apply (rapid (n+2)).congr'
    filter_upwards [self_mem_nhdsWithin] with w hw
    have b : w ≠ 0 := hw.2
    rw [slope_def_field]
    simp only [jetTerm,if_neg b,ite_true,sub_zero,div_eq_mul_inv,pow_add,invRoot_sq]
    ring
  have D := invRootDeriv h a
  have k := (D.pow n).mul D.neg.cexp
  apply HasDerivAt.hasDerivWithinAt
  have v : jetTerm n =ᶠ[𝓝 z] fun x => invRoot x ^ n * exp (-invRoot x) :=
    (isOpen_ne.eventually_mem a).mono fun _ j => if_neg j
  convert k.congr_of_eventuallyEq v using 1
  simp only [jetTerm,if_neg a]
  cases n with
  | zero => norm_num; ring
  | succ n => simp only [Nat.succ_sub_one,Nat.cast_succ,pow_add,pow_succ,Pi.neg_apply,Pi.pow_apply,Pi.mul_apply]; ring

lemma termSmooth (n : ℕ) : ContDiffOn ℂ ∞ (jetTerm n) ClosedRight := by
  have u : UniqueDiffOn ℂ ClosedRight := by
    intro z hz
    apply uniqueDiffWithinAt_iff_accPt.mpr
    rw [accPt_iff_nhds]
    intro V hV
    obtain ⟨r,k,j⟩ := Metric.mem_nhds_iff.mp hV
    refine ⟨z+((r/2:ℝ):ℂ),⟨j ?_,?_⟩,?_⟩
    · simpa [mem_ball,dist_eq_norm,Real.norm_eq_abs,abs_of_pos (half_pos k),abs_of_pos k] using half_lt_self k
    · simp only [ClosedRight,mem_setOf_eq,add_re,ofReal_re]
      exact add_nonneg hz (half_pos k).le
    simp [(half_pos k).ne',k.ne']
  rw [contDiffOn_infty]
  intro m
  induction m generalizing n with
  | zero =>
    exact contDiffOn_zero.mpr fun _ hz => (termDeriv n hz).continuousWithinAt
  | succ m ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_derivWithin u]
    refine ⟨fun _ hz => (termDeriv n hz).differentiableWithinAt,by simp,?_⟩
    have v : ContDiffOn ℂ m (fun z => (jetTerm (n+3) z - n * jetTerm (n+2) z)/2)
        ClosedRight := ((ih (n+3)).sub (contDiffOn_const.mul (ih (n+2)))).div_const _
    apply v.congr
    exact fun x hx => (termDeriv n hx).derivWithin (u x hx)

def decaying (g : ℂ → ℂ) (z : ℂ) := exp (-1 / g z)

theorem exercise_10_1_6_b (h : PositiveRoot g) :
    Holomorphic (decaying g) right ∧ ContinuousOn (jetTerm 0) ClosedRight ∧
    EqOn (jetTerm 0) (decaying g) right ∧ jetTerm 0 0 = 0 := by
  have m : right ⊆ slitPlane := fun _ hx => .inl hx
  refine ⟨fun z hz => ((differentiableAt_const _).div (h.1 _ hz)
    (by rw [h.eq hz]; exact root_ne (slitPlane_ne_zero (m hz)))).cexp,
    (termSmooth 0).continuousOn,fun z hz => ?_,by simp [jetTerm]⟩
  simp [decaying,h.eq hz,jetTerm,slitPlane_ne_zero (m hz),invRoot,neg_div]
abbrev ContinuousFlatBoundaryValue := @exercise_10_1_6_b

theorem exercise_10_1_6_c (h : PositiveRoot g) :
    ¬ ∃ V φ, IsOpen V ∧ (0:ℂ) ∈ V ∧ Holomorphic φ V ∧ EqOn φ (decaying g) (right ∩ V) := by
  rintro ⟨V,φ,o,m,d,e⟩
  have t : Tendsto ofReal (𝓝[>] (0:ℝ)) (𝓝 (0:ℂ)) := by
    simpa using (continuous_ofReal.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0) |>.tendsto
  have a : ∀ᶠ x : ℝ in 𝓝[>] (0:ℝ), φ x = exp (-invRoot x) ∧ (x:ℂ) ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin,t.eventually (o.eventually_mem m)] with x hx j
    have r : (x:ℂ) ∈ right := by simpa [right] using hx
    exact ⟨by rw [e ⟨r,j⟩,decaying,h.eq r]; simp [invRoot,neg_div],
      ofReal_ne_zero.mpr (ne_of_gt hx)⟩
  have N : ¬∀ᶠ z in 𝓝 (0:ℂ), φ z = 0 := by
    intro A
    obtain ⟨x,⟨q,_⟩,p⟩ := (a.and (t.eventually A)).exists
    exact exp_ne_zero _ (q.symm.trans p)
  obtain ⟨k,u,A,n,q⟩ := (analytic o d _ m).exists_eventuallyEq_pow_smul_nonzero_iff.mpr N
  have T : Tendsto ofReal (𝓝[>] (0:ℝ)) (𝓝[ClosedRight \ {0}] (0:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨t,?_⟩
    filter_upwards [self_mem_nhdsWithin,a] with x hx j
    exact ⟨by simpa [ClosedRight] using le_of_lt hx,j.2⟩
  apply n
  apply tendsto_nhds_unique (A.continuousAt.tendsto.comp t)
  apply ((rapid (2*k)).comp T).congr'
  filter_upwards [a,t.eventually q] with x j b
  simp only [sub_zero,smul_eq_mul] at b
  simp only [Function.comp_apply,jetTerm,if_neg j.2,pow_mul,invRoot_sq,← j.1,b]
  field_simp [j.2] <;> simp [one_div,← mul_pow,j.2]
abbrev FlatTraceCannotBeAnalytic := @exercise_10_1_6_c

theorem exercise_10_1_6_d (h : PositiveRoot g) :
    ∃ F, ContDiffOn ℝ ∞ F ClosedRight ∧ EqOn F (decaying g) right :=
  ⟨_,(termSmooth 0).restrict_scalars ℝ,(exercise_10_1_6_b h).2.2.1⟩
abbrev SmoothToTheBoundary := @exercise_10_1_6_d

theorem exercise_10_1_6_d_hint (h : PositiveRoot g) (p : ℂ) (n : ℕ) :
    ∃ M : ℝ, ∀ z ∈ right ∩ ball p 1, ‖iteratedFDeriv ℝ n (decaying g) z‖ ≤ M := by
  obtain ⟨F,d,e⟩ := exercise_10_1_6_d h
  have o : IsOpen right := isOpen_lt continuous_const continuous_re
  have s : right ⊆ ClosedRight := fun z hz => (show 0 < z.re from hz).le
  have u : UniqueDiffOn ℝ ClosedRight := uniqueDiffOn_convex
    (convex_halfSpace_ge reCLM.toLinearMap.isLinear 0)
    ⟨1,interior_maximal s o (show 1 ∈ right by simp [right])⟩
  have k := (isCompact_closedBall p 1).inter_right
    (show IsClosed ClosedRight from isClosed_le continuous_const continuous_re)
  obtain ⟨M,b⟩ := k.exists_bound_of_continuousOn
    ((d.continuousOn_iteratedFDerivWithin (m := n) (WithTop.coe_le_coe.mpr le_top) u).mono inter_subset_right)
  refine ⟨M,fun z hz => ?_⟩
  have t := b z ⟨ball_subset_closedBall hz.2,s hz.1⟩
  have D : ContDiffAt ℝ n F z :=
    (d.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt (mem_of_superset (o.mem_nhds hz.1) s)
  rw [iteratedFDerivWithin_eq_iteratedFDeriv u D (s hz.1),
    ((e.eventuallyEq_of_mem (o.mem_nhds hz.1)).iteratedFDeriv ℝ n).self_of_nhds] at t
  exact t
abbrev LocalBoundsForAllRealDerivatives := @exercise_10_1_6_d_hint

theorem p223_l30 :
    ∃ F, Holomorphic F right ∧ ContDiffOn ℝ ∞ F ClosedRight ∧
      ¬ ∃ V φ, IsOpen V ∧ (0:ℂ) ∈ V ∧ Holomorphic φ V ∧ EqOn φ F (right ∩ V) := by
  have h : PositiveRoot sqrt :=
    ⟨fun _ hz => differentiableAt_sqrt (.inl hz),fun z _ => rootSquare z,sqrt_one⟩
  obtain ⟨F,d,e⟩ := exercise_10_1_6_d h
  refine ⟨F,fun z hz => (exercise_10_1_6_b h).1 z hz |>.congr_of_eventuallyEq
    (e.eventuallyEq_of_mem ((isOpen_lt continuous_const continuous_re).mem_nhds hz)),d,?_⟩
  rintro ⟨V,φ,o,m,k,j⟩
  exact exercise_10_1_6_c h ⟨V,φ,o,m,k,j.trans (e.mono inter_subset_left)⟩
abbrev SmoothBoundaryWithoutHolomorphicExtension := p223_l30

end Lebl.GuideToCultivatingComplexAnalysis.Chapter10
