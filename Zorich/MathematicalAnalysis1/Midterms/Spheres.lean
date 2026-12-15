import Zorich.MathematicalAnalysis1.Chapter07.Spheres
import Zorich.MathematicalAnalysis1.Chapter06.Bonnet
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

namespace Zorich.MathematicalAnalysis1.Midterms
noncomputable section
open Filter Topology Metric Set Chapter07 Chapter06 Real intervalIntegral MeasureTheory
open scoped ENNReal

-- 569:3-7 Use absolute link angles. The local inverses are charts and angular neighborhoods push forward.
theorem midterm_3_7 :
    let pair := Prod.map Circle.exp Circle.exp
    Function.Surjective Circle.exp ∧ Function.Surjective pair ∧
    IsLocalHomeomorph Circle.exp ∧ IsLocalHomeomorph pair ∧
    (∀ θ, Filter.map Circle.exp (𝓝 θ) = 𝓝 (Circle.exp θ)) ∧
    (∀ θ, Filter.map pair (𝓝 θ) = 𝓝 (pair θ)) ∧
    TopologicalSpace.MetrizableSpace Circle ∧ TopologicalSpace.MetrizableSpace (Circle × Circle) := by
  intro pair
  have d : IsLocalHomeomorph pair := by
    rintro ⟨x,y⟩
    obtain ⟨u,h,e⟩ := isLocalHomeomorph_circleExp x
    obtain ⟨v,k,l⟩ := isLocalHomeomorph_circleExp y
    exact ⟨u.prod v,⟨h,k⟩,congrArg₂ Prod.map e l⟩
  exact ⟨Circle.exp_surjective,Circle.exp_surjective.prodMap Circle.exp_surjective,
    isLocalHomeomorph_circleExp,d,isLocalHomeomorph_circleExp.map_nhds_eq,d.map_nhds_eq,
    inferInstance,inferInstance⟩
abbrev PendulumAngleCharts := @midterm_3_7

-- 569:8-9 The finite-dimensional sphere is closed and bounded, hence compact.
theorem midterm_3_8_finite (n : ℕ) : IsCompact (sphere (0 : Point n) 1) :=
  isCompact_sphere _ _
abbrev FiniteUnitSphere := @midterm_3_8_finite

abbrev FiniteTail := {x : lp (fun _ : ℕ => ℝ) 2 // (Function.support (fun n => x n)).Finite}

-- 569:8-9 In the finite-support Euclidean space the unit axes have no convergent subsequence.
theorem midterm_3_8_tail : ¬ IsCompact {x : FiniteTail | ‖x.val‖ = 1} := by
  let u : ℕ → FiniteTail := fun i => ⟨lp.single 2 i 1, (finite_singleton i).subset (by
    intro j h
    by_contra ne
    exact h (lp.single_apply_ne _ _ _ ne))⟩
  have p (i) : ‖(u i).val‖ = 1 := by
    simp [u,lp.norm_single (by norm_num : (0:ℝ≥0∞) < 2)]
  intro h
  obtain ⟨x,_,φ,hφ,t⟩ := h.tendsto_subseq (x := u) p
  obtain ⟨N,k⟩ := Metric.cauchySeq_iff.mp t.cauchySeq 1 one_pos
  have l := k N le_rfl (N+1) (Nat.le_succ _)
  have m := lp.norm_apply_le_norm (by norm_num : (2:ℝ≥0∞) ≠ 0)
    ((u (φ N)).val-(u (φ (N+1))).val) (φ N)
  change dist (u (φ N)).val (u (φ (N+1))).val < 1 at l
  rw [dist_eq_norm] at l
  have z := m.trans_lt l
  simp [u,Pi.single_eq_of_ne (hφ (Nat.lt_succ_self N)).ne] at z
abbrev EscapingFiniteSupportAxes := @midterm_3_8_tail

-- 569:17-21 Compactness supplies both extrema; path connectedness supplies intermediate temperatures.
theorem midterm_3_10_space (T : Point 3 → ℝ)
    (h : ContinuousOn T (sphere (0 : Point 3) 1)) :
    let S := sphere (0 : Point 3) 1
    (∃ x ∈ S, IsMinOn T S x) ∧ (∃ y ∈ S, IsMaxOn T S y) ∧ OrdConnected (T '' S) := by
  intro S
  have d : 1 < Module.rank ℝ (Point 3) := by
    apply Module.one_lt_rank_of_one_lt_finrank
    simp [Point,p429_l27]
  have p := isConnected_sphere d (0 : Point 3) zero_le_one
  exact ⟨(midterm_3_8_finite _).exists_isMinOn p.nonempty h,
    (midterm_3_8_finite _).exists_isMaxOn p.nonempty h,(p.isPreconnected.image T h).ordConnected⟩
abbrev SphereTemperatureExtremes := @midterm_3_10_space

variable {a b : ℝ}

def area (h : a < b) (f : C(Icc a b,ℝ)) :=
  ∫ t in a..b, |f (projIcc a b h.le t)|

def temperature (h : a < b) (f : C(Icc a b,ℝ)) := (area h f)⁻¹

private lemma areaBounds (h : a < b) (f : C(Icc a b,ℝ)) (p : ‖f‖ = 1) :
    0 < area h f ∧ area h f ≤ b-a := by
  let g := fun t => |f (projIcc a b h.le t)|
  have c : Continuous g := (f.continuous.comp continuous_projIcc).abs
  have ex : ∃ x, f x ≠ 0 := by
    by_contra! e
    have z : f = 0 := ContinuousMap.ext e
    simp [z] at p
  obtain ⟨x,hx⟩ := ex
  refine ⟨exercise_6_2_1_a (corollary_6_1_1 h c.continuousOn)
    (fun _ _ => abs_nonneg _) x.property c.continuousAt.continuousWithinAt ?_,?_⟩
  · simpa [g,projIcc_of_mem _ x.property] using abs_pos.mpr hx
  have k := norm_integral_le_of_norm_le_const (a := a) (b := b) (f := g) (C := 1) (by
    intro t _
    simpa [g,p] using f.norm_coe_le_norm (projIcc a b h.le t))
  rw [Real.norm_eq_abs,one_mul,abs_of_pos (sub_pos.mpr h)] at k
  exact (le_abs_self _).trans k

-- 569:21-30 Sup-norm continuity follows from a Lipschitz estimate for the area and positivity on the sphere.
theorem midterm_3_10_continuous (h : a < b) :
    ContinuousOn (temperature h) (sphere (0 : C(Icc a b,ℝ)) 1) := by
  have c : Continuous (area h) := by
    apply continuous_iff_continuousAt.mpr
    intro f
    rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
    have t : Tendsto (fun g => dist g f * |b-a|) (𝓝 f) (𝓝 0) := by
      simpa using ((continuous_id.dist (continuous_const (y := f))).tendsto f).mul_const |b-a|
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t
      (fun _ => dist_nonneg) (fun g => ?_)
    rw [dist_eq_norm,area,area,← integral_sub
      (f := fun t => |g (projIcc a b h.le t)|) (g := fun t => |f (projIcc a b h.le t)|) ((g.continuous.comp continuous_projIcc).abs.intervalIntegrable _ _)
      ((f.continuous.comp continuous_projIcc).abs.intervalIntegrable _ _)]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x _
    rw [Real.norm_eq_abs,dist_eq_norm]
    exact (abs_abs_sub_abs_le _ _).trans ((g-f).norm_coe_le_norm _)
  exact c.continuousOn.inv₀ fun f hf => (areaBounds h f (by simpa [mem_sphere] using hf)).1.ne'
abbrev ReciprocalAreaContinuous := @midterm_3_10_continuous

-- 569:21-30 The exact range is a closed ray: minimum attained, no maximum, all intermediate values.
theorem midterm_3_10_range (h : a < b) :
    temperature h '' sphere (0 : C(Icc a b,ℝ)) 1 = Ici (b-a)⁻¹ := by
  have p := sub_pos.mpr h
  ext y
  constructor
  · rintro ⟨f,hf,rfl⟩
    obtain ⟨u,v⟩ := areaBounds h f (by simpa [mem_sphere] using hf)
    exact inv_anti₀ u v
  intro hy
  have yp := (inv_pos.mpr p).trans_le (show (b-a)⁻¹ ≤ y from hy)
  let r := y*(b-a)-1
  have hr : 0 ≤ r := sub_nonneg.mpr ((div_le_iff₀ p).mp (by simpa [one_div] using hy))
  let f : C(Icc a b,ℝ) := ⟨fun t => ((t.val-a)/(b-a))^r,
    (by fun_prop : Continuous (fun t : Icc a b => (t.val-a)/(b-a))).rpow_const
      (fun _ => Or.inr hr)⟩
  have k (t : Icc a b) : 0 ≤ (t.val-a)/(b-a) := div_nonneg (sub_nonneg.mpr t.property.1) p.le
  have fn : ‖f‖ = 1 := by
    apply le_antisymm ((f.norm_le zero_le_one).mpr ?_)
    · simpa [f,div_self p.ne'] using f.norm_coe_le_norm ⟨b,right_mem_Icc.mpr h.le⟩
    intro t
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ f t from rpow_nonneg (k _) _)]
    exact rpow_le_one (k t) ((div_le_one p).mpr (by linarith [t.property.2])) hr
  refine ⟨f,by simpa [mem_sphere] using fn,?_⟩
  have e : area h f = ∫ t in a..b, ((t-a)/(b-a))^r := by
    apply integral_congr
    rw [uIcc_of_le h.le]
    intro t ht
    change |f _| = _
    rw [projIcc_of_mem _ ht]; change |((t-a)/(b-a))^r| = _
    rw [abs_of_nonneg (rpow_nonneg (k ⟨t,ht⟩) r)]
  unfold temperature
  rw [e,integral_comp_sub_right (fun x => (x/(b-a))^r),
    integral_comp_div (fun x => x^r) p.ne',sub_self,zero_div,div_self p.ne',
    integral_rpow (Or.inl (by linarith : -1 < r)),zero_rpow (by linarith : r+1 ≠ 0),one_rpow]
  simp only [smul_eq_mul,r,sub_add_cancel]; field_simp <;> ring
abbrev ReciprocalAreaRange := @midterm_3_10_range

-- 569:8-9 The continuous-function unit sphere on a nondegenerate segment cannot be compact.
theorem midterm_3_8_functions (h : a < b) : ¬ IsCompact (sphere (0 : C(Icc a b,ℝ)) 1) := by
  intro t
  have bnd := (t.image_of_continuousOn (midterm_3_10_continuous h)).bddAbove
  rw [midterm_3_10_range h] at bnd
  exact not_bddAbove_Ici _ bnd
abbrev NoncompactUniformSphere := @midterm_3_8_functions

end
end Zorich.MathematicalAnalysis1.Midterms
