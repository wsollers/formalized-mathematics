import Lebl.TastyBitsOfSeveralComplexVariables.Chapter05.Dimensions
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter01.Boundary
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter05
open Chapter01 MeasureTheory Set Filter Metric
open scoped Pointwise Topology InnerProductSpace
variable {n : ℕ} {U : Set (Space n)}

def regularElements (U : Set (Space n)) : Set (A U) :=
  {H | ∃ f, EqOn (rep H) f U ∧ ContinuousOn f (closure U)}

-- Truncate the sum square from above by 4 |f|². The parallelogram
-- identity then bounds the error without a pointwise bound on f(rz).
lemma dilation_dense (o : IsOpen U) (b : Bornology.IsBounded U)
    (s : ∀ r : ℝ, 0 < r → r < 1 → MapsTo (r • ·) (closure U) U) :
    Dense (regularElements U) := by
  intro F
  let f := rep F
  let g (r : ℝ) (x : Space n) := f (r • x)
  let h (r : ℝ) (x : Space n) := min (4*‖f x‖^2) (‖g r x + f x‖^2)
  have c : ContinuousOn f U := (rep_diff F).continuousOn
  have i := (p160_l39 F).1
  have a : ∀ᶠ r : ℝ in 𝓝[<] 1, 0 < r ∧ r < 1 :=
    ((eventually_gt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  have cg (r : ℝ) (p : 0 < r) (q : r < 1) : ContinuousOn (g r) (closure U) :=
    c.comp (by fun_prop) (s r p q)
  have j (r : ℝ) (p : 0 < r) (q : r < 1) : IntegrableOn (h r) U := by
    have t := (((cg r p q).mono subset_closure).add c).norm.pow 2
    have ch : ContinuousOn (h r) U := (continuousOn_const.mul (c.norm.pow 2)).inf t
    apply (i.const_mul 4).mono' (ch.aestronglyMeasurable o.measurableSet)
    exact Eventually.of_forall fun x => by
      unfold h; rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      exact min_le_left _ _
  have lim : Tendsto (fun r => ∫ x in U, h r x) (𝓝[<] 1) (𝓝 (4*‖F‖^2)) := by
    rw [(p160_l39 F).2,← integral_const_mul]
    refine tendsto_integral_filter_of_dominated_convergence (fun x => 4*‖f x‖^2)
      (a.mono fun r hr => (j r hr.1 hr.2).aestronglyMeasurable) ?_ (i.const_mul 4) ?_
    · exact Eventually.of_forall fun r => Eventually.of_forall fun x => by
        unfold h; rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
        exact min_le_left _ _
    filter_upwards [ae_restrict_mem o.measurableSet] with x hx
    have t : Tendsto (fun r => g r x) (𝓝[<] 1) (𝓝 (f x)) := by
      have d : Tendsto (fun r : ℝ => r • x) (𝓝[<] 1) (𝓝 x) := by
        simpa using (show ContinuousAt (fun r : ℝ => r • x) 1 by fun_prop).tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 1))
      exact (c.continuousAt (o.mem_nhds hx)).tendsto.comp d
    have e : ‖f x + f x‖^2 = 4*‖f x‖^2 := by
      rw [← two_smul ℝ,norm_smul]; norm_num; ring
    convert!
      (tendsto_const_nhds (x := 4*‖f x‖^2)).min ((t.add_const (f x)).norm.pow 2) using 2
    rw [e,min_self]
  let d := Module.finrank ℝ (Space n)
  have scalar : Tendsto (fun r : ℝ => (r^d)⁻¹) (𝓝[<] 1) (𝓝 1) := by
    simpa using (show ContinuousAt (fun r : ℝ => (r^d)⁻¹) 1 by
      fun_prop (disch := positivity)).tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 1))
  have err : Tendsto (fun r => 2*((r^d)⁻¹*‖F‖^2 + ‖F‖^2) - ∫ x in U, h r x)
      (𝓝[<] 1) (𝓝 0) := by
    convert! (((scalar.mul_const (‖F‖^2)).add_const (‖F‖^2)).const_mul 2).sub lim using 2 <;> ring
  rw [Metric.mem_closure_iff]
  intro ε he
  obtain ⟨r,⟨p,q⟩,e⟩ := (a.and (err.eventually (gt_mem_nhds (sq_pos_of_pos he)))).exists
  have lin : Differentiable ℂ (fun x : Space n => r • x) := by
    simp_rw [← Complex.coe_smul]; fun_prop
  have dg : DifferentiableOn ℂ (g r) U :=
    (rep_diff F).comp lin.differentiableOn ((s r p q).mono_left subset_closure)
  let H := embed dg (bounded_mem o b (cg r p q))
  have t : EqOn (rep H) (g r) U := rep_embed o _ _
  refine ⟨H,⟨g r,t,cg r p q⟩,?_⟩
  have bound : ‖H‖^2 ≤ (r^d)⁻¹*‖F‖^2 := by
    rw [(p160_l39 H).2,(p160_l39 F).2,
      setIntegral_congr_fun o.measurableSet (show EqOn (fun x => ‖rep H x‖^2)
        (fun x => ‖f (r • x)‖^2) U from fun _ hx => by dsimp only; rw [t hx]),
      Measure.setIntegral_comp_smul_of_pos volume (fun x => ‖f x‖^2) U p,smul_eq_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact setIntegral_mono_set i (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall fun _ ⟨x,hx,e⟩ => e ▸ s r p q (subset_closure hx))
  have add : (∫ x in U, h r x) ≤ ‖H+F‖^2 := by
    rw [(p160_l39 _).2]
    apply integral_mono_ae (j r p q) (p160_l39 _).1
    filter_upwards [ae_restrict_mem o.measurableSet] with x hx
    have id : rep (H+F) x = rep H x + rep F x :=
      map_add (p162_l03 o hx) H F
    rw [id,t hx]
    exact min_le_right _ _
  rw [dist_comm,dist_eq_norm_sub,← sq_lt_sq₀ (norm_nonneg _) he.le]
  change 2*((r^d)⁻¹*‖F‖^2 + ‖F‖^2) - (∫ x in U, h r x) < ε^2 at e
  linarith [parallelogram_law_with_norm ℂ H F]

theorem exercise_5_2_6 (n : ℕ) :
    Dense (regularElements (UnitBall n)) ∧ Dense (regularElements (UnitPolydisc n)) := by
  obtain ⟨a,b,c,d⟩ := p039_l08 n
  constructor
  · apply dilation_dense a.1.1 b
    intro r p q x hx
    dsimp only
    rw [mem_ball_euclid,mem_ball_zero_iff,← Complex.coe_smul,map_smul,norm_smul,
      Complex.norm_real,Real.norm_of_nonneg p.le,norm_euclid]
    exact (mul_le_of_le_one_right p.le (ball_closure.mp hx)).trans_lt q
  apply dilation_dense c.1.1 d
  intro r p q x hx
  rw [mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg p.le]
  exact (mul_le_of_le_one_right p.le (mem_closedBall_zero_iff.mp
    (closure_ball_subset_closedBall hx))).trans_lt q
abbrev RadialApproximation := exercise_5_2_6

theorem p164_l54 (o : IsOpen U) (h : Dense (regularElements U)) {z : Space n} (hz : z ∈ U)
    (G : A U) (e : ∀ F ∈ regularElements U, ⟪G,F⟫_ℂ = rep F z) :
    ∀ F : A U, ⟪G,F⟫_ℂ = rep F z := by
  have c : IsClosed {F : A U | ⟪G,F⟫_ℂ = (p162_l03 o hz) F} :=
    isClosed_eq (continuous_const.inner continuous_id) (p162_l03 o hz).continuous
  exact fun F => closure_minimal (fun H hH => e H hH) c (h F)
abbrev DenseReproductionTest := @p164_l54

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter05
