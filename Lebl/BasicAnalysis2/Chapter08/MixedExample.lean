import Lebl.BasicAnalysis2.Chapter08.Higher
import Lebl.BasicAnalysis2.Chapter08.Bounds

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter08
open Set Filter Metric
open scoped Topology

def saddle (z : E 2) := z 0*z 1*(z 0^2-z 1^2)/(z 0^2+z 1^2)
private def slopeX (x y : ℝ) := y*((x^4+4*x^2*y^2-y^4)/(x^2+y^2)^2)

private theorem saddlePartials (z : E 2) :
    HasPartial saddle (slopeX (z 0) (z 1)) z 0 ∧
    HasPartial saddle (-slopeX (z 1) (z 0)) z 1 := by
  by_cases h : z = 0
  · subst z; simp [HasPartial,definition_8_3_8,HasLineDerivAt,saddle,axis,slopeX,hasDerivAt_const]
  have x := (hasDerivAt_id' (0:ℝ)).const_add (z 0)
  have y := (hasDerivAt_id' (0:ℝ)).const_add (z 1)
  have b := radialNe h
  unfold HasPartial definition_8_3_8 HasLineDerivAt
  constructor
  · have d := ((x.mul_const (z 1)).mul ((x.pow 2).sub_const (z 1^2))).fun_div
      ((x.pow 2).add_const (z 1^2)) (by simpa using b)
    simp [saddle,axis]
    convert! d using 1
    simp [slopeX]; field_simp <;> ring
  · have d := ((y.const_mul (z 0)).mul ((y.pow 2).const_sub (z 0^2))).fun_div
      ((y.pow 2).const_add (z 0^2)) (by simpa using b)
    simp [saddle,axis]
    convert! d using 1
    simp [slopeX,add_comm (z 1^2) (z 0^2)]; field_simp <;> ring

private theorem smallSlope (x y : ℝ) : |slopeX x y| ≤ 2*|y| := by
  by_cases h : x^2+y^2 = 0
  · simp [slopeX,h]
  rw [slopeX,abs_mul,mul_comm 2]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [abs_div,abs_of_nonneg (sq_nonneg (x^2+y^2)),div_le_iff₀ (sq_pos_of_ne_zero h),abs_le]
  constructor <;> nlinarith [sq_nonneg (x^2),sq_nonneg (y^2),sq_nonneg (x*y)]

private theorem slopeCont (i j : Fin 2) (h : i ≠ j) :
    Continuous (fun z : E 2 => slopeX (z i) (z j)) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z = 0
  · subst z
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε/2,by positivity,fun x hx => ?_⟩
    rw [dist_zero_right] at hx
    rw [Real.dist_eq,show slopeX ((0:E 2) i) ((0:E 2) j) = 0 by simp [slopeX],sub_zero]
    linarith [smallSlope (x i) (x j),coordinateBound x j]
  have b : z i^2+z j^2 ≠ 0 := by
    fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | exact radialNe hz | rw [add_comm]; exact radialNe hz
  unfold slopeX; fun_prop (disch := exact pow_ne_zero _ b)

theorem exercise_8_6_2_a : ∀ i, (∀ z, HasPartial saddle (part saddle z i) z i) ∧
    Continuous (fun z => part saddle z i) := by
  intro i; fin_cases i
  · have e (z) : part saddle z 0 = slopeX (z 0) (z 1) := (saddlePartials z).1.lineDeriv
    simp only [Fin.reduceFinMk] <;> simp_rw [e]; exact ⟨fun z => (saddlePartials z).1,slopeCont 0 1 (by decide)⟩
  · have e (z) : part saddle z 1 = -slopeX (z 1) (z 0) := (saddlePartials z).2.lineDeriv
    simp only [Fin.reduceFinMk] <;> simp_rw [e]; exact ⟨fun z => (saddlePartials z).2,(slopeCont 1 0 (by decide)).neg⟩
abbrev ContinuousFirstPartials := exercise_8_6_2_a -- 62:33-41 Bound each rational slope by twice the magnitude of the transverse coordinate.

private theorem slopeAxis (y : ℝ) : slopeX 0 y = -y := by
  by_cases h : y = 0
  · simp [h,slopeX]
  simp [slopeX]; field_simp <;> ring

private theorem slopeAcross (x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun y => slopeX x y) 1 0 := by
  let r (y : ℝ) := (x^4+4*x^2*y^2-y^4)/(x^2+y^2)^2
  have d : DifferentiableAt ℝ r 0 := by unfold r; fun_prop (disch := simp [hx])
  have e : r 0 = 1 := by simp [r]; field_simp <;> ring
  simpa [e] using! (hasDerivAt_id' (0:ℝ)).mul d.hasDerivAt

private theorem saddleMixed (z : E 2) :
    HasPartial (fun x => part saddle x 1) (Mixed saddle 0 1 z) z 0 ∧
    HasPartial (fun x => part saddle x 0) (Mixed saddle 1 0 z) z 1 := by
  have a (x) : part saddle x 1 = -slopeX (x 1) (x 0) := (saddlePartials x).2.lineDeriv
  have b (x) : part saddle x 0 = slopeX (x 0) (x 1) := (saddlePartials x).1.lineDeriv
  unfold Mixed p060_l06
  simp_rw [a,b]
  by_cases h : z = 0
  · subst z
    simp [HasPartial,definition_8_3_8,HasLineDerivAt,part,lineDeriv,axis,slopeAxis,hasDerivAt_id']
    simpa using! (hasDerivAt_id' (0:ℝ)).neg
  have d (i j : Fin 2) (e : z i^2+z j^2 ≠ 0) :
      DifferentiableAt ℝ (fun x : E 2 => slopeX (x i) (x j)) z := by
    unfold slopeX; fun_prop (disch := exact pow_ne_zero _ e)
  have w := (d 1 0 (by rw [add_comm]; exact radialNe h)).neg.hasFDerivAt.hasLineDerivAt (axis 0)
  have v := (d 0 1 (radialNe h)).hasFDerivAt.hasLineDerivAt (axis 1)
  unfold part
  simp only [Pi.neg_def] at w
  rw [w.lineDeriv,v.lineDeriv]; exact ⟨w,v⟩

theorem exercise_8_6_2_b : (∀ z,
    HasPartial (fun x => part saddle x 1) (Mixed saddle 0 1 z) z 0 ∧
    HasPartial (fun x => part saddle x 0) (Mixed saddle 1 0 z) z 1) ∧
    Mixed saddle 0 1 0 = 1 ∧ Mixed saddle 1 0 0 = -1 ∧
    ¬ ContinuousAt (Mixed saddle 0 1) 0 ∧ ¬ ContinuousAt (Mixed saddle 1 0) 0 := by
  have a (x) : part saddle x 1 = -slopeX (x 1) (x 0) := (saddlePartials x).2.lineDeriv
  have b (x) : part saddle x 0 = slopeX (x 0) (x 1) := (saddlePartials x).1.lineDeriv
  have e : Mixed saddle 0 1 0 = 1 := by
    unfold Mixed p060_l06; simp_rw [a]
    simp [part,lineDeriv,axis,slopeAxis]
  have q : Mixed saddle 1 0 0 = -1 := by
    unfold Mixed p060_l06; simp_rw [b]
    simp [part,lineDeriv,axis,slopeAxis]
  have jump (g : E 2 → ℝ) (i : Fin 2) (c : ℝ) (h : g 0 ≠ c)
      (m : ∀ t : ℝ, t ≠ 0 → g (t • axis i) = c) : ¬ ContinuousAt g 0 := by
    intro hg
    have u : Tendsto (fun t : ℝ => t • axis i) (𝓝[≠] 0) (𝓝 0) := by
      simpa using ((show Continuous (fun t : ℝ => t • axis i) by fun_prop).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := {0}ᶜ))
    apply h; apply tendsto_nhds_unique (hg.tendsto.comp u)
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (m t ht).symm
  refine ⟨saddleMixed,e,q,jump _ 1 (-1) (by rw [e]; norm_num) ?_,jump _ 0 1 (by rw [q]; norm_num) ?_⟩
  · intro t ht
    unfold Mixed p060_l06; simp_rw [a]
    simpa [part,lineDeriv,axis] using (slopeAcross t ht).neg.deriv
  · intro t ht
    unfold Mixed p060_l06; simp_rw [b]
    simpa [part,lineDeriv,axis] using (slopeAcross t ht).deriv
abbrev MixedJump := exercise_8_6_2_b -- 62:42-47 Opposite mixed values at zero reverse along the two punctured axes, disproving continuity separately.

end Lebl.BasicAnalysis2.Chapter08
