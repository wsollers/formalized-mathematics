import Lebl.BasicAnalysis2.Chapter10.GraphBoundary
import Lebl.BasicAnalysis2.Chapter10.Change

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter10
open Set MeasureTheory Lebl.BasicAnalysis1.Chapter05
open scoped Matrix

private def wedge : Profile :=
  ⟨0,1,fun _ => 0,fun x => 1-x,zero_lt_one,continuousOn_const,by fun_prop,
    fun _ hx => sub_pos.mpr hx.2⟩

private def simplex : Set Plane := Icc 0 1 ∩ {x | x 0 + x 1 ≤ 1}

private lemma simplexCompact : IsCompact simplex :=
  isCompact_Icc.inter_right (isClosed_le (by fun_prop) continuous_const)

private lemma simplexConvex : Convex ℝ simplex := by
  apply (convex_Icc _ _).inter
  intro x hx y hy a b ha hb h
  change x 0 + x 1 ≤ 1 at hx
  change y 0 + y 1 ≤ 1 at hy
  change a*x 0 + b*y 0 + (a*x 1 + b*y 1) ≤ 1
  linarith [mul_le_mul_of_nonneg_left hx ha,mul_le_mul_of_nonneg_left hy hb]

-- Apply the two graph identities of Green to x dy. No general planar Stokes
-- theorem or precomputed simplex volume is needed.
private lemma wedgeArea : Content wedge.region = 1/2 := by
  have t : turnAxes ⁻¹' wedge.region = wedge.region := by
    ext z
    simp only [mem_preimage,Profile.region,wedge,Strip,p126_l09,turnAxes,mem_setOf_eq,
      Matrix.cons_val_zero,Matrix.cons_val_one,mem_Ioo]
    constructor <;> rintro ⟨⟨a,b⟩,c,d⟩ <;> exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  have b : Limited wedge.region (fun _ => 1) := ⟨1,zero_le_one,fun _ _ => by simp⟩
  have v : FiberData wedge (fun _ => 0) (fun _ => 0) :=
    ⟨⟨0,le_rfl,fun _ _ => by simp⟩,continuousOn_const,continuousOn_const,
      continuousOn_const,fun _ _ => continuousOn_const,fun _ _ y _ => hasDerivAt_const y 0⟩
  let Q : Plane → ℝ := fun x => x 0
  have w : FiberData wedge (Q ∘ turnAxes) ((fun _ : Plane => (1:ℝ)) ∘ turnAxes) :=
    ⟨b,continuousOn_const,continuousOn_const,wedge.upperCont,
      fun _ _ => continuousOn_id,fun _ _ y _ => hasDerivAt_id' y⟩
  have e := (p130_l96 (Q := Q) (E' := fun _ => 1) t v w b continuousOn_const).2
  have z (a b : ℝ) : area (fun _ => 0) a b = 0 := by
    simpa using everywhere (F := fun _ => (0:ℝ)) continuous_const
      (fun x => hasDerivAt_const x 0) a b
  have u : area (fun t => 1-t) 0 1 = 1/2 := by
    rw [everywhere (F := fun t => t-t^2/2) (by fun_prop) (fun t => by
      convert! (hasDerivAt_id' t).sub (((hasDerivAt_id' t).pow 2).div_const 2) using 1
      norm_num <;> ring)]
    norm_num
  change area (fun _ => 0) 0 1 + area (fun _ => 0) 1 0 +
    (area (fun t => 1-t) 0 1 + area (fun _ => 0) 1 0) =
    RegionInt wedge.region (fun _ => 1-0) at e
  simp only [z,u,zero_add,add_zero,sub_zero] at e
  exact e.symm

private lemma simplexArea : Content simplex = 1/2 := by
  have j := exercise_10_5_2 simplexCompact.isBounded simplexConvex
  have k := exercise_10_5_3_a wedge.ordered.le wedge.lowerCont wedge.upperCont
  rw [← wedgeArea,contentVolume j,contentVolume k]
  apply measureReal_congr
  filter_upwards [Measure.ae_eval_ne (fun _ : Fin 2 => volume) 0 (0:ℝ),
    Measure.ae_eval_ne (fun _ : Fin 2 => volume) 1 (0:ℝ),
    avoids (graphNull (fun t => 1-t) (by fun_prop))] with x a b c
  change x 1 ≠ 1-x 0 at c
  apply propext
  change (x ∈ Icc (0:Plane) 1 ∧ x 0 + x 1 ≤ 1) ↔
    (x 0 ∈ Ioo (0:ℝ) 1 ∧ x 1 ∈ Ioo 0 (1-x 0))
  constructor
  · rintro ⟨⟨l,_⟩,u⟩
    have p : 0 < x 0 := lt_of_le_of_ne (l 0) a.symm
    have q : 0 < x 1 := lt_of_le_of_ne (l 1) b.symm
    exact ⟨⟨p,by linarith⟩,q,lt_of_le_of_ne (by linarith) c⟩
  rintro ⟨⟨p,q⟩,r,s⟩
  exact ⟨⟨fun i => by fin_cases i; exact p.le; exact r.le,
    fun i => by fin_cases i; exact q.le; change x 1 ≤ 1; linarith⟩,by linarith⟩

def triangle (x y z : Plane) : Set Plane :=
  (fun u : Plane => x + u 0 • (y-x) + u 1 • (z-x)) '' simplex

theorem exercise_10_6_5 (x y z : Plane) :
    Jordan (triangle x y z) ∧ Content (triangle x y z) =
      |x 0*y 1+y 0*z 1+z 0*x 1-x 1*y 0-y 1*z 0-z 1*x 0|/2 := by
  let A := Matrix.toLin' !![y 0-x 0,z 0-x 0; y 1-x 1,z 1-x 1]
  have e : triangle x y z = (fun t => x+t) '' (A '' simplex) := by
    rw [image_image]
    unfold triangle
    congr 1
    ext t i
    fin_cases i <;> simp [A,Matrix.toLin'_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_two] <;> ring
  have k := (simplexCompact.image A.continuous_of_finiteDimensional).image
    (show Continuous (fun t : Plane => x+t) by fun_prop)
  have j := exercise_10_5_2 k.isBounded ((simplexConvex.linear_image A).translate x)
  obtain ⟨l,r⟩ := proposition_10_7_1 A simplexCompact.isBounded simplexConvex
  rw [e]
  refine ⟨j,?_⟩
  have h : Content ((fun t => x+t) '' (A '' simplex)) = Content (A '' simplex) := by
    rw [contentVolume j,contentVolume l,measureReal_def,measureReal_def,
      image_add_left,measure_preimage_add]
  rw [h,r,simplexArea,show A.det = x 0*y 1+y 0*z 1+z 0*x 1-x 1*y 0-y 1*z 0-z 1*x 0 by
    simp only [A,LinearMap.det_toLin',Matrix.det_fin_two_of]; ring]
  ring
abbrev TriangleArea := exercise_10_6_5 -- 133:37-39 Green for x dy gives one half on the reference triangle. Its three sides are null; the affine image has Jordan content scaled by the absolute determinant, including collinear vertices.

end Lebl.BasicAnalysis2.Chapter10
