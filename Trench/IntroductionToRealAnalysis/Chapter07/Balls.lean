import Trench.IntroductionToRealAnalysis.Chapter07.Reflections
import Trench.IntroductionToRealAnalysis.Chapter06.Turns
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter07
open Lebl.BasicAnalysis2.Chapter10 Set MeasureTheory Matrix Real WithLp Metric
open scoped Classical Topology ENNReal Matrix
variable {ι : Type} [Fintype ι]

theorem example_7_1_4 [Nonempty ι] {s : Set (X ι)} (b : Bornology.IsBounded s)
    (k : {x | AccPt x (Filter.principal s)}.Finite) : Small s := by
  let A := {x | AccPt x (Filter.principal s)}
  let T := closure s \ A
  have localOne (x : T) : ∃ U, IsOpen U ∧ x.val ∈ U ∧ closure s ∩ U ⊆ {x.val} := by
    have n : ¬ AccPt x.val (Filter.principal s) := x.property.2
    rw [accPt_iff_nhds] at n
    push Not at n
    obtain ⟨V,hV,p⟩ := n
    obtain ⟨U,l,o,h⟩ := _root_.mem_nhds_iff.mp hV
    refine ⟨U,o,h,fun y hy => ?_⟩
    by_contra e
    obtain ⟨z,⟨hz,q⟩,r⟩ := mem_closure_iff_nhds.mp hy.1 _
      (Filter.inter_mem (o.mem_nhds hy.2) (isClosed_singleton.isOpen_compl.mem_nhds e))
    exact q (p z ⟨l hz,r⟩)
  choose U o h p using localOne
  obtain ⟨F,c,w⟩ := (HereditarilyLindelofSpace.isLindelof T).elim_countable_subcover U o
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,h _⟩)
  refine small_iff.mpr ⟨b,((k.countable.union (c.image Subtype.val)).mono ?_).measure_zero _⟩
  intro x hx
  by_cases m : x ∈ A
  · exact Or.inl m
  obtain ⟨v,hv,u⟩ := mem_iUnion₂.mp (w ⟨hx,m⟩)
  exact Or.inr ⟨v,hv,(show x = v.val from p v ⟨hx,u⟩).symm⟩

lemma angleFor {x y r : ℝ} (p : 0 ≤ r) (e : x^2+y^2 = r^2) :
    ∃ t ∈ Icc 0 (2*π), r*cos t = x ∧ r*sin t = y := by
  by_cases z : r = 0
  · have a : x = 0 := by nlinarith [sq_nonneg y]
    have b : y = 0 := by nlinarith [sq_nonneg x]
    exact ⟨0,⟨le_rfl,by positivity⟩,by simp [z,a],by simp [z,b]⟩
  have n : (!₂[x,y] : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
    intro h
    have a : x = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
    have b : y = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
    exact z (by nlinarith)
  obtain ⟨w,⟨q,l⟩,v⟩ := (Chapter06.p408_l13 0).surjOn n
  have a : w 0*cos (w 1) = x := congrArg (fun u => u 0) v
  have b : w 0*sin (w 1) = y := congrArg (fun u => u 1) v
  have m : (w 0)^2 = r^2 := by
    rw [← e,← a,← b,mul_pow,mul_pow,← mul_add,cos_sq_add_sin_sq,mul_one]
  have h : w 0 = r := by nlinarith
  exact ⟨w 1,⟨l.1,by simpa using l.2.le⟩,h ▸ a,h ▸ b⟩

theorem example_7_1_7 :
    p463_l30 {x : X (Fin 2) | (x 0)^2+(x 1)^2 = 9} := by
  refine ⟨by decide,segmentBox 0 (2*π),
    fun u => ![3*cos (u 0),3*sin (u 0)],isCompact_Icc,fun x _ => ?_,?_⟩
  · rw [contDiffAt_pi]; intro i; fin_cases i <;> simp <;> fun_prop
  ext x
  constructor
  · rintro ⟨u,_,rfl⟩
    simp [mul_pow]; nlinarith [cos_sq_add_sin_sq (u 0)]
  intro h
  obtain ⟨t,k,a,b⟩ := angleFor (x := x 0) (y := x 1) (r := 3) (by norm_num) (by norm_num; exact h)
  exact ⟨fun _ => t,segmentMem.mpr k,by ext i; fin_cases i <;> simp [a,b]⟩

theorem example_7_1_8 :
    definition_7_1_20 {x : X (Fin 3) | (x 0)^2+(x 1)^2+(x 2)^2 = 4} := by
  refine ⟨by decide,2,by decide,by decide,planeBox 0 (2*π) (-(π/2)) (π/2),
    fun u => ![2*cos (u 1)*cos (u 0),2*cos (u 1)*sin (u 0),2*sin (u 1)],
    isCompact_Icc,fun x _ => ?_,?_⟩
  · rw [contDiffAt_pi]; intro i; fin_cases i <;> simp <;> fun_prop
  ext x
  constructor
  · rintro ⟨u,_,rfl⟩
    change (2*cos (u 1)*cos (u 0))^2+(2*cos (u 1)*sin (u 0))^2+(2*sin (u 1))^2 = 4
    rw [mul_pow,mul_pow (2*cos (u 1)),← mul_add,cos_sq_add_sin_sq,mul_one,
      mul_pow,mul_pow,← mul_add,cos_sq_add_sin_sq]; norm_num
  intro h
  change (x 0)^2+(x 1)^2+(x 2)^2 = 4 at h
  let a := arcsin (x 2/2)
  have t : a ∈ Icc (-(π/2)) (π/2) := arcsin_mem_Icc _
  have b : 2*sin a = x 2 := by
    have w : (x 2)^2 ≤ 4 := by nlinarith [sq_nonneg (x 0),sq_nonneg (x 1)]
    rw [show sin a = x 2/2 from sin_arcsin (by nlinarith) (by nlinarith)]
    ring
  obtain ⟨u,m,p,q⟩ := angleFor (x := x 0) (y := x 1)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (cos_nonneg_of_mem_Icc t))
    (by nlinarith [cos_sq_add_sin_sq a,congrArg (fun v : ℝ => v^2) b])
  refine ⟨![u,a],⟨fun i => ?_,fun i => ?_⟩,?_⟩
  · fin_cases i; exact m.1; exact t.1
  · fin_cases i; exact m.2; exact t.2
  ext i; fin_cases i <;> simp [p,q,b]

abbrev ballOne (ι : Type) [Fintype ι] := {x : X ι | ∑ i, (x i)^2 ≤ 1}

lemma ballCoordinates :
    ballOne ι = toLp 2 ⁻¹' closedBall (0 : EuclideanSpace ℝ ι) 1 := by
  ext x
  rw [mem_preimage,mem_closedBall,dist_zero_right]
  change (∑ i, x i ^ 2) ≤ 1 ↔ ‖toLp 2 x‖ ≤ 1
  have z := EuclideanSpace.real_norm_sq_eq (toLp 2 x)
  change ‖toLp 2 x‖ ^ 2 = ∑ i, x i ^ 2 at z
  rw [← z]; constructor <;> intro h <;> nlinarith [norm_nonneg (toLp 2 x)]

lemma roundData : IsCompact (ballOne ι) ∧ Convex ℝ (ballOne ι) := by
  rw [ballCoordinates]
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)
  exact ⟨e.symm.toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall _ _),
    (convex_closedBall (0 : EuclideanSpace ℝ ι) 1).linear_preimage e.symm.toLinearEquiv.toLinearMap⟩

lemma ballMeasure :
    Jordan (ballOne ι) ∧ Lebl.BasicAnalysis2.Chapter10.Content (ballOne ι) = volume.real (closedBall (0 : EuclideanSpace ℝ ι) 1) := by
  have j := exercise_10_5_2 (roundData (ι := ι)).1.isBounded roundData.2
  refine ⟨j,?_⟩
  rw [contentVolume j,ballCoordinates,measureReal_def,measureReal_def,
    (PiLp.volume_preserving_toLp ι).measure_preimage measurableSet_closedBall.nullMeasurableSet]

theorem exercise_7_3_25 (a : X ι) (h : ∀ i, a i ≠ 0) :
    let s := {x : X ι | ∑ i, (x i)^2/(a i)^2 ≤ 1}
    Jordan s ∧ Lebl.BasicAnalysis2.Chapter10.Content s = |∏ i, a i| * Lebl.BasicAnalysis2.Chapter10.Content (ballOne ι) := by
  intro s
  have w : (diagonal a).toLin' '' ballOne ι = s := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      change (∑ i, ((diagonal a *ᵥ y) i)^2 / (a i)^2) ≤ 1
      simpa [mulVec_diagonal,mul_pow,h,mul_div_cancel_left₀] using
        (show (∑ i, (y i)^2) ≤ 1 from hy)
    intro hx
    refine ⟨fun i => x i/a i,by simpa [ballOne,div_pow,s] using hx,?_⟩
    change diagonal a *ᵥ (fun i => x i/a i) = x
    ext i; rw [mulVec_diagonal,mul_div_cancel₀ _ (h i)]
  simpa only [w,LinearMap.det_toLin',det_diagonal] using
    proposition_10_7_1 (diagonal a).toLin' roundData.1.isBounded roundData.2

theorem exercise_7_3_18 (a b c : ℝ) (p : 0 < a) (q : 0 < b) (r : 0 < c) :
    let S := {x : X (Fin 3) | (x 0)^2/a^2+(x 1)^2/b^2+(x 2)^2/c^2 ≤ 1}
    Jordan S ∧ Lebl.BasicAnalysis2.Chapter10.Content S = 4*π*a*b*c/3 := by
  intro S
  have h := exercise_7_3_25 ![a,b,c] (by intro i; fin_cases i <;> simp [p.ne',q.ne',r.ne'])
  simp only [Fin.sum_univ_three,Fin.prod_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,ballMeasure.2,measureReal_def,EuclideanSpace.volume_closedBall_fin_three] at h
  refine ⟨h.1,h.2.trans ?_⟩
  simp (disch := positivity) [ENNReal.toReal_ofReal,pi_pos.le,abs_of_pos,p,q,r,abs_mul]
  ring

abbrev FinitelyManyClusterPoints := @example_7_1_4 -- 459:3-51
abbrev CircleByOneAngle := @example_7_1_7 -- 463:31-40
abbrev SphereByTwoAngles := @example_7_1_8 -- 463:41-61
abbrev RescaleUnitBall := @exercise_7_3_25 -- 527:72-84
abbrev ThreeSemiaxes := @exercise_7_3_18 -- 526:37-43
end Trench.IntroductionToRealAnalysis.Chapter07
