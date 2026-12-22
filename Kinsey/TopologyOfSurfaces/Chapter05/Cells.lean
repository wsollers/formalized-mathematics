import Kinsey.TopologyOfSurfaces.Chapter04.Cells
import Kinsey.TopologyOfSurfaces.Chapter04.Subdivision
import Kinsey.TopologyOfSurfaces.Chapter01.Logarithms
import Mathlib.Data.Fintype.Sum

namespace Kinsey.TopologyOfSurfaces.Chapter05
open Chapter04 Finset

variable {I X : Type*} [TopologicalSpace X]

def alternating (d : I → ℕ) (s : Finset I) : ℤ := ∑ i ∈ s, (-1 : ℤ) ^ d i

noncomputable def definition_5_9 (C : Cells I X) (K : Set I) (h : CellComplex C K) :=
  alternating C.dim h.1.toFinset
noncomputable abbrev CellEuler := @definition_5_9

def euler (v e f : ℕ) : ℤ := (v : ℤ) - e + f

def level (d : I → ℕ) (s : Finset I) (n : ℕ) := (s.filter fun i => d i = n).card

theorem p103_l17 (d : I → ℕ) (s : Finset I) (h : ∀ i ∈ s, d i ≤ 2) :
    alternating d s = euler (level d s 0) (level d s 1) (level d s 2) := by
  have count (n) : (level d s n : ℤ) = ∑ i ∈ s, if d i = n then (1 : ℤ) else 0 := by
    rw [← sum_filter]; simp [level]
  unfold alternating euler
  rw [count,count,count,← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have : d i = 0 ∨ d i = 1 ∨ d i = 2 := by have := h i hi; omega
  rcases this with h | h | h <;> norm_num [h]
abbrev DimensionTwoFormula := @p103_l17

theorem exercise_5_12 [DecidableEq I] (d : I → ℕ) (s t : Finset I) :
    alternating d (s ∪ t) = alternating d s + alternating d t - alternating d (s ∩ t) := by
  apply eq_sub_of_add_eq
  unfold alternating
  rw [sum_union_inter]
abbrev EulerInclusionExclusion := @exercise_5_12

theorem figure_5_14 (n : ℕ) : euler n n 1 = 1 := by unfold euler; omega
abbrev FilledPolygon := figure_5_14

theorem figure_5_15 : euler 2 1 1 = 2 := by decide
abbrev SphereBigon := figure_5_15

theorem p104_l07 (n : ℕ) (hn : 0 < n) (v e f : ℕ) :
    euler (n+1) (2*n) n = euler n n 1 ∧
    euler (v+1) (e+n) (f+n) = euler v e (f+1) := by
  unfold euler
  omega
abbrev ConingAPolygon := p104_l07

theorem p105_l02 (v e f : ℕ) : euler v e f = euler v e (f+1) - 1 := by
  unfold euler; omega
abbrev ExciseOpenFace := p105_l02

theorem figure_5_17 (v e f : ℕ) : euler (v+1) (e+2) (f+1) = euler v e f := by
  unfold euler; omega
abbrev PeelTriangleAlongOneRetainedSide := figure_5_17

theorem figure_5_18 (v e f : ℕ) : euler v (e+1) (f+1) = euler v e f := by
  unfold euler; omega
abbrev PeelTriangleAlongTwoRetainedSides := figure_5_18

theorem figure_5_19 (v e f : ℕ) : euler (v+2) (e+3) (f+1) = euler v e f := by
  unfold euler; omega
abbrev PeelTriangleRetainingOneVertex := figure_5_19

inductive Peels : ℕ → ℕ → ℕ → Prop
  | last : Peels 3 3 1
  | one {v e f} : Peels v e f → Peels (v+1) (e+2) (f+1)
  | two {v e f} : Peels v e f → Peels v (e+1) (f+1)
  | point {v e f} : Peels v e f → Peels (v+2) (e+3) (f+1)

theorem p106_l05 {v e f : ℕ} (h : Peels v e f) : euler v e (f+1) = 2 := by
  have eq : euler v e f = 1 := by
    induction h with
    | last => decide
    | one _ ih => exact (figure_5_17 ..).trans ih
    | two _ ih => exact (figure_5_18 ..).trans ih
    | point _ ih => exact (figure_5_19 ..).trans ih
  have := p105_l02 v e f
  omega
abbrev EulerAfterCertifiedPeeling := @p106_l05

/-- The interior of a square frame, in angular and radial coordinates,
has a circle retract. A two-cell cannot have such a retract. -/
abbrev OpenRing := Circle × ↥(Set.Ioo (0 : ℝ) 1)

theorem exercise_5_5_1 : ¬ Nonempty (OpenRing ≃ₜ Disc 2) := by
  rintro ⟨e⟩
  let t : ↥(Set.Ioo (0 : ℝ) 1) := ⟨1/2,by constructor <;> norm_num⟩
  let u : OpenRing ≃ₜ Chapter02.Point 2 := e.trans Homeomorph.unitBall.symm
  let f (x : Chapter02.Point 2) : ℂ := (u.symm x).1
  have hc : Continuous f := continuous_subtype_val.comp u.symm.continuous.fst
  obtain ⟨L,hL⟩ := Chapter01.lift_log 0 f hc (fun _ => Circle.coe_ne_zero _)
  refine Chapter01.no_power_log 1 one_ne_zero (fun z => L (u (z,t))) (by fun_prop) ?_
  intro z
  rw [hL,pow_one]
  simp [f]
abbrev FrameFacesNotCells := exercise_5_5_1

theorem exercise_5_5_2 :
    ¬ Nonempty (OpenRing ≃ₜ Disc 2) ∧ euler 16 24 11 = 3 ∧ euler 16 25 11 = 2 :=
  ⟨exercise_5_5_1,by decide,by decide⟩
abbrev CutTheCrestSurround := exercise_5_5_2

theorem figure_5_22_points :
    euler 2 0 0 = 2 ∧ ¬ Nonempty (Bool ≃ₜ Chapter02.UnitTwoSphere) := by
  refine ⟨by decide,?_⟩
  rintro ⟨e⟩
  haveI : Fact (Module.finrank ℝ (Chapter02.Point 3) = 2 + 1) :=
    ⟨by simp [Chapter02.Point,Chapter02.p013_l25]⟩
  let u := stereographic' 2 (e false)
  have onto : Function.Surjective (u ∘ e) := by
    intro y
    exact ⟨e.symm (u.symm y),by
      simp only [Function.comp_apply,e.apply_symm_apply]
      exact u.right_inv (by simp [u,stereographic'_target])⟩
  exact (not_finite_iff_infinite.mpr (inferInstance : Infinite (Chapter02.Point 2)))
    (Finite.of_surjective _ onto)
abbrev TwoPointsDoNotMakeASphere := figure_5_22_points

abbrev Whisker (x : Chapter02.UnitTwoSphere) :=
  {z : Chapter02.UnitTwoSphere × unitInterval // z.2 = 0 ∨ z.1 = x}

theorem figure_5_22_tail (x : Chapter02.UnitTwoSphere) :
    euler 3 2 1 = 2 ∧ ¬ Nonempty (Whisker x ≃ₜ Chapter02.UnitTwoSphere) := by
  refine ⟨by decide,?_⟩
  rintro ⟨e⟩
  let a : Whisker x := ⟨(x,0),Or.inl rfl⟩
  let b : Whisker x := ⟨(x,1),Or.inr rfl⟩
  let m : Whisker x := ⟨(x,⟨1/2,by constructor <;> norm_num⟩),Or.inr rfl⟩
  let height (z : Whisker x) : ℝ := z.val.2.val
  have unique (z : Whisker x) (hz : height z = 1/2) : z = m := by
    refine Subtype.ext (Prod.ext ?_ (Subtype.ext hz))
    rcases z.property with h | h
    · simp [height,h] at hz
    exact h
  let v := (e m).val
  let u := Chapter02.definition_2_21 (v := v) (by simpa [Metric.mem_sphere,v] using (e m).property)
  let away (z : Whisker x) (h : height z ≠ 1/2) : Chapter02.Puncture v :=
    ⟨e z,fun eq => h (show height z = height m by rw [e.injective (Subtype.ext eq)])⟩
  let f (y : Chapter02.Ground v) := height (e.symm (u.symm y).val)
  have hf : Continuous f := by unfold f height; fun_prop
  have aa : height a ≠ 1/2 := by norm_num [height,a]
  have bb : height b ≠ 1/2 := by norm_num [height,b]
  obtain ⟨y,hy⟩ := intermediate_value_univ (u (away a aa)) (u (away b bb)) hf
    (show (1/2 : ℝ) ∈ Set.Icc _ _ from by simp [f,away]; norm_num [height,a,b])
  have he := congrArg e (unique _ hy)
  rw [e.apply_symm_apply] at he
  exact (u.symm y).property (congrArg Subtype.val he)
abbrev WhiskeredSphereHasCutPoint := figure_5_22_tail

theorem p110_l26 (V E F : Type) [Fintype V] [Fintype E] [Fintype F] :
    euler (Fintype.card (NewPoint V E F)) (Fintype.card (NewSide E F))
      (Fintype.card (Chapter04.Flag F)) = euler (Fintype.card V) (Fintype.card E) (Fintype.card F) := by
  simp [euler,NewPoint,NewSide,Chapter04.Flag]
  <;> ring
abbrev BarycentricCountsWithSharedEdges := p110_l26

theorem exercise_5_8 :
    euler (Fintype.card (NewPoint (Fin 3) (Fin 3) Unit))
      (Fintype.card (NewSide (Fin 3) Unit)) (Fintype.card (Chapter04.Flag Unit)) = euler 3 3 1 := by
  simpa using p110_l26 (Fin 3) (Fin 3) Unit
abbrev TriangleBarycentricEuler := exercise_5_8

end Kinsey.TopologyOfSurfaces.Chapter05
