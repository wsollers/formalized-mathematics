import Kinsey.TopologyOfSurfaces.Chapter07.Bottle

namespace Kinsey.TopologyOfSurfaces.Chapter04
open Chapter01 Chapter07 Metric
noncomputable section

def globeVector (x : Globe) : Chapter02.Point 3 :=
  WithLp.toLp 2 ![x.val.1.re,x.val.1.im,x.val.2]

lemma globeVector_cont : Continuous globeVector := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  fin_cases i <;> simp <;> fun_prop

lemma globeVector_unit (x : Globe) : ‖globeVector x‖ = 1 := by
  have h : Complex.normSq x.val.1 + x.val.2 ^ 2 = 1 := x.property
  rw [Complex.normSq_apply] at h
  rw [EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_three,Real.norm_eq_abs,sq_abs]
  have e : (globeVector x 0)^2 + (globeVector x 1)^2 + (globeVector x 2)^2 = 1 := by
    simp [globeVector]
    nlinarith
  rw [e,Real.sqrt_one]

def globeCoordinates : Globe ≃ₜ Chapter02.UnitTwoSphere := by
  letI : CompactSpace Globe := exercise_4_4_sphere.1
  let f (x : Globe) : Chapter02.UnitTwoSphere :=
    ⟨globeVector x,mem_sphere_zero_iff_norm.mpr (globeVector_unit x)⟩
  have bij : Function.Bijective f := by
    constructor
    · intro x y h
      have eq : globeVector x = globeVector y := congrArg Subtype.val h
      have coord (i : Fin 3) := congrArg (fun v : Chapter02.Point 3 => v i) eq
      exact Subtype.ext (Prod.ext (Complex.ext (coord 0) (coord 1)) (coord 2))
    · rintro ⟨v,hv⟩
      have h := mem_sphere_zero_iff_norm.mp hv
      rw [EuclideanSpace.norm_eq] at h
      simp only [Fin.sum_univ_three,Real.norm_eq_abs,sq_abs] at h
      have hs := Real.sq_sqrt (show 0 ≤ (v 0)^2 + (v 1)^2 + (v 2)^2 by positivity)
      rw [h] at hs
      refine ⟨⟨((v 0 : ℂ) + v 1 * Complex.I,v 2),?_⟩,Subtype.ext ?_⟩
      · change Complex.normSq ((v 0 : ℂ) + v 1 * Complex.I) + (v 2)^2 = 1
        rw [Complex.normSq_add_mul_I]
        nlinarith
      · ext i
        fin_cases i <;> simp [f,globeVector]
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f bij)
    (globeVector_cont.subtype_mk _)

private lemma pullSurface {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (h : Surface Y) : Surface X := by
  letI : T2Space Y := h.1
  exact ⟨e.symm.t2Space,fun x =>
    transportChart e.toOpenPartialHomeomorph (Set.mem_univ x) (h.2 (e x))⟩

theorem p073_l16 : Surface KleinBottle := by
  obtain ⟨e⟩ := exercise_7_10_model
  have cover := exercise_7_10_cover.1
  exact pullSurface e ((exercise_7_8 2 cover.1 cover.2.1).mp p071_l27)
abbrev KleinSeamsGiveSurface := p073_l16

theorem p077_l04 : Surface ProjectivePlane := by
  have cover := example_7_17_cover
  exact (exercise_7_8 2 cover.1 cover.2.1).mp (pullSurface globeCoordinates p071_l13)
abbrev ProjectiveDiscHasFullCharts := p077_l04

end
end Kinsey.TopologyOfSurfaces.Chapter04
