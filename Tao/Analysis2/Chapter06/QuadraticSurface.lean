import Tao.Analysis2.Chapter06.ImplicitFunction

/-! Example 6.8.3 (PDF 156–157). For xy+yz+zx = -1 the
three partials of the defining polynomial are y+z, x+z, y+x.
Use the theorem with the third coordinate as dependent. -/

namespace Tao.Analysis2.Chapter06

noncomputable section

open Set

def surfaceEquation (x : RowVector 3) := x 0 * x 1 + x 1 * x 2 + x 2 * x 0 + 1

def surfaceSlope (x : RowVector 3) (j : Fin 3) :=
  ![x 1+x 2,x 0+x 2,x 1+x 0] j

theorem p156_l43 :
    {x : RowVector 3 | x 0*x 1 + x 1*x 2 + x 2*x 0 = -1} =
      {x | surfaceEquation x = 0} := by
  ext x
  simp [surfaceEquation,eq_neg_iff_add_eq_zero]

abbrev QuadraticZeroSet := p156_l43

theorem p156_l45 (x : RowVector 3) (j : Fin 3) :
    HasPartial univ (scalarMap surfaceEquation) x j (oneRow (surfaceSlope x j)) := by
  rw [p136_l52 (by simp)]
  intro k
  fin_cases k
  have hx := coordinateAlongLine x j 0
  have hy := coordinateAlongLine x j 1
  have hz := coordinateAlongLine x j 2
  have hd := (((hx.mul hy).add (hy.mul hz)).add (hz.mul hx)).add_const 1
  change HasDerivAt (fun t : ℝ => surfaceEquation (x+t • basisRow j)) (surfaceSlope x j) 0
  convert! hd using 1
  fin_cases j <;> simp [surfaceSlope]

abbrev QuadraticSurfacePartials := p156_l45

theorem p156_l47 : ContinuouslyDifferentiable univ (scalarMap surfaceEquation) := by
  refine ⟨fun j x => oneRow (surfaceSlope x j),fun j x _ => p156_l45 x j,fun j => ?_⟩
  have hc : Continuous (fun x => surfaceSlope x j) := by
    fin_cases j <;> simp [surfaceSlope] <;> fun_prop
  exact (oneRowContinuous.comp hc).continuousOn

abbrev QuadraticSurfaceSmooth := p156_l47

theorem example_6_8_3 {x : RowVector 3}
    (hx : x 0*x 1 + x 1*x 2 + x 2*x 0 = -1) (hn : x 1+x 0 ≠ 0) :
    ∃ U V g, ImplicitPatch (n := 2) 2 univ surfaceEquation x U V g ∧
      (∃ B, HasTotalDerivative U (scalarMap g) (dropCoordinate 2 x) B) ∧
      HasPartial U (scalarMap g) (dropCoordinate 2 x) 0 (oneRow (-(x 1+x 2)/(x 1+x 0))) ∧
      HasPartial U (scalarMap g) (dropCoordinate 2 x) 1 (oneRow (-(x 0+x 2)/(x 1+x 0))) := by
  have hz : surfaceEquation x = 0 := by unfold surfaceEquation; linarith
  obtain ⟨U,V,g,hg,hd,hp⟩ := theorem_6_8_1 (n := 2) 2 isOpen_univ p156_l47
    (mem_univ x) hz (p156_l45 x 2) hn
  exact ⟨U,V,g,hg,hd,hp 0 _ (p156_l45 x 0),hp 1 _ (p156_l45 x 1)⟩

abbrev QuadraticSurfaceLocalGraph := @example_6_8_3

end

end Tao.Analysis2.Chapter06
