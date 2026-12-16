import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.CellMeasure
import Mathlib.Analysis.Convex.StdSimplex

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open MeasureTheory Function
local notation "R" n:max => Fin n → ℝ
variable {n : ℕ} {a b x : R n} {f g : (R n) → ℝ}

local notation "S" => definition_10_1_slice
local notation "J" => definition_10_1_iterated
open Finset

def example_10_4_simplex (n : ℕ) : Set (R n) :=
  {x | 0 ≤ x ∧ ∑ i, x i ≤ 1}
noncomputable abbrev UnitSimplex := @example_10_4_simplex
local notation "Q" n:max => example_10_4_simplex n
local notation "I" n:max => Set.Icc (0:R n) 1

theorem example_10_4_cube : Q n ⊆ I n := by
  intro x h
  exact ⟨h.1,fun i => (single_le_sum (fun j _ => h.1 j) (mem_univ i)).trans h.2⟩
noncomputable abbrev SimplexInCube := @example_10_4_cube

theorem example_10_4_closed : IsClosed (Q n) :=
  (isClosed_le continuous_const continuous_id).inter
    (isClosed_le (show Continuous (fun z : R n => ∑ i, z i) by fun_prop) continuous_const)
noncomputable abbrev ClosedSimplex := @example_10_4_closed

theorem example_10_4_compact : IsCompact (Q n) :=
  isCompact_Icc.of_isClosed_subset example_10_4_closed example_10_4_cube
noncomputable abbrev CompactSimplex := @example_10_4_compact

theorem example_10_4_tetrahedron (n : ℕ) :
    Q n = convexHull ℝ (insert 0 (Set.range fun i : Fin n => (Pi.single i 1 : R n))) := by
  apply Set.Subset.antisymm
  · intro x hx
    let w : Fin (n+1) → ℝ := Fin.cons (1-∑ i, x i) x
    let v : Fin (n+1) → R n := Fin.cons 0 (fun i => Pi.single i 1)
    have p : ∀ i ∈ Finset.univ, 0 ≤ w i := by
      intro i _
      cases i using Fin.cases with
      | zero => simpa [w] using sub_nonneg.mpr hx.2
      | succ i => simpa [w] using hx.1 i
    have e : ∑ i, w i = 1 := by simp [Fin.sum_univ_succ,w]
    have z : x = ∑ i, w i • v i := by
      funext j
      simp [Fin.sum_univ_succ,v,w,Finset.sum_apply,Pi.single_apply]
    rw [z,← Finset.univ.centerMass_eq_of_sum_1 _ e]
    apply Finset.univ.centerMass_mem_convexHull p (e.symm ▸ zero_lt_one)
    intro i _
    cases i using Fin.cases with
    | zero => simp [v]
    | succ i => exact Set.mem_insert_of_mem _ ⟨i,by simp [v]⟩
  refine convexHull_min ?_ ?_
  · rintro x (rfl|⟨i,rfl⟩)
    · simp [example_10_4_simplex]
    refine ⟨fun j => ?_,?_⟩
    · simp [Pi.single_apply]; split <;> simp
    simp [Pi.single_apply]
  intro x hx y hy a b ha hb hab
  refine ⟨add_nonneg (smul_nonneg ha hx.1) (smul_nonneg hb hy.1),?_⟩
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,← mul_sum]
  nlinarith [mul_le_mul_of_nonneg_left hx.2 ha,mul_le_mul_of_nonneg_left hy.2 hb]
noncomputable abbrev TetrahedronVertices := @example_10_4_tetrahedron

def example_10_4 (f : (R n) → ℝ) :=
  definition_10_1_integral 0 1 ((Q n).indicator f)
noncomputable abbrev SimplexIntegral := @example_10_4

theorem example_10_4_measure (C : ContinuousOn f (Q n)) :
    example_10_4 f = ∫ z in Q n, f z := by
  have m := (example_10_4_closed (n := n)).measurableSet
  have H := (integrable_indicator_iff (μ := volume) m).mpr (C.integrableOn_compact example_10_4_compact)
  rw [example_10_4, definition_10_1_integral,← definition_10_3_cell H.integrableOn,
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx =>
      Set.indicator_of_notMem (show x ∉ Q n from fun h => hx (example_10_4_cube h)) f),integral_indicator m]
noncomputable abbrev SimplexVolumeAgreement := @example_10_4_measure

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
