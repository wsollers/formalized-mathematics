import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Primitive
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open Function
local notation "R" n:max => Fin n → ℝ
local notation "vec" i:max => (Pi.single i (1:ℝ))
variable {n m : ℕ}

def definition_10_6 (i j : Fin n) : (R n) ≃L[ℝ] (R n) where
  toFun x k := x (Equiv.swap i j k)
  invFun x k := x (Equiv.swap i j k)
  left_inv x := funext fun k => by simp
  right_inv x := funext fun k => by simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := continuous_pi fun _ => continuous_apply _
  continuous_invFun := continuous_pi fun _ => continuous_apply _
noncomputable abbrev BasisFlip := @definition_10_6

theorem definition_10_6_basis (i j k : Fin n) :
    definition_10_6 i j (vec k) = vec (Equiv.swap i j k) := by
  funext r
  change (Pi.single k (1:ℝ) : Fin n → ℝ) (Equiv.swap i j r) = _
  simp only [Pi.single_apply]
  simp [← Equiv.eq_symm_apply]
noncomputable abbrev FlipBasisAction := @definition_10_6_basis

theorem definition_10_6_coordinates (i j : Fin n) (x : R n) :
    definition_10_6 i j x = ∑ k, x k • vec (Equiv.swap i j k) := by
  have e : (∑ k, x k • vec k) = x := by
    funext k; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => arg 2; rw [← e]
  simp only [map_sum,map_smul,definition_10_6_basis]
noncomputable abbrev FlipCoordinates := @definition_10_6_coordinates

theorem definition_10_6_four (a b c d : ℝ) :
    definition_10_6 (1 : Fin 4) 3 ![a,b,c,d] = ![a,d,c,b] := by
  funext k; fin_cases k <;> rfl
noncomputable abbrev FlipSecondFourth := @definition_10_6_four

def definition_10_6_projection (n m : ℕ) : (R n) →ₗ[ℝ] (R n) where
  toFun x i := if i.val < m then x i else 0
  map_add' := by intro x y; funext i; simp; split <;> simp
  map_smul' := by intro c x; funext i; simp
noncomputable abbrev InitialProjection := @definition_10_6_projection

theorem definition_10_6_sum (m : ℕ) (x : R n) :
    definition_10_6_projection n m x = ∑ i : Fin n with i.val < m, x i • vec i := by
  funext i
  simp [definition_10_6_projection,Finset.sum_apply,Pi.single_apply]
noncomputable abbrev InitialCoordinateSum := @definition_10_6_sum

open Submodule
theorem definition_10_6_spaces (n m : ℕ) :
    let P := definition_10_6_projection n m
    P.comp P = P ∧
    LinearMap.range P = span ℝ {v | ∃ i : Fin n, i.val < m ∧ v = vec i} ∧
    LinearMap.ker P = span ℝ {v | ∃ i : Fin n, m ≤ i.val ∧ v = vec i} := by
  intro P
  refine ⟨?_,le_antisymm ?_ (span_le.mpr ?_),le_antisymm ?_ (span_le.mpr ?_)⟩
  · apply LinearMap.ext
    intro x
    funext i
    simp [P,definition_10_6_projection]; omega
  · rintro _ ⟨x,rfl⟩
    rw [definition_10_6_sum]
    exact sum_mem fun i hi => smul_mem _ _ (subset_span ⟨i,(Finset.mem_filter.mp hi).2,rfl⟩)
  · rintro v ⟨i,h,rfl⟩
    refine ⟨vec i,?_⟩
    funext j
    by_cases e : j = i
    · subst j; simp [P,definition_10_6_projection,h]
    simp [P,definition_10_6_projection,e]
  · intro v hv
    have e : v = ∑ i : Fin n with m ≤ i.val, v i • vec i := by
      funext i
      by_cases k : m ≤ i.val
      · simp [Finset.sum_apply,Pi.single_apply,k]
      have H := congrFun (LinearMap.mem_ker.mp hv) i
      simp [P,definition_10_6_projection,lt_of_not_ge k] at H
      simp [Finset.sum_apply,Pi.single_apply,k,H]
    rw [e]
    exact sum_mem fun i hi => smul_mem _ _ (subset_span ⟨i,(Finset.mem_filter.mp hi).2,rfl⟩)
  rintro v ⟨i,h,rfl⟩
  apply LinearMap.mem_ker.mpr
  funext j
  by_cases e : j = i
  · subst j; simp [P,definition_10_6_projection,not_lt.mpr h]
  simp [P,definition_10_6_projection,e]
noncomputable abbrev ProjectionRangeKernel := @definition_10_6_spaces

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
