import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Square
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fin.Tuple.Sort

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open MeasureTheory Function
local notation "R" n:max => Fin n → ℝ
variable {k n : ℕ}
local notation "vec" i:max => (Pi.single i (1 : ℝ))
local notation "Q" => example_10_4_simplex

local notation "S" => definition_10_26_simplex
local notation "J" => definition_10_11_jacobian
local notation "F" => definition_10_11_integral



def remark_10_41_vertices (σ : Equiv.Perm (Fin k)) : Fin (k+1) → R k :=
  Fin.cons 0 fun i j => if i ≤ σ.symm j then 1 else 0
noncomputable abbrev StaircaseVertices := @remark_10_41_vertices
local notation "P" => remark_10_41_vertices

theorem remark_10_41_partial (σ : Equiv.Perm (Fin k)) (x : R k) (i : Fin k) :
    S (P σ) x (σ i) = ∑ j ∈ Finset.Iic i, x j := by
  simp [definition_10_26_simplex,remark_10_41_vertices,Finset.sum_apply]
  rw [← Finset.sum_filter]
  exact Finset.sum_congr (by ext; simp) (by simp)
noncomputable abbrev StaircasePartialSums := @remark_10_41_partial

theorem helper_prefix_injective (σ : Equiv.Perm (Fin k)) : Injective (S (P σ)) := by
  intro x y e
  funext i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have a := congrFun e (σ i)
    rw [remark_10_41_partial,remark_10_41_partial,← Finset.add_sum_erase _ x
      (Finset.mem_Iic.mpr le_rfl),← Finset.add_sum_erase _ y (Finset.mem_Iic.mpr le_rfl)] at a
    have b : ∑ j ∈ (Finset.Iic i).erase i, x j = ∑ j ∈ (Finset.Iic i).erase i, y j :=
      Finset.sum_congr rfl fun j hj => ih j (lt_of_le_of_ne (Finset.mem_Iic.mp
        (Finset.mem_erase.mp hj).2) (Finset.mem_erase.mp hj).1)
    rw [b] at a
    exact add_right_cancel a
noncomputable abbrev StaircaseInjective := @helper_prefix_injective

theorem remark_10_41_image (σ : Equiv.Perm (Fin k)) :
    S (P σ) '' Q k = {x : R k | x ∈ Icc 0 1 ∧ Monotone (x ∘ σ)} := by
  ext x
  constructor
  · rintro ⟨u,h,rfl⟩
    have l (i : Fin k) : 0 ≤ u i := h.1 i
    have b (i : Fin k) : S (P σ) u (σ i) ∈ Icc (0:ℝ) 1 := by
      rw [remark_10_41_partial]
      exact ⟨Finset.sum_nonneg (fun j _ => l j),
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => l i)).trans h.2⟩
    refine ⟨⟨fun i => ?_,fun i => ?_⟩,?_⟩
    · simpa using (b (σ.symm i)).1
    · simpa using (b (σ.symm i)).2
    intro i j e
    simp only [comp_apply,remark_10_41_partial]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Iic_subset_Iic.mpr e) (fun i _ _ => l i)
  rintro ⟨h,m⟩
  let f : Fin (k+1) → ℝ := Fin.cons 0 (x ∘ σ)
  let u : R k := fun i => f i.succ - f i.castSucc
  have z (i : Fin k) : ∑ j ∈ Finset.Iic i, u j = x (σ i) := by
    simpa [f,u] using Fin.sum_Iic_sub i f
  refine ⟨u,⟨?_,?_⟩,?_⟩
  · intro i
    apply sub_nonneg.mpr
    cases k with
    | zero => exact Fin.elim0 i
    | succ k =>
      cases i using Fin.cases with
      | zero => exact h.1 _
      | succ i =>
        simp only [f,Fin.castSucc_succ,Fin.cons_succ]
        exact m (Fin.castSucc_le_succ i)
  · cases k with
    | zero => simp
    | succ k =>
      have a := z (Fin.last k)
      rw [show Finset.Iic (Fin.last k) = Finset.univ by ext; simp [Fin.le_last]] at a
      exact a.trans_le (h.2 _)
  funext i
  obtain ⟨j,rfl⟩ := σ.surjective i
  rw [remark_10_41_partial,z]
noncomputable abbrev StaircaseImage := @remark_10_41_image

theorem remark_10_41_cover (k : ℕ) :
    (⋃ σ : Equiv.Perm (Fin k), S (P σ) '' Q k) = Icc 0 1 := by
  ext x
  simp only [remark_10_41_image,mem_iUnion,mem_setOf_eq]
  exact ⟨fun ⟨_,h,_⟩ => h,fun h => ⟨Tuple.sort x,h,Tuple.monotone_sort x⟩⟩
noncomputable abbrev UnitCubeTriangulation := @remark_10_41_cover

theorem helper_distinct_ae (k : ℕ) : ∀ᵐ x : R k ∂volume, Injective x := by
  have a (i j : Fin k) : ∀ᵐ x : R k ∂volume, x i = x j → i = j := by
    by_cases h : i = j
    · simp [h]
    let L : (R k) →ₗ[ℝ] ℝ := (ContinuousLinearMap.proj i : (R k) →L[ℝ] ℝ).toLinearMap -
      (ContinuousLinearMap.proj j : (R k) →L[ℝ] ℝ).toLinearMap
    have q : LinearMap.ker L ≠ ⊤ := by
      intro e
      have u : (vec i : R k) ∈ LinearMap.ker L := by rw [e]; trivial
      simp [LinearMap.mem_ker,L,Pi.single_apply,Ne.symm h] at u
    apply ae_iff.mpr
    exact measure_mono_null (fun x hx => LinearMap.mem_ker.mpr (sub_eq_zero.mpr
      (show x i = x j from by by_contra e; exact hx (fun t => (e t).elim))))
      (Measure.addHaar_submodule volume _ q)
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (a i))] with x h
  exact fun i j => h i j
noncomputable abbrev DistinctCoordinatesAlmostEverywhere := @helper_distinct_ae

theorem remark_10_41_overlap {σ τ : Equiv.Perm (Fin k)} (e : σ ≠ τ) :
    AEDisjoint volume (S (P σ) '' Q k) (S (P τ) '' Q k) := by
  rw [remark_10_41_image,remark_10_41_image]
  change volume _ = 0
  apply measure_mono_null _ (ae_iff.mp (helper_distinct_ae k))
  intro x a h
  exact e (Equiv.ext fun i => h (congrFun (Tuple.unique_monotone a.1.2 a.2.2) i))
noncomputable abbrev NullStaircaseOverlap := @remark_10_41_overlap

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
