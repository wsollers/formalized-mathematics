import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Simplex
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.PolarChange

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open Finset MeasureTheory
local notation "R" n:max => Fin n → ℝ
local notation "Q" => example_10_4_simplex
variable {n : ℕ} {u x : R n}

def exercise_10_12 (u : R n) (i : Fin n) := u i * ∏ j ∈ Finset.Iio i, (1-u j)
noncomputable abbrev CubeSimplexCoordinates := @exercise_10_12

def exercise_10_12_inverse (x : R n) (i : Fin n) := x i / (1 - ∑ j ∈ Finset.Iio i, x j)
noncomputable abbrev CubeSimplexInverse := @exercise_10_12_inverse

local notation "T" => exercise_10_12
local notation "U" => exercise_10_12_inverse

theorem helper_prefix_sum (u : R n) (s : Finset (Fin n))
    (l : ∀ i ∈ s, Finset.Iio i ⊆ s) :
    ∑ i ∈ s, T u i = 1 - ∏ i ∈ s, (1-u i) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert i s h ih =>
    have a : i ∉ s := fun e => (h i e).false
    have e : Finset.Iio i = s := by
      ext j
      constructor
      · intro b
        exact (mem_insert.mp (l i (mem_insert_self _ _) b)).resolve_left (mem_Iio.mp b).ne
      exact fun b => mem_Iio.mpr (h j b)
    have b : ∀ j ∈ s, Finset.Iio j ⊆ s := by
      intro j hj
      rw [← e]
      exact fun k hk => mem_Iio.mpr ((mem_Iio.mp hk).trans (h j hj))
    rw [sum_insert a,prod_insert a,ih b,exercise_10_12,e]
    ring
noncomputable abbrev PrefixMassBalance := @helper_prefix_sum

theorem exercise_10_12_sum (u : R n) :
    ∑ i, T u i = 1 - ∏ i, (1-u i) :=
  helper_prefix_sum u _ (fun _ _ => subset_univ _)
noncomputable abbrev AllocatedMass := @exercise_10_12_sum

theorem helper_remaining (u : R n) (i : Fin n) :
    1 - ∑ j ∈ Finset.Iio i, T u j = ∏ j ∈ Finset.Iio i, (1-u j) := by
  rw [helper_prefix_sum,sub_sub_cancel]
  exact fun j h k b => mem_Iio.mpr ((mem_Iio.mp b).trans (mem_Iio.mp h))
noncomputable abbrev UnallocatedMass := @helper_remaining

theorem helper_mass_bound (h : x ∈ Q n) (i : Fin n) :
    x i ≤ 1 - ∑ j ∈ Finset.Iio i, x j := by
  rw [le_sub_iff_add_le,add_sum_Iio_eq_sum_Iic]
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => h.1 j)).trans h.2
noncomputable abbrev SimplexCoordinateBound := @helper_mass_bound

theorem exercise_10_12_right (h : x ∈ Q n) : T (U x) = x := by
  funext i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have a := helper_remaining (U x) i
    rw [sum_congr rfl (fun j hj => ih j (mem_Iio.mp hj))] at a
    rw [exercise_10_12,← a,exercise_10_12_inverse]
    by_cases e : 1 - ∑ j ∈ Finset.Iio i, x j = 0
    · have b := helper_mass_bound h i
      rw [e] at b
      simp [le_antisymm b (h.1 i)]
    exact div_mul_cancel₀ _ e
noncomputable abbrev SimplexRightInverse := @exercise_10_12_right

theorem exercise_10_12_image :
    T '' Set.Icc (0 : R n) 1 = Q n := by
  ext x
  constructor
  · rintro ⟨u,h,rfl⟩
    have b (i : Fin n) : 0 ≤ 1-u i := sub_nonneg.mpr (h.2 i)
    refine ⟨fun i => mul_nonneg (h.1 i) (prod_nonneg (fun j _ => b j)),?_⟩
    rw [exercise_10_12_sum]
    exact sub_le_self _ (prod_nonneg fun j _ => b j)
  intro h
  refine ⟨U x,⟨fun i => div_nonneg (h.1 i) ((h.1 i).trans (helper_mass_bound h i)),?_⟩,
    exercise_10_12_right h⟩
  intro i
  have b := helper_mass_bound h i
  rcases ((show 0 ≤ x i from h.1 i).trans b).eq_or_lt with e|e
  · simp [exercise_10_12_inverse,← e]
  exact (div_le_one e).mpr b
noncomputable abbrev CubeOntoSimplex := @exercise_10_12_image

theorem exercise_10_12_left (h : u ∈ interior (Set.Icc (0 : R n) 1)) : U (T u) = u := by
  rw [show Set.Icc (0 : R n) 1 = Set.univ.pi (fun _ => Set.Icc (0:ℝ) 1) by
    ext y; simp; rfl,interior_pi_set (Set.finite_univ)] at h
  have b (j : Fin n) : u j ∈ Set.Ioo (0:ℝ) 1 := by simpa only [interior_Icc] using h j (Set.mem_univ _)
  funext i
  rw [exercise_10_12_inverse,helper_remaining,exercise_10_12]
  have p : 0 < ∏ j ∈ Finset.Iio i, (1-u j) :=
    prod_pos fun j _ => sub_pos.mpr (b j).2
  exact mul_div_cancel_right₀ _ p.ne'
noncomputable abbrev CubeInteriorLeftInverse := @exercise_10_12_left

theorem exercise_10_12_injective : Set.InjOn T (interior (Set.Icc (0 : R n) 1)) :=
  fun _ h _ k e => (exercise_10_12_left h).symm.trans ((congrArg U e).trans (exercise_10_12_left k))
noncomputable abbrev CubeInteriorInjective := @exercise_10_12_injective

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
