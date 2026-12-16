import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.SmoothChains
import Mathlib.Analysis.Convex.Topology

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
variable {p : Fin (k+1) → R n}

variable {A : (Fin k → Fin n) → (R n) → ℝ}
local notation "V" => helper_vertices

def definition_10_31 (k : ℕ) := definition_10_29 (V (k+1))
noncomputable abbrev PositiveStandardBoundary := @definition_10_31

theorem definition_10_31_three (a b c : R 3) :
    definition_10_29 ![0,a,b,c] = [(1,![a,b,c]),(-1,![0,b,c]),
      (1,![0,a,c]),(-1,![0,a,b])] := by
  simp only [definition_10_29,List.ofFn_succ,List.ofFn_zero,Fin.val_zero,Fin.val_succ,
    List.cons.injEq,Prod.mk.injEq]
  norm_num
  <;> repeat' first | constructor | rfl | (funext i; fin_cases i <;> rfl)
noncomputable abbrev TetrahedralBoundary := @definition_10_31_three

theorem helper_simplex_dense (k : ℕ) : closure (interior (Q k)) = Q k := by
  have h : Convex ℝ (Q k) := by rw [example_10_4_tetrahedron]; exact convex_convexHull _ _
  let x : R k := fun _ => 1 / ((k:ℝ)+1)
  have m : 0 < 1 / ((k:ℝ)+1) := by positivity
  have b : ∑ i, x i < 1 := by
    simp [x,← mul_div_assoc]
    rw [← div_eq_mul_inv,div_lt_one (by positivity)]
    linarith
  have t : ∀ᶠ y in 𝓝 x, ∀ i, 0 < y i :=
    eventually_all.mpr fun i => (continuous_apply i).continuousAt.eventually (Ioi_mem_nhds m)
  have c : Continuous (fun y : R k => ∑ i, y i) := by fun_prop
  have u : x ∈ interior (Q k) := by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [t,c.continuousAt.eventually (Iio_mem_nhds b)] with y a d
    exact ⟨fun i => (a i).le,le_of_lt d⟩
  exact (h.closure_interior_eq_closure_of_nonempty_interior ⟨x,u⟩).trans
    example_10_4_closed.closure_eq
noncomputable abbrev DenseSimplexInterior := @helper_simplex_dense

theorem definition_10_31_closure {T : (R n) → R n} (h : InjOn T (Q n))
    (c : ∀ x ∈ Q n, ContDiffAt ℝ 2 T x)
    (p : ∀ x ∈ interior (Q n), 0 < (fderiv ℝ T x).det) :
    IsOpen (T '' interior (Q n)) ∧ closure (T '' interior (Q n)) = T '' Q n := by
  have t : ContinuousOn T (Q n) := fun x hx => (c x hx).continuousAt.continuousWithinAt
  have b : ContDiffOn ℝ 1 T (interior (Q n)) := fun x hx =>
    ((c x (interior_subset hx)).of_le (by norm_num : (1:WithTop (WithTop ℕ)) ≤ 2)).contDiffWithinAt
  refine ⟨(theorem_10_9_inverse isOpen_interior b (h.mono interior_subset)
    (fun x hx => (p x hx).ne')).1,Subset.antisymm
      (closure_minimal (image_mono interior_subset) (example_10_4_compact.image_of_continuousOn t).isClosed) ?_⟩
  rintro _ ⟨x,hx,rfl⟩
  have y : x ∈ closure (interior (Q n)) := by rwa [helper_simplex_dense]
  apply mem_closure_iff.mpr
  intro U hu u
  obtain ⟨O,b,g,l⟩ := mem_nhds_iff.mp ((c x hx).continuousAt.preimage_mem_nhds (hu.mem_nhds u))
  obtain ⟨z,s,j⟩ := mem_closure_iff.mp y O g l
  exact ⟨T z,b s,mem_image_of_mem T j⟩

noncomputable abbrev PositiveImageClosure := @definition_10_31_closure

def definition_10_31_image (T : (R (k+1)) → R (k+1)) :=
  definition_10_30_transform T (definition_10_31 k)
noncomputable abbrev PositiveImageBoundary := @definition_10_31_image

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
