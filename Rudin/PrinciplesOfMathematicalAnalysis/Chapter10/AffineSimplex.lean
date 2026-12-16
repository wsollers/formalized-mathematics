import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Forms

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open MeasureTheory Function
local notation "R" n:max => Fin n → ℝ
variable {k n : ℕ}
local notation "vec" i:max => (Pi.single i (1 : ℝ))
local notation "Q" => example_10_4_simplex

def definition_10_26 {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    [Module ℝ X] [Module ℝ Y] (f : X → Y) : Prop :=
  ∃ A : X →ₗ[ℝ] Y, ∀ x, f x = f 0 + A x
noncomputable abbrev AffineMapping := @definition_10_26

theorem definition_10_26_unique {f g : (R k) → R n} (a : definition_10_26 f)
    (b : definition_10_26 g) (z : f 0 = g 0) (h : ∀ i : Fin k, f (vec i) = g (vec i)) : f = g := by
  obtain ⟨A,u⟩ := a
  obtain ⟨B,v⟩ := b
  have e (i : Fin k) : A (vec i) = B (vec i) := by
    have p := h i
    rwa [u,v,z,add_right_inj] at p
  funext x
  have s : ∑ i, x i • vec i = x := by
    funext j; simp [Finset.sum_apply,Pi.single_apply]
  rw [u,v,z,← s]
  simp [map_sum,e]
noncomputable abbrev AffineDetermination := @definition_10_26_unique

theorem definition_10_26_domain (x : R k) :
    x ∈ Q k ↔ ∃ a : R k, 0 ≤ a ∧ ∑ i, a i ≤ 1 ∧ x = ∑ i, a i • vec i := by
  have s (y : R k) : ∑ i, y i • vec i = y := by
    funext j; simp [Finset.sum_apply,Pi.single_apply]
  simp [s,example_10_4_simplex]
noncomputable abbrev StandardSimplexCoordinates := @definition_10_26_domain

def definition_10_26_simplex (p : Fin (k+1) → R n) (x : R k) : R n :=
  p 0 + ∑ i, x i • (p i.succ - p 0)
noncomputable abbrev OrientedAffineSimplex := @definition_10_26_simplex

local notation "S" => definition_10_26_simplex

theorem definition_10_26_vertices (p : Fin (k+1) → R n) :
    S p 0 = p 0 ∧ ∀ i : Fin k, S p (vec i) = p i.succ := by
  constructor
  · simp [definition_10_26_simplex]
  intro i
  simp [definition_10_26_simplex,Pi.single_apply,ite_smul]
noncomputable abbrev SimplexVertexValues := @definition_10_26_vertices

theorem definition_10_26_linear (p : Fin (k+1) → R n) :
    ∃ A : (R k) →ₗ[ℝ] (R n), (∀ x, S p x = p 0 + A x) ∧
      ∀ i, A (vec i) = p i.succ - p 0 := by
  let A : (R k) →ₗ[ℝ] (R n) :=
    { toFun := fun x => ∑ i, x i • (p i.succ - p 0)
      map_add' := by intros; simp [add_smul,Finset.sum_add_distrib]
      map_smul' := by intros; simp [mul_smul,Finset.smul_sum] }
  refine ⟨A,fun _ => rfl,fun i => ?_⟩
  simp [A,Pi.single_apply,ite_smul]
noncomputable abbrev SimplexLinearPart := @definition_10_26_linear

theorem definition_10_26_surface (p : Fin (k+1) → R n) :
    definition_10_10 (Q k) univ (S p) := by
  refine ⟨isOpen_univ,example_10_4_compact,mapsTo_univ _ _,univ,S p,isOpen_univ,
    subset_univ _,?_,fun _ _ => rfl⟩
  apply ContDiff.contDiffOn
  unfold definition_10_26_simplex
  fun_prop
noncomputable abbrev AffineSimplexSurface := @definition_10_26_surface

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
