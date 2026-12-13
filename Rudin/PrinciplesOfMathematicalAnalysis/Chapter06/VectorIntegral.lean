import Rudin.PrinciplesOfMathematicalAnalysis.Chapter06.Primitive
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter05.Vector

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter06
open Filter Topology Set
noncomputable section
variable {a b c x y z m M ε : ℝ} {f g α β : ℝ → ℝ}
  {P Q : List ℝ} {W V : ℝ → ℝ → ℝ}

variable {n : ℕ} {u v : ℝ → EuclideanSpace ℝ (Fin n)}

def definition_6_23 (u : ℝ → EuclideanSpace ℝ (Fin n)) (α : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ i, RSIntegrable (fun t => u t i) α a b
noncomputable abbrev VectorIntegrable := @definition_6_23

def definition_6_23_value (u : ℝ → EuclideanSpace ℝ (Fin n)) (α : ℝ → ℝ) (a b : ℝ) :
    EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i => RSIntegral (fun t => u t i) α a b)
noncomputable abbrev VectorIntegral := @definition_6_23_value

theorem vector_rules (H : VectorIntegrable u α a b) (K : VectorIntegrable v α a b) (m : ℝ) :
    VectorIntegrable (fun t => u t + v t) α a b ∧
    VectorIntegral (fun t => u t + v t) α a b = VectorIntegral u α a b + VectorIntegral v α a b ∧
    VectorIntegrable (fun t => m • u t) α a b ∧
    VectorIntegral (fun t => m • u t) α a b = m • VectorIntegral u α a b := by
  refine ⟨fun i => (theorem_6_12 (H i) (K i)).1,?_,fun i => (theorem_6_12_scale (H i) m).1,?_⟩
  · ext i; exact (theorem_6_12 (H i) (K i)).2
  ext i; exact (theorem_6_12_scale (H i) m).2
noncomputable abbrev VectorIntegralLinearity := @vector_rules

theorem definition_6_23_split (H : VectorIntegrable u α a b) (l : a ≤ c) (r : c ≤ b) :
    VectorIntegrable u α a c ∧ VectorIntegrable u α c b ∧
    VectorIntegral u α a c + VectorIntegral u α c b = VectorIntegral u α a b := by
  refine ⟨fun i => (theorem_6_12_c (H i) l r).1,fun i => (theorem_6_12_c (H i) l r).2.1,?_⟩
  ext i; exact (theorem_6_12_c (H i) l r).2.2
noncomputable abbrev VectorIntervalSubdivision := @definition_6_23_split

theorem definition_6_23_integrator (H : VectorIntegrable u α a b) (K : VectorIntegrable u β a b)
    (hc : 0 ≤ c) :
    VectorIntegrable u (fun t => α t + β t) a b ∧
    VectorIntegral u (fun t => α t + β t) a b = VectorIntegral u α a b + VectorIntegral u β a b ∧
    VectorIntegrable u (fun t => c*α t) a b ∧
    VectorIntegral u (fun t => c*α t) a b = c • VectorIntegral u α a b := by
  refine ⟨fun i => (theorem_6_12_e (H i) (K i)).1,?_,fun i => (theorem_6_12_positive (H i) hc).1,?_⟩
  · ext i; exact (theorem_6_12_e (H i) (K i)).2
  ext i; exact (theorem_6_12_positive (H i) hc).2
noncomputable abbrev VectorLinearityInIntegrator := @definition_6_23_integrator

theorem definition_6_23_product (H : VectorIntegrable u α a b) (K : RSIntegrable f α a b) :
    VectorIntegrable (fun t => f t • u t) α a b :=
  fun i => theorem_6_13 K (H i)
noncomputable abbrev IntegrableScalarTimesVector := @definition_6_23_product

theorem definition_6_23_density (A : MonotoneOn α (Icc a b))
    (C : ContinuousOn α (Icc a b)) (D : ∀ t ∈ Ioo a b, HasDerivAt α (f t) t)
    (K : RiemannIntegrable f a b) (B : ∀ i, BoundedOnInterval (fun t => u t i) a b) :
    (VectorIntegrable u α a b ↔ VectorIntegrable (fun t => f t • u t) id a b) ∧
    VectorIntegral u α a b = VectorIntegral (fun t => f t • u t) id a b := by
  have T (i : Fin n) := theorem_6_17 A C D K (B i)
  have E (i : Fin n) : (fun t => (f t • u t) i) = fun t => u t i*f t := by
    funext t; exact mul_comm _ _
  constructor
  · exact ⟨fun H i => by rw [E]; exact (T i).1.mp (H i),fun H i =>
      (T i).1.mpr (by rw [← E]; exact H i)⟩
  ext i
  change RSIntegral (fun t => u t i) α a b = RSIntegral (fun t => (f t • u t) i) id a b
  rw [E]
  exact (T i).2
noncomputable abbrev VectorDensityReduction := @definition_6_23_density

theorem definition_6_23_primitive (H : VectorIntegrable u id a b) :
    ContinuousOn (fun t => VectorIntegral u id a t) (Icc a b) ∧
    ∀ x ∈ Icc a b, ContinuousWithinAt u (Icc a b) x →
      HasDerivWithinAt (fun t => VectorIntegral u id a t) (u x) (Icc a b) x := by
  let e := PiLp.homeomorph 2 (fun _ : Fin n => ℝ)
  constructor
  · have T : ContinuousOn (fun t i => IntegralPrimitive (fun y => u y i) a t) (Icc a b) :=
      continuousOn_pi.mpr fun i => (theorem_6_20 (H i)).continuousOn
    exact e.symm.continuous.comp_continuousOn T
  intro x hx C
  apply Chapter05.remark_5_16_components.mpr
  intro i
  exact theorem_6_20_deriv (H i) hx
    ((continuous_apply i).continuousAt.comp_continuousWithinAt
      (e.continuous.continuousAt.comp_continuousWithinAt C))
noncomputable abbrev VectorPrimitiveDerivative := @definition_6_23_primitive

theorem theorem_6_24 (H : VectorIntegrable u id a b) (C : ContinuousOn v (Icc a b))
    (D : ∀ t ∈ Ioo a b, HasDerivAt v (u t) t) :
    VectorIntegral u id a b = v b-v a := by
  ext i
  apply theorem_6_21 (H i)
  · exact (continuous_apply i).comp_continuousOn
      ((PiLp.homeomorph 2 (fun _ : Fin n => ℝ)).continuous.comp_continuousOn C)
  intro t ht
  rw [← hasDerivWithinAt_univ]
  exact Chapter05.remark_5_16_components.mp (D t ht).hasDerivWithinAt i
noncomputable abbrev VectorFundamentalTheorem := @theorem_6_24

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter06
