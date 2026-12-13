import Rudin.PrinciplesOfMathematicalAnalysis.Chapter06.VectorIntegral

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter06
open Filter Topology Set
noncomputable section
variable {a b c x y z m M ε : ℝ} {f g α β : ℝ → ℝ}
  {P Q : List ℝ} {W V : ℝ → ℝ → ℝ}

variable {V : Type*} [NormedAddCommGroup V] {γ : ℝ → V}

def definition_6_26 (γ : ℝ → V) (a b : ℝ) : Prop := a ≤ b ∧ ContinuousOn γ (Icc a b)
noncomputable abbrev ParametrizedCurve := @definition_6_26

def definition_6_26_arc (γ : ℝ → V) (a b : ℝ) : Prop :=
  ParametrizedCurve γ a b ∧ InjOn γ (Icc a b)
noncomputable abbrev SimpleArc := @definition_6_26_arc

def definition_6_26_closed (γ : ℝ → V) (a b : ℝ) : Prop :=
  ParametrizedCurve γ a b ∧ γ a = γ b
noncomputable abbrev ClosedCurve := @definition_6_26_closed

def definition_6_26_polygon (γ : ℝ → V) (a b : ℝ) (P : List ℝ) :=
  CellSum P (fun x y => ‖γ y-γ x‖) a b
noncomputable abbrev PolygonalLength := @definition_6_26_polygon

def definition_6_26_rectifiable (γ : ℝ → V) (a b : ℝ) : Prop :=
  ParametrizedCurve γ a b ∧ BddAbove (range (PolygonalLength γ a b))
noncomputable abbrev Rectifiable := @definition_6_26_rectifiable

def definition_6_26_length (γ : ℝ → V) (a b : ℝ) :=
  sSup (range (PolygonalLength γ a b))
noncomputable abbrev CurveLength := @definition_6_26_length

theorem definition_6_26_refine (γ : ℝ → V) (H : Refines a b Q P) :
    PolygonalLength γ a b P ≤ PolygonalLength γ a b Q := by
  apply helper_refine
  · intro x t y _ _ _ _
    rw [add_comm]
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  intro t ht l r
  have A := H (show t ∈ PartitionVertices a b P from Or.inr (Or.inr ⟨ht,l,r⟩))
  exact ((A.resolve_left l.ne').resolve_left r.ne).1
noncomputable abbrev RefinementIncreasesPolygonalLength := @definition_6_26_refine

theorem definition_6_26_lub (H : Rectifiable γ a b) :
    IsLUB (range (PolygonalLength γ a b)) (CurveLength γ a b) :=
  isLUB_csSup (range_nonempty _) H.2
noncomputable abbrev LengthAsLeastUpperBound := @definition_6_26_lub

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter06
