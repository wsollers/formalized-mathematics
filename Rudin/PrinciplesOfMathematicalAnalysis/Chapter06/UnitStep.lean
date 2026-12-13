import Rudin.PrinciplesOfMathematicalAnalysis.Chapter06.IntegralProducts
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter06.Subdivision

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter06
open Filter Topology Set
noncomputable section
variable {a b c x y z m M ε : ℝ} {f g α β : ℝ → ℝ}
  {P Q : List ℝ} {W V : ℝ → ℝ → ℝ}

def definition_6_14 (t : ℝ) : ℝ := if t ≤ 0 then 0 else 1
noncomputable abbrev UnitStep := @definition_6_14

theorem definition_6_14_mono (c : ℝ) : Monotone (fun t => UnitStep (t-c)) := by
  intro x y l
  unfold UnitStep definition_6_14
  dsimp only
  split <;> split <;> linarith
noncomputable abbrev ShiftedStepIsMonotone := @definition_6_14_mono

theorem theorem_6_15_sums (f : ℝ → ℝ) (l : a < c) (p : c < y) (r : y < b) :
    UpperSum f (fun t => UnitStep (t-c)) [c,y] a b = CellSup f c y ∧
    LowerSum f (fun t => UnitStep (t-c)) [c,y] a b = CellInf f c y := by
  unfold UpperSum LowerSum definition_6_2_upper definition_6_2_lower
  simp only [helper_cons,if_pos (And.intro l (p.trans r)),if_pos (And.intro p r),
    if_neg (show ¬(a < y ∧ y < c) from fun h => p.not_gt h.2)]
  simp [CellSum,helper_sum,UnitStep,definition_6_14,sub_nonpos,l.le,p.not_ge,(p.trans r).not_ge]
noncomputable abbrev StepSumsOnOneRightCell := @theorem_6_15_sums

theorem theorem_6_15 (l : a < c) (r : c < b) (B : BoundedOnInterval f a b)
    (C : ContinuousWithinAt f (Icc a b) c) :
    RSIntegrable f (fun t => UnitStep (t-c)) a b ∧
    RSIntegral f (fun t => UnitStep (t-c)) a b = f c := by
  apply helper_bracket (l.trans r).le ((definition_6_14_mono c).monotoneOn _) B
  intro ε he
  obtain ⟨δ,hδ,D⟩ := Metric.continuousWithinAt_iff.mp C ε he
  obtain ⟨t,p,H⟩ := exists_between (lt_min r (lt_add_of_pos_right c hδ))
  obtain ⟨q,u⟩ := lt_min_iff.mp H
  have A (z : ℝ) (hz : z ∈ Icc c t) : f c-ε ≤ f z ∧ f z ≤ f c+ε := by
    have J := D (Icc_subset_Icc l.le q.le hz)
      (by rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hz.1)]; linarith [hz.2])
    rw [Real.dist_eq,abs_lt] at J
    constructor <;> linarith
  have T := helper_cell_bounds (f := f) p.le (fun z hz => (A z hz).1) (fun z hz => (A z hz).2)
  obtain ⟨X,Y⟩ := theorem_6_15_sums f l p q
  exact ⟨[c,t],X.trans_le T.2.2,T.1.trans_eq Y.symm⟩
noncomputable abbrev IntegralAgainstSingleJump := @theorem_6_15

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter06
