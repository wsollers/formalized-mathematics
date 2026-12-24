import Tao.Analysis2.Chapter07.OuterProperties
import Tao.Analysis2.Chapter07.FiniteBoxCover
import Tao.Analysis2.Chapter01.HeineBorel
import Tao.Analysis2.Chapter01.FiniteSubcovers
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Bornology.Constructions
import Mathlib.Tactic.FunProp

/-! Proposition 7.2.6, PDFs 163–166. Enlarge all sides for the
upper bound. Compactness reduces the lower bound to (7.1). -/

namespace Tao.Analysis2.Chapter07

noncomputable section
open Filter Set Topology
open scoped ENNReal

variable {n : ℕ} {J : Type}

def adjustedCost (B : BoxData n) (c ε : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (∏ i, ((B.hi i + c * ε) - (B.lo i - c * ε)))

theorem p163_l44 (B : BoxData n) (c : ℝ) :
    Tendsto (adjustedCost B c) (𝓝[>] (0 : ℝ)) (𝓝 (cost B)) := by
  have hc : Continuous (adjustedCost B c) := by
    unfold adjustedCost
    exact ENNReal.continuous_ofReal.comp (show Continuous (fun ε : ℝ =>
      ∏ i, (B.hi i + c * ε - (B.lo i - c * ε))) by fun_prop)
  have he : adjustedCost B c 0 = cost B := by
    simp [adjustedCost,cost,boxVolume,definition_7_2_1_volume]
  rw [← he]
  exact (hc.tendsto _).mono_left nhdsWithin_le_nhds

abbrev AdjustedVolumeLimit := @p163_l44

theorem p163_l31 (B : BoxData n) : outer (closedBox B) ≤ cost B := by
  apply ge_of_tendsto (p163_l44 B 1)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have he : 0 < ε := hε
  let C : BoxData n := ⟨fun i => B.lo i - 1 * ε,fun i => B.hi i + 1 * ε,
    fun i => by linarith [B.ordered i]⟩
  apply outer_le_single C
  intro x hx i
  change B.lo i - 1 * ε < x i ∧ x i < B.hi i + 1 * ε
  constructor <;> linarith [hx.1 i,hx.2 i]

abbrev EnlargeClosedBox := @p163_l31

theorem p164_l03 [NeZero n] {B : BoxData n} {A : J → BoxData n}
    (hc : Covers A (closedBox B)) : ∃ F, finiteCover B A F := by
  have crit := (Chapter01.theorem_1_5_7 (closedBox B)).2.2
  have eq : Chapter01.supDistance (n := n) = dist :=
    funext fun x => funext (Chapter01.supDistance_eq_dist x)
  rw [eq,Chapter01.closedBridge,Chapter01.boundedBridge] at crit
  have hbd : Bornology.IsBounded (closedBox B) := by
    have h := Bornology.IsBounded.pi (S := fun i => Icc (B.lo i) (B.hi i))
      (fun _ => Metric.isBounded_Icc _ _)
    exact h.subset fun _ hx i _ => ⟨hx.1 i,hx.2 i⟩
  have hcompact := crit.mpr ⟨isClosed_Icc,hbd⟩
  exact Chapter01.theorem_1_5_8 (Chapter01.distLaws _) hcompact
    (fun j => inside (A j)) (fun j => (Chapter01.openBridge _).mpr (p161_l38 _)) hc

abbrev ReduceToFiniteBoxCover := @p164_l03

theorem p163_l54 [NeZero n] (B : BoxData n) : cost B ≤ outer (closedBox B) := by
  apply le_outer
  intro J hJ A hA
  obtain ⟨F,hF⟩ := p164_l03 hA
  have h : boxVolume B ≤ ∑ j ∈ F, boxVolume (A j) := by
    cases n with
    | zero => exact (NeZero.ne (0 : ℕ) rfl).elim
    | succ n => exact equation_7_1 hF
  have he := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => boxVolume_nonneg (A j))] at he
  exact he.trans (ENNReal.sum_le_tsum F)

abbrev ClosedBoxLowerBound := @p163_l54

theorem proposition_7_2_6 [NeZero n] (B : BoxData n) :
    outer (closedBox B) = cost B := le_antisymm (p163_l31 B) (p163_l54 B)

abbrev ClosedBoxOuterMeasure := @proposition_7_2_6

end

end Tao.Analysis2.Chapter07
