import Bruckner.ElementaryRealAnalysis.Chapter13.MetricContinuityPlane
import Mathlib.Topology.MetricSpace.HausdorffAlexandroff
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.Order.IntermediateValue

/-! Note 316. Extend the two coordinates of a Cantor surjection without
leaving the unit square. An injective filling would have a continuous
real-valued left inverse; two arcs with exchanged endpoints
then contradict the intermediate value theorem. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Chapter11 Set

abbrev PlaneUnitSquare : Set (Rn 2) :=
  {z | z 0 ∈ Icc (0 : ℝ) 1 ∧ z 1 ∈ Icc (0 : ℝ) 1}

private theorem extendCantorCoordinate (f : cantorSet → unitInterval) (hf : Continuous f) :
    ∃ g : C(ℝ, ℝ), (∀ t, g t ∈ Icc (0 : ℝ) 1) ∧ ∀ x : cantorSet, g x = (f x).val := by
  let F : C(cantorSet, ℝ) := ⟨fun x => (f x).val, continuous_subtype_val.comp hf⟩
  obtain ⟨g, hmem, he⟩ := F.exists_restrict_eq_forall_mem_of_closed
    (t := Icc (0 : ℝ) 1) (fun x => (f x).property) ⟨0, le_rfl, zero_le_one⟩ isClosed_cantorSet
  exact ⟨g, hmem, fun x => DFunLike.congr_fun he x⟩

theorem note_316 :
    ∃ γ : unitInterval → Rn 2, ContinuousPlaneCurve γ ∧ range γ = PlaneUnitSquare := by
  obtain ⟨f, hf, hs⟩ := exists_nat_bool_continuous_surjective_of_compact
    (unitInterval × unitInterval)
  let F := f ∘ cantorSetHomeomorphNatToBool
  have hF : Continuous F := hf.comp cantorSetHomeomorphNatToBool.continuous
  have hsur : Function.Surjective F := hs.comp cantorSetHomeomorphNatToBool.surjective
  obtain ⟨g, hg, eg⟩ := extendCantorCoordinate (fun t => (F t).1) hF.fst
  obtain ⟨h, hh, eh⟩ := extendCantorCoordinate (fun t => (F t).2) hF.snd
  refine ⟨fun t => !₂[g t, h t], (exercise_13_6_12 _ _).mpr
    ⟨g.continuous.comp continuous_subtype_val, h.continuous.comp continuous_subtype_val⟩, ?_⟩
  apply Set.Subset.antisymm
  · rintro _ ⟨t, rfl⟩
    exact ⟨hg t, hh t⟩
  · intro z hz
    obtain ⟨x, hx⟩ := hsur (⟨z 0, hz.1⟩, ⟨z 1, hz.2⟩)
    refine ⟨⟨x.val, cantorSet_subset_unitInterval x.property⟩, ?_⟩
    apply PiLp.ext
    intro i
    fin_cases i
    · exact (eg x).trans (congrArg (fun p : unitInterval × unitInterval => p.1.val) hx)
    · exact (eh x).trans (congrArg (fun p : unitInterval × unitInterval => p.2.val) hx)

abbrev ContinuousCurveFillingTheWholeSquare := note_316

private theorem equalValuesOnOpposingPaths (h : C(Rn 2, ℝ)) :
    ∃ t ∈ Icc (0 : ℝ) 1, h !₂[t, t * (1 - t)] = h !₂[1 - t, 0] := by
  let p (t : ℝ) : Rn 2 := !₂[t, t * (1 - t)]
  let q (t : ℝ) : Rn 2 := !₂[1 - t, 0]
  have hp : Continuous p := (exercise_13_6_12_general _ _).mpr
    ⟨continuous_id, continuous_id.mul (continuous_const.sub continuous_id)⟩
  have hq : Continuous q := (exercise_13_6_12_general _ _).mpr
    ⟨continuous_const.sub continuous_id, continuous_const⟩
  let r (t : ℝ) := h (p t) - h (q t)
  have hr : Continuous r := (h.continuous.comp hp).sub (h.continuous.comp hq)
  have he : r 1 = -r 0 := by simp [r, p, q, neg_sub]
  have hz : (0 : ℝ) ∈ r '' Icc (0 : ℝ) 1 := by
    rcases le_total (r 0) 0 with h₀ | h₀
    · exact intermediate_value_Icc zero_le_one hr.continuousOn ⟨h₀, by linarith⟩
    · exact intermediate_value_Icc' zero_le_one hr.continuousOn ⟨by linarith, h₀⟩
  obtain ⟨t, ht, et⟩ := hz
  exact ⟨t, ht, sub_eq_zero.mp et⟩

theorem note_316_injective {γ : unitInterval → Rn 2} (hc : ContinuousPlaneCurve γ)
    (hi : Function.Injective γ) : ¬ PlaneUnitSquare ⊆ range γ := by
  intro hfill
  let v : C(unitInterval, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨h, he⟩ := v.exists_extension' ((show Continuous γ from hc).isClosedEmbedding hi)
  have hinj : InjOn h PlaneUnitSquare := by
    intro x hx y hy hxy
    obtain ⟨s, rfl⟩ := hfill hx
    obtain ⟨t, rfl⟩ := hfill hy
    have he' : s.val = t.val :=
      (congrFun he s).symm.trans (hxy.trans (congrFun he t))
    exact congrArg γ (Subtype.ext he')
  obtain ⟨t, ht, et⟩ := equalValuesOnOpposingPaths h
  have hp : (!₂[t, t * (1 - t)] : Rn 2) ∈ PlaneUnitSquare := by
    refine ⟨ht, mul_nonneg ht.1 (sub_nonneg.mpr ht.2), ?_⟩
    change t * (1 - t) ≤ 1
    nlinarith [sq_nonneg t, ht.2]
  have hq : (!₂[1 - t, 0] : Rn 2) ∈ PlaneUnitSquare :=
    ⟨⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩, le_rfl, zero_le_one⟩
  have e := hinj hp hq et
  have e₀ : t = 1 - t := congrArg (fun z : Rn 2 => z 0) e
  have e₁ : t * (1 - t) = 0 := congrArg (fun z : Rn 2 => z 1) e
  rcases mul_eq_zero.mp e₁ with h₁ | h₁ <;> linarith

abbrev InjectiveContinuousCurveCannotContainTheUnitSquare := @note_316_injective

theorem note_316_repetition :
    ∃ γ : unitInterval → Rn 2, ContinuousPlaneCurve γ ∧ ¬ Function.Injective γ := by
  obtain ⟨γ, hc, he⟩ := note_316
  exact ⟨γ, hc, fun hi => note_316_injective hc hi he.ge⟩

abbrev ContinuousCurvesMayRepeatPoints := note_316_repetition

end Bruckner.ElementaryRealAnalysis.Chapter13
