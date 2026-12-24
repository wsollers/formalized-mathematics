import Tao.Analysis2.Chapter06.Contraction

/-! Exercise 6.6.8 (PDF 149). The preliminary inference of
existence from completeness alone misses the nonemptiness
assumption of Theorem 6.6.4. The comparison estimate itself
was proved for any two given fixed points. -/

namespace Tao.Analysis2.Chapter06

noncomputable section

open Chapter01

theorem p149_l13_counterexample :
    ∃ (d : Empty → Empty → ℝ) (f g : Empty → Empty), MetricLaws d ∧ CompleteIn d ∧
      ContractionConstant d f (1/2) ∧ ContractionConstant d g (1/2) ∧
      (∀ x, d (f x) (g x) ≤ 1) ∧ (¬ ∃ x, FixedPoint f x) ∧ (¬ ∃ y, FixedPoint g y) := by
  let d := fun _ _ : Empty => (0:ℝ)
  have hd : MetricLaws d :=
    ⟨fun x => Empty.elim x,fun x => Empty.elim x,fun x => Empty.elim x,fun x => Empty.elim x,fun x => Empty.elim x⟩
  have hf : ContractionConstant d id (1/2) := ⟨by norm_num,by norm_num,fun x => Empty.elim x⟩
  exact ⟨d,id,id,hd,fun u => Empty.elim (u 0),hf,hf,fun x => Empty.elim x,
    fun ⟨x,_⟩ => Empty.elim x,fun ⟨y,_⟩ => Empty.elim y⟩

abbrev EmptySpaceMissingFixedPoints := p149_l13_counterexample

theorem p149_l13_corrected {X : Type*} {d : X → X → ℝ} {f g : X → X} {c c' ε : ℝ}
    (hd : MetricLaws d) (hne : Nonempty X) (hc : CompleteIn d)
    (hf : ContractionConstant d f c) (hg : ContractionConstant d g c')
    (hε : 0 < ε) (h : ∀ z, d (f z) (g z) ≤ ε) :
    (∃! x, FixedPoint f x) ∧ (∃! y, FixedPoint g y) ∧
      ∃ x y, FixedPoint f x ∧ FixedPoint g y ∧ d x y ≤ ε/(1-min c c') := by
  have hu := (theorem_6_6_4 hd ⟨_,hf⟩).2 hne hc
  have hv := (theorem_6_6_4 hd ⟨_,hg⟩).2 hne hc
  obtain ⟨x,hx⟩ := hu.exists
  obtain ⟨y,hy⟩ := hv.exists
  exact ⟨hu,hv,x,y,hx,hy,exercise_6_6_8 hd hf hg hx hy hε h⟩

abbrev FixedPointStabilityOnNonemptySpaces := @p149_l13_corrected

end

end Tao.Analysis2.Chapter06
