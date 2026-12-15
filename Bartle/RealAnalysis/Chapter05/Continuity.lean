import Bartle.RealAnalysis.Chapter04.LimitExercises
import Bartle.RealAnalysis.Chapter04.Squeeze

/-! §5.1. Continuity sees the entire domain, including the center. -/
namespace Bartle.RealAnalysis.Chapter05
noncomputable section
open Set Filter Topology Chapter03 Chapter04 Real

variable {A B : Set ℝ} {c L : ℝ} {f g : ℝ → ℝ}

theorem definition_5_1_1 (_ : c ∈ A) : ContinuousWithinAt f A c ↔
    ∀ ε > 0, ∃ δ > 0, ∀ x ∈ A, |x-c| < δ → |f x-f c| < ε := by
  simp only [Metric.continuousWithinAt_iff, Real.dist_eq]

abbrev p132_l29 (f : ℝ → ℝ) (A : Set ℝ) (c : ℝ) :=
  c ∈ A ∧ ¬ ContinuousWithinAt f A c

theorem theorem_5_1_2 (hc : c ∈ A) : ContinuousWithinAt f A c ↔
    ∀ ε > 0, ∃ δ > 0, f '' (A ∩ Metric.ball c δ) ⊆ Metric.ball (f c) ε := by
  rw [definition_5_1_1 hc]
  simp only [subset_def, Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    mem_inter_iff, Metric.mem_ball, Real.dist_eq]
  grind

theorem figure_5_1_1 (hc : c ∈ A) (h : ContinuousWithinAt f A c) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, MapsTo f (A ∩ Metric.ball c δ) (Metric.ball (f c) ε) := by
  obtain ⟨δ,hd,H⟩ := (theorem_5_1_2 hc).mp h ε he
  exact ⟨δ,hd,fun x hx => H ⟨x,hx,rfl⟩⟩

theorem puncture : ContinuousWithinAt f A c ↔ Has A c f (f c) := by
  refine ⟨fun h => h.mono diff_subset, fun h => ?_⟩
  rw [Metric.continuousWithinAt_iff]
  intro ε he
  obtain ⟨δ,hd,H⟩ := radius.mp h ε he
  refine ⟨δ,hd,fun x hx ht => ?_⟩
  rcases eq_or_ne x c with rfl|ne
  · simpa using he
  · simpa [Real.dist_eq] using H x hx ne (by simpa [Real.dist_eq] using ht)

theorem full : ContinuousAt f c ↔ Has univ c f (f c) :=
  (continuousWithinAt_univ f c).symm.trans puncture

theorem p132_l55 (_ : c ∈ A) (_ : Accum A c) :
    ContinuousWithinAt f A c ↔ Has A c f (f c) := puncture

theorem p133_l03 (h : Accum A c) : (c ∈ A ∧ ContinuousWithinAt f A c) ↔
    c ∈ A ∧ ∃ L, Has A c f L ∧ f c = L := by
  exact ⟨fun ⟨hc,t⟩ => ⟨hc,f c,(p132_l55 hc h).mp t,rfl⟩,
    fun ⟨hc,_,t,e⟩ => ⟨hc,(p132_l55 hc h).mpr (e.symm ▸ t)⟩⟩

theorem p133_l13 (hc : c ∈ A) (h : ¬ Accum A c) :
    (∃ δ > 0, A ∩ Metric.ball c δ = {c}) ∧ ∀ f : ℝ → ℝ, ContinuousWithinAt f A c := by
  refine ⟨?_,fun f => puncture.mpr (p109_l47 h _ _)⟩
  rw [definition_4_1_1] at h
  push Not at h
  obtain ⟨δ,hd,H⟩ := h
  refine ⟨δ,hd,Subset.antisymm (fun x hx => ?_) (singleton_subset_iff.mpr
    ⟨hc,Metric.mem_ball_self hd⟩)⟩
  by_contra ne
  exact (H x hx.1 ne).not_gt (by simpa [Metric.mem_ball,Real.dist_eq] using hx.2)

theorem theorem_5_1_3 (hc : c ∈ A) : ContinuousWithinAt f A c ↔
    ∀ u : SeqR, (∀ n ≥ 1, u n ∈ A) → Lim u c → Lim (f ∘ u) (f c) := by
  refine ⟨fun u₀ u p t => u₀.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    _ t ((eventually_ge_atTop 1).mono p)),fun H => ?_⟩
  by_cases h : Accum A c
  · exact puncture.mpr ((theorem_4_1_8 h).mpr fun u hu => H u (fun n hn => (hu.2 n hn).1) hu.1)
  · exact (p133_l13 hc h).2 f

theorem theorem_5_1_4 (hc : c ∈ A) : ¬ ContinuousWithinAt f A c ↔
    ∃ u : SeqR, (∀ n ≥ 1, u n ∈ A) ∧ Lim u c ∧ ¬ Lim (f ∘ u) (f c) := by
  simp only [theorem_5_1_3 hc,_root_.not_imp,not_forall,exists_prop]

abbrev definition_5_1_5 (f : ℝ → ℝ) (A B : Set ℝ) :=
  B ⊆ A ∧ ∀ c ∈ B, ContinuousWithinAt f A c

theorem p133_l36 : definition_5_1_5 f A A ↔ ContinuousOn f A := by
  simp [definition_5_1_5,ContinuousOn]

theorem example_5_1_6_a (b : ℝ) : Continuous (fun _ : ℝ => b) := continuous_const
theorem example_5_1_6_b : Continuous (fun x : ℝ => x) := continuous_id
theorem example_5_1_6_c : Continuous (fun x : ℝ => x^2) := continuous_id.pow 2
theorem example_5_1_6_d : ContinuousOn (fun x : ℝ => 1/x) (Ioi 0) :=
  continuousOn_const.div continuousOn_id fun _ hx => ne_of_gt hx
theorem example_5_1_6_e : (0:ℝ) ∉ Ioi 0 ∧ NoLimit (Ioi 0) 0 (fun x => 1/x) :=
  ⟨by simp,example_4_1_10_a⟩
theorem example_5_1_6_f : Real.sign 0 = 0 ∧ ¬ ContinuousAt Real.sign 0 :=
  ⟨Real.sign_zero,fun h => example_4_1_10_b ⟨_,full.mp h⟩⟩
theorem p134_l23 (h : c ≠ 0) : ContinuousAt Real.sign c := by
  apply tendsto_nhds_of_eventually_eq
  rcases h.lt_or_gt with l|r
  · filter_upwards [gt_mem_nhds l] with x hx using (Real.sign_of_neg hx).trans (Real.sign_of_neg l).symm
  · filter_upwards [lt_mem_nhds r] with x hx using (Real.sign_of_pos hx).trans (Real.sign_of_pos r).symm

theorem fill : ContinuousWithinAt (Function.update f c L) (insert c A) c ↔ Has A c f L := by
  have e : insert c A \ {c} = A \ {c} := by ext; simp
  rw [puncture,Function.update_self,← p110_l35 (A := insert c A),e,p110_l35]
  exact p110_l34 fun x hx => Function.update_of_ne hx.2 _ _

theorem remark_5_1_7_a (hc : c ∉ A) (h : Has A c f L) :
    EqOn (Function.update f c L) f A ∧ ContinuousWithinAt (Function.update f c L) (insert c A) c :=
  ⟨fun _ hx => Function.update_of_ne (ne_of_mem_of_not_mem hx hc) _ _,fill.mpr h⟩

theorem remark_5_1_7_b (h : NoLimit A c f) (L : ℝ) :
    ¬ ContinuousWithinAt (Function.update f c L) (insert c A) c :=
  fun t => h ⟨L,fill.mp t⟩

theorem example_5_1_8_a (L : ℝ) : ¬ ContinuousAt (Function.update waves 0 L) 0 := by
  simpa using remark_5_1_7_b example_4_1_10_c L

theorem example_5_1_8_b : ContinuousAt (fun x : ℝ => x*sin (1/x)) 0 := by
  apply full.mpr
  rw [← p110_l35]
  simpa [Set.compl_eq_univ_sdiff] using example_4_2_8_f

theorem figure_5_1_3 (x : ℝ) (n : ℕ) :
    |x*waves x| ≤ |x| ∧ (-x)*waves (-x) = x*waves x ∧ zeroPhase n*waves (zeroPhase n) = 0 :=
  ⟨abs_le.mpr (p122_l05 x),by simp [waves],by rw [p115_l40.2,mul_zero]⟩

abbrev RelativeContinuity := @definition_5_1_1
abbrev DiscontinuousAt := @p132_l29
abbrev NeighborhoodInclusion := @theorem_5_1_2
abbrev GraphStrip := @figure_5_1_1
abbrev ValueEqualsLimit := @p132_l55
abbrev ThreeConditions := @p133_l03
abbrev IsolatedContinuity := @p133_l13
abbrev SequentialContinuity := @theorem_5_1_3
abbrev DiscontinuitySequence := @theorem_5_1_4
abbrev ContinuousAtMembers := @definition_5_1_5
abbrev WholeDomain := @p133_l36
abbrev ConstantContinuous := @example_5_1_6_a
abbrev IdentityContinuous := @example_5_1_6_b
abbrev SquareContinuous := @example_5_1_6_c
abbrev ReciprocalContinuity := @example_5_1_6_d
abbrev ReciprocalMissingZero := @example_5_1_6_e
abbrev SignAtZero := @example_5_1_6_f
abbrev SignAwayFromZero := @p134_l23
abbrev RemovableHole := @remark_5_1_7_a
abbrev NoRepair := @remark_5_1_7_b
abbrev SineHole := @example_5_1_8_a
abbrev DampedExtension := @example_5_1_8_b
abbrev DampedGraph := @figure_5_1_3

end
end Bartle.RealAnalysis.Chapter05
