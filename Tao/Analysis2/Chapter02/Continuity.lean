import Tao.Analysis2.Chapter01.CompactExamples

/-! §2.1. Continuity, convergent sequences, inverse images and compositions (PDF 38–40). -/

namespace Tao.Analysis2.Chapter02

noncomputable section

open Chapter01 Filter Set Topology
open scoped Classical

variable {X Y Z : Type*} {d : X → X → ℝ} {ρ : Y → Y → ℝ} {σ : Z → Z → ℝ}
  {f : X → Y} {g : Y → Z} {x : X}

def definition_2_1_1_at (d : X → X → ℝ) (ρ : Y → Y → ℝ) (f : X → Y) (x : X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∀ y, d y x < δ → ρ (f y) (f x) < ε
abbrev ContinuousAtIn := @definition_2_1_1_at

def definition_2_1_1 (d : X → X → ℝ) (ρ : Y → Y → ℝ) (f : X → Y) : Prop :=
  ∀ x, ContinuousAtIn d ρ f x
abbrev ContinuousIn := @definition_2_1_1

abbrev remark_2_1_2 := @definition_2_1_1
abbrev ContinuousMapIn := @remark_2_1_2

theorem continuousAtBridge [PseudoMetricSpace X] [PseudoMetricSpace Y] :
    ContinuousAtIn dist dist f x ↔ ContinuousAt f x := Metric.continuousAt_iff.symm

theorem continuousBridge [PseudoMetricSpace X] [PseudoMetricSpace Y] :
    ContinuousIn dist dist f ↔ Continuous f := Metric.continuous_iff.symm

def PreservesLimitsAt (d : X → X → ℝ) (ρ : Y → Y → ℝ) (f : X → Y) (x : X) : Prop :=
  ∀ u : ℕ → X, ConvergesIn d 1 u x → ConvergesIn ρ 1 (f ∘ u) (f x)

theorem theorem_2_1_4 (hd : MetricLaws d) (hρ : MetricLaws ρ) (f : X → Y) (x : X) :
    (ContinuousAtIn d ρ f x ↔ PreservesLimitsAt d ρ f x) ∧
    (ContinuousAtIn d ρ f x ↔ ∀ V, OpenIn ρ V → f x ∈ V →
      ∃ U, OpenIn d U ∧ x ∈ U ∧ f '' U ⊆ V) := by
  constructor
  · constructor
    · intro hc u hu ε hε
      obtain ⟨δ, hδ, h⟩ := hc ε hε
      obtain ⟨N, hN, hbound⟩ := hu (δ / 2) (half_pos hδ)
      exact ⟨N, hN, fun n hn => (h _ ((hbound n hn).trans_lt (half_lt_self hδ))).le⟩
    · intro hp
      by_contra hc
      unfold ContinuousAtIn definition_2_1_1_at at hc
      push Not at hc
      obtain ⟨ε, hε, h⟩ := hc
      choose u hnear hfar using fun n : ℕ => h (1 / ((n : ℝ) + 1)) (by positivity)
      have hu : ConvergesIn d 1 u x := by
        intro δ hδ
        obtain ⟨N, hN⟩ := eventually_atTop.mp
          ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hδ))
        exact ⟨max N 1, by omega, fun n hn => (hnear n).le.trans (hN n (by omega)).le⟩
      obtain ⟨N, _, hN⟩ := hp u hu (ε / 2) (half_pos hε)
      exact (hfar N).not_gt ((hN N le_rfl).trans_lt (half_lt_self hε))
  · constructor
    · intro hc V ho hv
      obtain ⟨ε, hε, hb⟩ := (proposition_1_2_15_a hρ V).2.mp ho _ hv
      obtain ⟨δ, hδ, h⟩ := hc ε hε
      refine ⟨_, (proposition_1_2_15_c hd x δ hδ).1, (remark_1_2_4 hd x).2.1 δ hδ, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      exact hb (h y hy)
    · intro h ε hε
      obtain ⟨U, ho, hx, him⟩ := h _ (proposition_1_2_15_c hρ (f x) ε hε).1
        ((remark_1_2_4 hρ _).2.1 _ hε)
      obtain ⟨δ, hδ, hb⟩ := (proposition_1_2_15_a hd U).2.mp ho _ hx
      exact ⟨δ, hδ, fun y hy => him ⟨y, hb hy, rfl⟩⟩

abbrev PointwiseContinuityTests := @theorem_2_1_4
abbrev exercise_2_1_1 := @theorem_2_1_4
abbrev VerifyPointwiseContinuityTests := @exercise_2_1_1

theorem theorem_2_1_5 (hd : MetricLaws d) (hρ : MetricLaws ρ) (f : X → Y) :
    (ContinuousIn d ρ f ↔ ∀ x, PreservesLimitsAt d ρ f x) ∧
    (ContinuousIn d ρ f ↔ ∀ V, OpenIn ρ V → OpenIn d (f ⁻¹' V)) ∧
    (ContinuousIn d ρ f ↔ ∀ F, ClosedIn ρ F → ClosedIn d (f ⁻¹' F)) := by
  have hopen : ContinuousIn d ρ f ↔ ∀ V, OpenIn ρ V → OpenIn d (f ⁻¹' V) := by
    constructor
    · intro hc V ho
      apply (proposition_1_2_15_a hd _).2.mpr
      intro x hx
      obtain ⟨U, hu, hux, him⟩ := (theorem_2_1_4 hd hρ f x).2.mp (hc x) V ho hx
      obtain ⟨r, hr, hb⟩ := (proposition_1_2_15_a hd U).2.mp hu x hux
      exact ⟨r, hr, fun y hy => him ⟨y, hb hy, rfl⟩⟩
    · intro h x
      apply (theorem_2_1_4 hd hρ f x).2.mpr
      exact fun V ho hv => ⟨_, h V ho, hv, image_preimage_subset _ _⟩
  refine ⟨forall_congr' (fun x => (theorem_2_1_4 hd hρ f x).1), hopen, hopen.trans ?_⟩
  constructor
  · intro h F hc
    have ho := h Fᶜ ((proposition_1_2_15_e hρ Fᶜ).mpr (by rwa [compl_compl]))
    have hclosed := (proposition_1_2_15_e hd _).mp ho
    rwa [preimage_compl, compl_compl] at hclosed
  · intro h V ho
    exact (proposition_1_2_15_e hd _).mpr (h Vᶜ ((proposition_1_2_15_e hρ _).mp ho))

abbrev GlobalContinuityTests := @theorem_2_1_5
abbrev exercise_2_1_2 := @theorem_2_1_5
abbrev VerifyGlobalContinuityTests := @exercise_2_1_2

theorem remark_2_1_6 :
    (∃ (f : ℝ → ℝ) (V : Set ℝ), ContinuousIn RealDistance RealDistance f ∧
      OpenIn RealDistance V ∧ ¬ OpenIn RealDistance (f '' V)) ∧
    (∃ (f : ℝ → ℝ) (F : Set ℝ), ContinuousIn RealDistance RealDistance f ∧
      ClosedIn RealDistance F ∧ ¬ ClosedIn RealDistance (f '' F)) := by
  obtain ⟨f, V, hf, hv⟩ := exercise_1_5_4
  obtain ⟨g, F, hg, hF⟩ := exercise_1_5_5
  exact ⟨⟨f, V, continuousBridge.mpr hf, hv⟩, g, F, continuousBridge.mpr hg, hF⟩

abbrev ForwardImagesCanFail := remark_2_1_6

theorem corollary_2_1_7_a (hd : MetricLaws d) (hρ : MetricLaws ρ) (hσ : MetricLaws σ)
    (hf : ContinuousAtIn d ρ f x) (hg : ContinuousAtIn ρ σ g (f x)) :
    ContinuousAtIn d σ (g ∘ f) x := by
  apply (theorem_2_1_4 hd hσ _ _).1.mpr
  intro u hu
  exact (theorem_2_1_4 hρ hσ _ _).1.mp hg _ ((theorem_2_1_4 hd hρ _ _).1.mp hf _ hu)

abbrev ComposeContinuousAt := @corollary_2_1_7_a
abbrev exercise_2_1_3_a := @corollary_2_1_7_a
abbrev VerifyComposeContinuousAt := @exercise_2_1_3_a

theorem corollary_2_1_7_b (hd : MetricLaws d) (hρ : MetricLaws ρ) (hσ : MetricLaws σ)
    (hf : ContinuousIn d ρ f) (hg : ContinuousIn ρ σ g) : ContinuousIn d σ (g ∘ f) := by
  apply (theorem_2_1_5 hd hσ _).2.1.mpr
  exact fun V ho => (theorem_2_1_5 hd hρ _).2.1.mp hf _ ((theorem_2_1_5 hρ hσ _).2.1.mp hg V ho)

abbrev ComposeContinuous := @corollary_2_1_7_b
abbrev exercise_2_1_3_b := @corollary_2_1_7_b
abbrev VerifyComposeContinuous := @exercise_2_1_3_b

theorem example_2_1_8 (hd : MetricLaws d) {f : X → ℝ} (hf : ContinuousIn d RealDistance f) :
    ContinuousIn d RealDistance (fun x => f x ^ 2) :=
  corollary_2_1_7_b hd example_1_1_4 example_1_1_4 (g := fun y : ℝ => y ^ 2) hf
    (continuousBridge.mpr (continuous_id.pow 2))

abbrev SquareContinuous := @example_2_1_8

end

end Tao.Analysis2.Chapter02
