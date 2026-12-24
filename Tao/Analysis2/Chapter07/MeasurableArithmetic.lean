import Tao.Analysis2.Chapter07.MeasurableMaps
import Mathlib.Tactic.FinCases

/-! Corollary 7.5.4 through Corollary 7.5.7, PDFs 177–178.
Combine the measurable coordinate functions first. Division uses
the open subset where the second coordinate does not vanish. -/

namespace Tao.Analysis2.Chapter07

noncomputable section
open Set

theorem measurableOfEquality {n : ℕ} {Ω : Set (Coordinates n)}
    {u v : Coordinates n → ℝ} (hu : MeasurableOnDomain Ω u) (he : u = v) :
    MeasurableOnDomain Ω v := he ▸ hu

variable {n m : ℕ} {Ω : Set (Coordinates n)}

theorem corollary_7_5_4 [NeZero m] {f : Coordinates n → Coordinates m} :
    MeasurableOnDomain Ω f ↔ ∀ i, MeasurableOnDomain Ω (fun x => f x i) := by
  constructor
  · intro hf i V hv
    have ho : IsOpen ((fun p : Coordinates m => p i) ⁻¹' V) :=
      hv.preimage (continuous_apply i)
    rw [← preimage_preimage (f := f) (g := fun p : Coordinates m => p i)]
    exact hf _ ho
  · intro h
    apply lemma_7_5_3.mpr
    intro B
    let A (i) := Ω ∩ (fun x => f x i) ⁻¹' Ioo (B.lo i) (B.hi i)
    have he : Ω ∩ f ⁻¹' inside B = ⋂ i, A i := by
      ext x
      simp [A,inside,forall_and]
    rw [he]
    exact (lemma_7_4_4_d A fun i => h i _ isOpen_Ioo).2

abbrev MeasurableCoordinates := @corollary_7_5_4
abbrev exercise_7_5_2 := @corollary_7_5_4
abbrev VerifyMeasurableCoordinates := @exercise_7_5_2

theorem lemma_7_5_5 {X Y : Type} [MetricSpace X] [MetricSpace Y] {W : Set X}
    {f : Coordinates n → X} {g : X → Y} (hf : MeasurableOnDomain Ω f)
    (hw : IsOpen W) (h : MapsTo f Ω W) (hg : ContinuousOn g W) :
    MeasurableOnDomain Ω (g ∘ f) := by
  intro V hv
  obtain ⟨U,hu,he⟩ := relativePreimage hg hv
  have ho : IsOpen (W ∩ g ⁻¹' V) := he.symm ▸ hu.inter hw
  have eq : Ω ∩ (g ∘ f) ⁻¹' V = Ω ∩ f ⁻¹' (W ∩ g ⁻¹' V) := by
    ext x
    exact ⟨fun hx => ⟨hx.1,h hx.1,hx.2⟩,fun hx => ⟨hx.1,hx.2.2⟩⟩
  rw [eq]
  exact hf _ ho

abbrev ContinuousAfterMeasurable := @lemma_7_5_5
abbrev exercise_7_5_3 := @lemma_7_5_5
abbrev VerifyContinuousComposition := @exercise_7_5_3

theorem composeEverywhere {X Y : Type} [MetricSpace X] [MetricSpace Y]
    {f : Coordinates n → X} {g : X → Y} (hf : MeasurableOnDomain Ω f)
    (hg : Continuous g) : MeasurableOnDomain Ω (g ∘ f) :=
  lemma_7_5_5 hf isOpen_univ (fun _ _ => mem_univ _) hg.continuousOn

variable {f g : Coordinates n → ℝ}

theorem corollary_7_5_6 (hf : MeasurableOnDomain Ω f) :
    MeasurableOnDomain Ω (fun x => |f x|) ∧
    MeasurableOnDomain Ω (fun x => max (f x) 0) ∧
    MeasurableOnDomain Ω (fun x => min (f x) 0) :=
  ⟨measurableOfEquality (composeEverywhere (g := fun x => |x|) hf continuous_abs) rfl,
    measurableOfEquality (composeEverywhere (g := fun x => max x 0) hf (continuous_id.max continuous_const)) rfl,
    measurableOfEquality (composeEverywhere (g := fun x => min x 0) hf (continuous_id.min continuous_const)) rfl⟩

abbrev AbsoluteAndTruncatedMaps := @corollary_7_5_6

def pairMap (f g : Coordinates n → ℝ) (x : Coordinates n) : Coordinates 2 := ![f x,g x]

theorem p178_l04 (hf : MeasurableOnDomain Ω f) (hg : MeasurableOnDomain Ω g) :
    MeasurableOnDomain Ω (pairMap f g) := by
  apply corollary_7_5_4.mpr
  intro i
  fin_cases i
  · exact hf
  · exact hg

abbrev PairOfMeasurableMaps := @p178_l04

theorem p178_l08 (hf : MeasurableOnDomain Ω f) (hg : MeasurableOnDomain Ω g)
    (hn : ∀ x ∈ Ω, g x ≠ 0) : MeasurableOnDomain Ω (fun x => f x / g x) := by
  let W := {p : Coordinates 2 | p 1 ≠ 0}
  have ho : IsOpen W := isOpen_ne_fun (continuous_apply 1) continuous_const
  have hc : ContinuousOn (fun p : Coordinates 2 => p 0 / p 1) W :=
    (continuous_apply 0).continuousOn.div (continuous_apply 1).continuousOn (fun _ h => h)
  exact measurableOfEquality (lemma_7_5_5 (p178_l04 hf hg) ho (fun x hx => hn x hx) hc) rfl

abbrev MeasurableDivision := @p178_l08

theorem corollary_7_5_7 (hf : MeasurableOnDomain Ω f) (hg : MeasurableOnDomain Ω g) :
    MeasurableOnDomain Ω (fun x => f x + g x) ∧
    MeasurableOnDomain Ω (fun x => f x - g x) ∧
    MeasurableOnDomain Ω (fun x => f x * g x) ∧
    MeasurableOnDomain Ω (fun x => max (f x) (g x)) ∧
    MeasurableOnDomain Ω (fun x => min (f x) (g x)) ∧
    ((∀ x ∈ Ω, g x ≠ 0) → MeasurableOnDomain Ω (fun x => f x / g x)) := by
  have hp := p178_l04 hf hg
  have ha : Continuous (fun p : Coordinates 2 => p 0) := continuous_apply _
  have hb : Continuous (fun p : Coordinates 2 => p 1) := continuous_apply _
  exact ⟨measurableOfEquality (composeEverywhere hp (ha.add hb)) rfl,measurableOfEquality (composeEverywhere hp (ha.sub hb)) rfl,
    measurableOfEquality (composeEverywhere hp (ha.mul hb)) rfl,measurableOfEquality (composeEverywhere hp (ha.max hb)) rfl,
    measurableOfEquality (composeEverywhere hp (ha.min hb)) rfl,p178_l08 hf hg⟩

abbrev ArithmeticOfMeasurableMaps := @corollary_7_5_7

end

end Tao.Analysis2.Chapter07
