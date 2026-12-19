import Trench.IntroductionToRealAnalysis.Chapter07.Moments
import Mathlib.Topology.Order.Monotone

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter07
open Lebl.BasicAnalysis2.Chapter10 MeasureTheory Filter Set
open scoped Classical
variable {ι : Type} [Fintype ι]

-- Restrict to simultaneous translations in all coordinates. The two
-- nearby points on the line bound the entire intervening cube.
private lemma diagonalContinuity {f : X ι → ℝ} (m : Monotone f) :
    ∀ᵐ x, ContinuousAt f x := by
  let D := fun (x : X ι) (t : ℝ) => x + (fun _ => t)
  have h (x : X ι) : ∀ᵐ t, ContinuousAt f (D x t) := by
    have i : Monotone (f ∘ D x) :=
      fun _ _ e => m (fun _ => add_le_add le_rfl e)
    have q : ∀ᵐ t, ContinuousAt (f ∘ D x) t := by
      rw [ae_iff]; exact i.countable_not_continuousAt.measure_zero _
    filter_upwards [q] with t c
    rw [Metric.continuousAt_iff] at c ⊢
    intro ε e
    obtain ⟨δ,d,w⟩ := c ε e
    refine ⟨δ/2,half_pos d,fun y hy => ?_⟩
    have l := w (x := t-δ/2) (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith)
    have u := w (x := t+δ/2) (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith)
    have k (j : ι) : D x (t-δ/2) j ≤ y j ∧ y j ≤ D x (t+δ/2) j := by
      have r := (dist_pi_lt_iff (half_pos d)).mp hy j
      simp only [D,Pi.add_apply,Real.dist_eq,abs_lt] at r ⊢
      constructor <;> linarith
    simp only [Function.comp_apply,Real.dist_eq,abs_lt] at l u ⊢
    constructor <;> linarith [m (show D x (t-δ/2) ≤ y from fun j => (k j).1),
      m (show y ≤ D x (t+δ/2) from fun j => (k j).2)]
  have k : ∀ᵐ z ∂(volume : Measure (X ι)).prod (volume : Measure ℝ),
      ContinuousAt f (D z.1 z.2) := by
    apply (Measure.ae_prod_iff_ae_ae ((measurableSet_of_continuousAt f).preimage
      (show Measurable (fun z : X ι × ℝ => D z.1 z.2) by unfold D; fun_prop))).mpr
    exact Eventually.of_forall h
  have v : ∀ᵐ t, ∀ᵐ x, ContinuousAt f (D x t) :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae k)
  obtain ⟨t,ht⟩ := v.exists
  have l := (measurePreserving_add_right volume (fun _ : ι => -t)).quasiMeasurePreserving.ae ht
  filter_upwards [l] with x hx
  have E : D (x + (fun _ => -t)) t = x := by ext i; simp [D]
  rwa [E] at hx

lemma increasingBox {a b : X ι} (h : a ≤ b) {f : X ι → ℝ}
    (m : MonotoneOn f (Icc a b)) : Riemann (Icc a b) f := by
  let clamp := fun x : X ι => a ⊔ (x ⊓ b)
  have k (x) : clamp x ∈ Icc a b := ⟨le_sup_left,sup_le h inf_le_right⟩
  have i : Monotone (f ∘ clamp) :=
    fun x y e => m (k x) (k y) (sup_le_sup le_rfl (inf_le_inf e le_rfl))
  have e : EqOn f (f ∘ clamp) (Icc a b) := by
    intro x hx; simp [clamp,inf_eq_left.mpr hx.2,sup_eq_right.mpr hx.1]
  apply ofRegular isCompact_Icc (boundedRange (m := f a) (M := f b) (fun x hx =>
    ⟨m (left_mem_Icc.mpr h) hx hx.1,m hx (right_mem_Icc.mpr h) hx.2⟩))
  filter_upwards [diagonalContinuity i] with x hx w
  exact hx.continuousWithinAt.congr (fun _ t => e t) (e w)

theorem exercise_7_2_4 {a b c d : ℝ} (h : a ≤ b) (k : c ≤ d) {F : ℝ → ℝ → ℝ}
    (m : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d, ∀ x' ∈ Icc a b, ∀ y' ∈ Icc c d,
      x ≤ x' → y ≤ y' → F x y ≤ F x' y') :
    Riemann (planeBox a b c d) (fun z => F (z 0) (z 1)) ∧
      ∀ y ∈ Icc c d, Lebl.BasicAnalysis1.Chapter05.RI (fun x => F x y) a b := by
  constructor
  · apply increasingBox (by intro i; fin_cases i <;> simp [h,k])
    intro x hx y hy e
    exact m _ ⟨hx.1 0,hx.2 0⟩ _ ⟨hx.1 1,hx.2 1⟩ _ ⟨hy.1 0,hy.2 0⟩ _ ⟨hy.1 1,hy.2 1⟩
      (e 0) (e 1)
  exact fun y hy => Chapter03.theorem_3_2_9 h
    (.inl fun _ hx _ hz e => m _ hx y hy _ hz y hy e le_rfl)

abbrev IncreasingCoordinatesGiveProperIntegrals := @exercise_7_2_4 -- 491:18-24
end Trench.IntroductionToRealAnalysis.Chapter07
