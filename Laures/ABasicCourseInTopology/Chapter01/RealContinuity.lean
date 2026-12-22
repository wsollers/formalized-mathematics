import Laures.ABasicCourseInTopology.Chapter01.Sequences
import Mathlib.Topology.Instances.Irrational
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Algebra.Order.Archimedean.Real.Hom

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter01
open Filter Set Topology

private theorem denseValues {f g : ℝ → ℝ} {s : Set ℝ} {x : ℝ} (hs : Dense s)
    (he : EqOn f g s) (hf : ContinuousAt f x) (hg : ContinuousAt g x) : f x = g x := by
  obtain ⟨u, hu, ht⟩ := mem_closure_iff_seq_limit.mp (hs x)
  exact tendsto_nhds_unique_of_eventuallyEq (hf.tendsto.comp ht) (hg.tendsto.comp ht)
    (Eventually.of_forall fun n => he (hu n))

open Classical in
def rationalPart (g : ℝ → ℝ) (x : ℝ) := if Irrational x then 0 else g x

private theorem rationalPartNecessary {g : ℝ → ℝ} (hg : Continuous g) {x : ℝ}
    (h : ContinuousAt (rationalPart g) x) : g x = 0 := by
  have he := denseValues (f := rationalPart g) (g := g) Rat.denseRange_cast
    (by rintro _ ⟨q,rfl⟩; simp [rationalPart]) h hg.continuousAt
  exact he.symm.trans (denseValues (g := fun _ => 0) dense_irrational
    (fun y hy => if_pos hy) h continuousAt_const)

theorem exercise_1_1_9_a : ∃ f : ℝ → ℝ, ∀ x, ¬ ContinuousAt f x :=
  ⟨rationalPart (fun _ => 1), fun _ h => one_ne_zero (rationalPartNecessary continuous_const h)⟩
abbrev NowhereContinuous := exercise_1_1_9_a

theorem exercise_1_1_9_b : ∃ f : ℝ → ℝ, ∀ x, ContinuousAt f x ↔ Irrational x := by
  classical
  obtain ⟨code, hc⟩ := Countable.exists_injective_nat ℚ
  let f (x : ℝ) := if h : x ∈ range ((↑) : ℚ → ℝ) then (1 : ℝ) / (code h.choose + 1) else 0
  refine ⟨f, fun x => ⟨fun h => ?_, fun hx => ?_⟩⟩
  · have hz : f x = 0 := denseValues (g := fun _ => 0) dense_irrational
      (fun y hy => dif_neg hy) h continuousAt_const
    intro hr
    rw [show f x = _ from dif_pos hr] at hz
    exact (by positivity : 0 < (1 : ℝ) / (code hr.choose + 1)).ne' hz
  · have hfx : f x = 0 := dif_neg hx
    apply Metric.continuousAt_iff'.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := exists_nat_one_div_lt hε
    let bad := ((↑) : ℚ → ℝ) '' (code ⁻¹' Iio N)
    have hf : bad.Finite := ((finite_Iio N).preimage hc.injOn).image _
    have hgood : x ∈ badᶜ := fun ⟨q,_,hq⟩ => hx ⟨q,hq⟩
    filter_upwards [hf.isClosed.isOpen_compl.mem_nhds hgood] with y hy
    rw [hfx, Real.dist_eq, sub_zero]
    by_cases hr : y ∈ range ((↑) : ℚ → ℝ)
    · have hn : N ≤ code hr.choose := le_of_not_gt fun hlt => hy ⟨_, hlt, hr.choose_spec⟩
      rw [show f y = _ from dif_pos hr, abs_of_pos (by positivity)]
      exact lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
        (add_le_add_left (Nat.cast_le.mpr hn) _)) hN
    · rw [show f y = 0 from dif_neg hr, abs_zero]
      exact hε
abbrev ExactlyIrrationalContinuity := exercise_1_1_9_b

theorem exercise_1_1_9_c : ∃ f : ℝ → ℝ, ∀ x, ContinuousAt f x ↔ x = 0 := by
  refine ⟨rationalPart id, fun x => ⟨rationalPartNecessary continuous_id, ?_⟩⟩
  rintro rfl
  refine Metric.continuousAt_iff.mpr fun ε hε => ⟨ε, hε, fun y hy => ?_⟩
  by_cases h : Irrational y
  · simp [rationalPart, h, hε]
  · simpa [rationalPart, h] using hy
abbrev ExactlyZeroContinuity := exercise_1_1_9_c

theorem exercise_1_1_9_d : ¬ ∃ f : ℝ → ℝ, ∀ x,
    ContinuousAt f x ↔ x ∈ range ((↑) : ℚ → ℝ) := by
  rintro ⟨f, hf⟩
  have hg := IsGδ.setOf_continuousAt f
  rw [show {x | ContinuousAt f x} = range ((↑) : ℚ → ℝ) from Set.ext hf] at hg
  obtain ⟨x,hx,hx'⟩ := (Dense.inter_of_Gδ hg IsGδ.setOf_irrational Rat.denseRange_cast
    dense_irrational).nonempty
  exact hx' hx
abbrev NoExactlyRationalContinuity := exercise_1_1_9_d

theorem exercise_1_1_10 (f : ℝ → ℝ) (ha : ∀ x y, f (x+y) = f x + f y)
    (hm : ∀ x y, f (x*y) = f x * f y) : Continuous f := by
  by_cases hz : f 1 = 0
  · have he : f = fun _ => 0 := by
      funext x
      simpa [hz] using hm x 1
    rw [he]; exact continuous_const
  have ho : f 1 = 1 := mul_left_cancel₀ hz (by simpa using (hm 1 1).symm)
  have h0 : f 0 = 0 := by have h := ha 0 0; rw [zero_add] at h; linarith
  let F : ℝ →+* ℝ := { toFun := f, map_zero' := h0, map_one' := ho, map_add' := ha, map_mul' := hm }
  have he : f = id := funext fun x => Real.ringHom_apply F x
  rw [he]; exact continuous_id
abbrev RealAdditiveMultiplicativeContinuity := exercise_1_1_10

end Laures.ABasicCourseInTopology.Chapter01
