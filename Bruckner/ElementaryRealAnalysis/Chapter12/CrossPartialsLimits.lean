import Bruckner.ElementaryRealAnalysis.Chapter12.Partials
import Bruckner.ElementaryRealAnalysis.Chapter05.LimitSequences

/-! Exercise 12.2.11. The inner limit must actually exist. The filter
product used for difference quotients excludes both coordinate axes,
whereas the plane limit in the exercise excludes only the center. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter12

open Chapter11 Filter Set
open scoped Topology

namespace CrossProof

theorem iterated {F G : Filter ℝ} [G.NeBot] {q : ℝ → ℝ → ℝ} {u : ℝ → ℝ} {L : ℝ}
    (h : Tendsto (fun p : ℝ × ℝ => q p.1 p.2) (F ×ˢ G) (𝓝 L))
    (hu : ∀ᶠ x in F, Tendsto (q x) G (𝓝 (u x))) :
    Tendsto u F (𝓝 L) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hb : ∀ᶠ p in F ×ˢ G, q p.1 p.2 ∈ Metric.closedBall L (ε / 2) :=
    h.eventually_mem (Metric.closedBall_mem_nhds L (half_pos hε))
  filter_upwards [hu, hb.curry] with x hx hxy
  have hm : u x ∈ Metric.closedBall L (ε / 2) :=
    Metric.isClosed_closedBall.mem_of_tendsto hx hxy
  exact (Metric.mem_closedBall.mp hm).trans_lt (half_lt_self hε)

theorem pairContinuous : Continuous (fun p : ℝ × ℝ => (!₂[p.1, p.2] : Rn 2)) := by
  have hp : Continuous (fun p : ℝ × ℝ => ![p.1, p.2]) := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp hp

theorem pairPunctured (a b : ℝ) :
    Tendsto (fun p : ℝ × ℝ => (!₂[p.1, p.2] : Rn 2))
      (𝓝[≠] a ×ˢ 𝓝[≠] b) (𝓝[≠] !₂[a, b]) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hx : Tendsto Prod.fst (𝓝[≠] a ×ˢ 𝓝[≠] b) (𝓝 a) :=
      tendsto_fst.mono_right nhdsWithin_le_nhds
    have hy : Tendsto Prod.snd (𝓝[≠] a ×ˢ 𝓝[≠] b) (𝓝 b) :=
      tendsto_snd.mono_right nhdsWithin_le_nhds
    exact (pairContinuous.tendsto (a, b)).comp (hx.prodMk_nhds hy)
  · have hn : ∀ᶠ x in 𝓝[≠] a, x ≠ a := self_mem_nhdsWithin
    filter_upwards [hn.prod_inl (𝓝[≠] b)] with p hp
    intro he
    exact hp (congrArg (fun z : Rn 2 => z 0) he)

end CrossProof

def exercise_12_2_11_function (z : Rn 2) : ℝ :=
  z 1 + z 0 * Real.sin (1 / z 1)

abbrev OscillatingVerticalSlices := exercise_12_2_11_function

theorem exercise_12_2_11_a :
    (∀ x : ℝ, OscillatingVerticalSlices !₂[x, 0] = 0) ∧
    Tendsto OscillatingVerticalSlices (𝓝[≠] 0) (𝓝 0) ∧
    (∀ x : ℝ, x ≠ 0 → ¬ ∃ L, Tendsto (fun y : ℝ => OscillatingVerticalSlices !₂[x, y])
      (𝓝[≠] 0) (𝓝 L)) ∧
    (¬ ∃ (u : ℝ → ℝ) (L : ℝ),
      (∀ᶠ x in 𝓝[≠] (0 : ℝ), Tendsto (fun y : ℝ => OscillatingVerticalSlices !₂[x, y])
        (𝓝[≠] 0) (𝓝 (u x))) ∧ Tendsto u (𝓝[≠] 0) (𝓝 L)) ∧
    (∀ y : ℝ, Tendsto (fun x : ℝ => OscillatingVerticalSlices !₂[x, y])
      (𝓝[≠] 0) (𝓝 y)) ∧ Tendsto (fun y : ℝ => y) (𝓝[≠] 0) (𝓝 0) := by
  have hid : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hf (x : ℝ) (hx : x ≠ 0) :
      ¬ ∃ L, Tendsto (fun y : ℝ => OscillatingVerticalSlices !₂[x, y]) (𝓝[≠] 0) (𝓝 L) := by
    rintro ⟨L, h⟩
    refine Chapter05.exercise_5_1_18 ⟨(L - 0) / x, ((h.sub hid).div_const x).congr ?_⟩
    intro y
    change (y + x * Real.sin (1 / y) - y) / x = _
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hx]
  refine ⟨?_, ?_, hf, ?_, ?_, hid⟩
  · intro x
    change (0 : ℝ) + x * Real.sin (1 / 0) = 0
    simp
  · have hc (i : Fin 2) : Tendsto (fun z : Rn 2 => z i) (𝓝[≠] 0) (𝓝 0) :=
      ((show Continuous (fun z : Rn 2 => z i) from PiLp.continuous_apply 2 _ i).tendsto 0).mono_left
        nhdsWithin_le_nhds
    have hs : Tendsto (fun z : Rn 2 => z 0 * Real.sin (1 / z 1)) (𝓝[≠] 0) (𝓝 0) := by
      rw [tendsto_zero_iff_abs_tendsto_zero]
      refine squeeze_zero (fun _ => abs_nonneg _) (g := fun z : Rn 2 => |z 0|) ?_
        (by simpa only [abs_zero] using (hc 0).abs)
      intro z
      simp only [Function.comp_apply]
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
    change Tendsto (fun z : Rn 2 => z 1 + z 0 * Real.sin (1 / z 1)) (𝓝[≠] 0) (𝓝 0)
    simpa only [zero_add] using (hc 1).add hs
  · rintro ⟨u, L, hu, _⟩
    have hn : ∀ᶠ x in 𝓝[≠] (0 : ℝ), x ≠ 0 := self_mem_nhdsWithin
    obtain ⟨x, hx, h⟩ := (hn.and hu).exists
    exact hf x hx ⟨u x, h⟩
  · intro y
    change Tendsto (fun x : ℝ => y + x * Real.sin (1 / y)) (𝓝[≠] 0) (𝓝 y)
    simpa only [zero_mul, add_zero] using (hid.mul_const (Real.sin (1 / y))).const_add y

abbrev JointLimitWithoutTheVerticalFirstIteratedLimit := exercise_12_2_11_a

theorem exercise_12_2_11_b {g : Rn 2 → ℝ} {x₀ y₀ L : ℝ}
    (h : Tendsto g (𝓝[≠] !₂[x₀, y₀]) (𝓝 L))
    (hi : ∀ x : ℝ, ∃ l, Tendsto (fun y : ℝ => g !₂[x, y]) (𝓝[≠] y₀) (𝓝 l)) :
    ∃ u : ℝ → ℝ, (∀ x : ℝ, Tendsto (fun y : ℝ => g !₂[x, y]) (𝓝[≠] y₀) (𝓝 (u x))) ∧
      Tendsto u (𝓝[≠] x₀) (𝓝 L) := by
  choose u hu using hi
  exact ⟨u, hu, CrossProof.iterated (q := fun x y => g !₂[x, y])
    (h.comp (CrossProof.pairPunctured x₀ y₀)) (Eventually.of_forall hu)⟩

abbrev JointLimitPassesThroughExistingVerticalLimits := @exercise_12_2_11_b

end Bruckner.ElementaryRealAnalysis.Chapter12
