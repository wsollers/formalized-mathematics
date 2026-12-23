import Tao.Analysis2.Chapter02.Components
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Exercise 2.4.7 and the final image formula in Exercise 2.4.10 (PDF 47–48). -/

namespace Tao.Analysis2.Chapter02

noncomputable section

open Chapter01 Set Filter Topology Real
open scoped Classical

variable {X : Type*} {d : X → X → ℝ} {E : Set X}

abbrev UnitSegment := Icc (0 : ℝ) 1

def exercise_2_4_7_path (d : X → X → ℝ) (E : Set X) : Prop :=
  ∀ x y : E, ∃ γ : UnitSegment → E,
    ContinuousIn (fun s t : UnitSegment => RealDistance s t) (fun a b : E => d a b) γ ∧ γ 0 = x ∧ γ 1 = y

abbrev PathConnectedSubset := @exercise_2_4_7_path

theorem unitSegmentConnected : ConnectedSubset RealDistance UnitSegment := by
  apply (theorem_2_4_5 (show UnitSegment.Nonempty from ⟨0, left_mem_Icc.mpr zero_le_one⟩)).1.mpr
  exact fun _ hx _ hy _ _ ht => ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩

theorem exercise_2_4_7 (hd : MetricLaws d) (hn : E.Nonempty) (hp : PathConnectedSubset d E) :
    ConnectedSubset d E := by
  refine (connectedTest hd E).mpr ⟨hn, ?_⟩
  rintro V W hv hw hcover ⟨x, hx, hxv⟩ ⟨y, hy, hyw⟩
  obtain ⟨γ, hγ, h₀, h₁⟩ := hp ⟨x,hx⟩ ⟨y,hy⟩
  have hI := example_1_1_5 example_1_1_4 UnitSegment
  have hc := corollary_2_1_7_b hI (example_1_1_5 hd E) hd hγ (exercise_2_1_5 d E)
  have hi := theorem_2_4_6 hI hd hc ((connectedUniv hI).mpr unitSegmentConnected)
  have ha : (Subtype.val ∘ γ) '' univ ⊆ E := by
    rintro _ ⟨t, _, rfl⟩
    exact (γ t).property
  obtain ⟨z, hz, h⟩ := ((connectedTest hd _).mp hi).2 V W hv hw (ha.trans hcover)
    ⟨x, ⟨0, mem_univ _, congrArg Subtype.val h₀⟩, hxv⟩
    ⟨y, ⟨1, mem_univ _, congrArg Subtype.val h₁⟩, hyw⟩
  exact ⟨z, ha hz, h⟩

abbrev NonemptyPathConnectedImpliesConnected := @exercise_2_4_7

theorem exercise_2_4_10_bounds (hd : MetricLaws d) (hc : CompactIn d) (hn : ConnectedIn d)
    {f : X → ℝ} (hf : ContinuousIn d RealDistance f) :
    (∀ t ∈ Icc (sInf (range f)) (sSup (range f)), ∃ c, f c = t) ∧
      range f = Icc (sInf (range f)) (sSup (range f)) := by
  obtain ⟨a, b, hab, he⟩ := exercise_2_4_10 hd hc hn hf
  have hh : range f = Icc (sInf (range f)) (sSup (range f)) := by
    rw [he, csInf_Icc hab, csSup_Icc hab]
  exact ⟨fun _ ht => hh.symm.subset ht, hh⟩

abbrev CompactConnectedRangeBounds := @exercise_2_4_10_bounds

def sineGraph : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.2 = sin (1 / p.1)}

def pointedGraph : Set (ℝ × ℝ) := insert (0, 0) sineGraph

theorem phaseSequence (c : ℝ) :
    Tendsto (fun n : ℕ => 1 / (c + n * (2 * π))) atTop (𝓝[>] 0) := by
  have ht : Tendsto (fun n : ℕ => c + n * (2 * π)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity))
  simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_nhdsGT_zero.comp ht

theorem pointedGraphConnected : ConnectedSubset dist pointedGraph := by
  have hI : ConnectedSubset RealDistance (Ioi 0) :=
    (theorem_2_4_5 (show (Ioi (0 : ℝ)).Nonempty from nonempty_Ioi)).1.mpr fun _ hx _ _ _ _ ht => lt_of_lt_of_le hx ht.1
  let f := fun x : Ioi (0 : ℝ) => (x.val, sin (1 / x.val))
  have hcf : Continuous f := continuous_subtype_val.prodMk
    (continuous_sin.comp (continuous_const.div continuous_subtype_val fun x => x.property.ne'))
  have hs : f '' univ = sineGraph := by
    ext p
    constructor
    · rintro ⟨x, _, rfl⟩
      exact ⟨x.property, rfl⟩
    · exact fun h => ⟨⟨p.1,h.1⟩, mem_univ _, Prod.ext rfl h.2.symm⟩
  have hc : ConnectedSubset dist sineGraph := by
    rw [← hs]
    exact theorem_2_4_6 (distLaws _) (distLaws _) (continuousBridge.mpr hcf)
      ((connectedUniv (distLaws _)).mpr hI)
  apply connectedBetween (distLaws _) hc (subset_insert _ _)
  rw [closureBridge]
  apply insert_subset_iff.mpr
  refine ⟨?_, subset_closure⟩
  have ht : Tendsto (fun n : ℕ => (1 / ((0 : ℝ) + n * (2 * π)), (0 : ℝ))) atTop
      (𝓝 (0,0)) := ((phaseSequence 0).mono_right nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds
  apply mem_closure_of_tendsto ht
  filter_upwards [(phaseSequence 0).eventually self_mem_nhdsWithin] with n hn
  exact ⟨hn, by simp only [one_div, inv_inv, sin_add_nat_mul_two_pi, sin_zero]⟩

/-- A path from the origin to the graph would have a closed image.
Its first coordinate takes every value from zero to one, forcing
points tending to (0,1) into that image. -/
theorem exercise_2_4_7_converse :
    ConnectedSubset dist pointedGraph ∧ ¬ PathConnectedSubset dist pointedGraph := by
  refine ⟨pointedGraphConnected, fun hp => ?_⟩
  let p : pointedGraph := ⟨(0,0), Or.inl rfl⟩
  let q : pointedGraph := ⟨(1,sin (1/1)), Or.inr ⟨(zero_lt_one : (0:ℝ) < 1),rfl⟩⟩
  obtain ⟨γ, hγ, h₀, h₁⟩ := hp p q
  let g : UnitSegment → ℝ × ℝ := Subtype.val ∘ γ
  have hg : Continuous g := continuous_subtype_val.comp (continuousBridge.mp hγ)
  have hclosed : IsClosed (range g) := (isCompact_range hg).isClosed
  let u : UnitSegment → ℝ := fun t => (g t).1
  have hu : ContinuousIn dist RealDistance u := continuousBridge.mpr (continuous_fst.comp hg)
  have hstart : u 0 = 0 := congrArg (fun z : pointedGraph => z.val.1) h₀
  have hend : u 1 = 1 := congrArg (fun z : pointedGraph => z.val.1) h₁
  have hi := (connectedUniv (distLaws UnitSegment)).mpr unitSegmentConnected
  have hmem : ((0 : ℝ), (1 : ℝ)) ∈ range g := by
    have ht : Tendsto (fun n : ℕ => (1 / (π/2 + n * (2 * π)), (1 : ℝ))) atTop
        (𝓝 (0,1)) := ((phaseSequence (π/2)).mono_right nhdsWithin_le_nhds).prodMk_nhds
          tendsto_const_nhds
    apply hclosed.mem_of_tendsto ht
    filter_upwards [(phaseSequence (π/2)).eventually self_mem_nhdsWithin,
      ((phaseSequence (π/2)).mono_right nhdsWithin_le_nhds).eventually
        (gt_mem_nhds zero_lt_one)] with n hpos hlt
    let x : ℝ := 1 / (π / 2 + n * (2 * π))
    have hx : 0 < x := hpos
    obtain ⟨t, _, htx⟩ := corollary_2_4_7 (distLaws _) hu hi (mem_univ 0) (mem_univ 1)
      (y := x) (.inl ⟨hstart.trans_le hx.le, le_trans (le_of_lt hlt) hend.ge⟩)
    refine ⟨t, Prod.ext htx ?_⟩
    have hpoint : g t ∈ pointedGraph := (γ t).property
    have hcoord : (g t).1 = x := htx
    rcases hpoint with h | h
    · rw [h] at hcoord
      exact (hx.ne hcoord).elim
    · change (g t).2 = 1
      rw [h.2, hcoord]
      simp only [x, one_div, inv_inv, sin_add_nat_mul_two_pi, sin_pi_div_two]
  obtain ⟨t, ht⟩ := hmem
  have hm : g t ∈ pointedGraph := (γ t).property
  rw [ht] at hm
  norm_num [pointedGraph, sineGraph] at hm

abbrev ConnectedWithoutPaths := exercise_2_4_7_converse

end

end Tao.Analysis2.Chapter02
