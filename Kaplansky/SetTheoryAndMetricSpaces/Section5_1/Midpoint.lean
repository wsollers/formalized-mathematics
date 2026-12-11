import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Order.Zorn
import Mathlib.Tactic.Linarith

import Kaplansky.SetTheoryAndMetricSpaces.Section5_1.Completeness

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Section5_1
universe u
open Set Filter
open scoped Topology
theorem exercise_17 {α : Type u} [MetricSpace α] [CompleteSpace α]
    (hc : metricConvex α) (a b : α) :
    ∃ z, dist a z = dist a b / 2 ∧ dist z b = dist a b / 2 := by
  classical
  have minimal {α : Type u} [MetricSpace α] [CompleteSpace α] [Nonempty α]
      (f : α → ℝ) (hf : Continuous f) (hpos : ∀ x, 0 ≤ f x) :
      ∃ x, ∀ y, dist x y ≤ f x - f y → y = x := by
    classical
    let r : α → α → Prop := fun x y => dist x y ≤ f x - f y
    have trans {x y z : α} (hxy : r x y) (hyz : r y z) : r x z := by
      dsimp [r] at *
      have := dist_triangle x y z
      linarith
    have bound (c : Set α) (hc : IsChain r c) (hne : c.Nonempty) :
        ∃ q, ∀ p ∈ c, r p q := by
      have hb : BddBelow (f '' c) := ⟨0, by rintro _ ⟨x, _, rfl⟩; exact hpos x⟩
      obtain ⟨v, _, hv, hvc⟩ := exists_seq_tendsto_sInf (hne.image f) hb
      choose g hgc hgv using hvc
      have pair {x y : α} (hx : x ∈ c) (hy : y ∈ c) : dist x y ≤ |f x - f y| := by
        by_cases h : x = y
        · simp [h]
        rcases hc hx hy h with h | h
        · exact h.trans (le_abs_self _)
        · have hh : dist x y ≤ -(f x - f y) := by simpa [r, dist_comm, neg_sub] using h
          exact hh.trans (neg_le_abs _)
      have hg : CauchySeq g := by
        rw [Metric.cauchySeq_iff]
        intro ε hε
        obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hv.cauchySeq ε hε
        refine ⟨N, fun m hm n hn => ?_⟩
        have h := hN m hm n hn
        rw [Real.dist_eq, ← hgv m, ← hgv n] at h
        exact (pair (hgc m) (hgc n)).trans_lt h
      obtain ⟨q, hq⟩ := cauchySeq_tendsto_of_complete hg
      have heq : f q = sInf (f '' c) := tendsto_nhds_unique
        (hf.continuousAt.tendsto.comp hq) (by simpa only [Function.comp_def, hgv] using hv)
      refine ⟨q, fun p hp => ?_⟩
      have hle : f q ≤ f p := by rw [heq]; exact csInf_le hb (mem_image_of_mem f hp)
      have hlim : Tendsto (fun n => dist p (g n)) atTop (𝓝 (dist p q)) := tendsto_const_nhds.dist hq
      have hlim' : Tendsto (fun n => |f p - f (g n)|) atTop (𝓝 |f p - f q|) := (tendsto_const_nhds.sub (hf.continuousAt.tendsto.comp hq)).abs
      have h := le_of_tendsto_of_tendsto hlim hlim' (Filter.Eventually.of_forall fun n => pair hp (hgc n))
      simpa only [abs_of_nonneg (sub_nonneg.mpr hle)] using h
    obtain ⟨x, hx⟩ := exists_maximal_of_nonempty_chains_bounded bound trans
    refine ⟨x, fun y hy => ?_⟩
    have h := hx y hy
    have hn := dist_nonneg (x := x) (y := y)
    dsimp [r] at h
    have hz : dist x y = 0 := by rw [dist_comm] at h; linarith
    exact (dist_eq_zero.mp hz).symm
  let D := dist a b
  let S : Set (α × α) := {p | dist a p.1 + dist p.1 p.2 + dist p.2 b = D ∧
    dist a p.1 ≤ D / 2 ∧ dist p.2 b ≤ D / 2}
  have hS : IsClosed S := by
    exact (isClosed_eq ((continuous_const.dist continuous_fst).add
      (continuous_fst.dist continuous_snd) |>.add (continuous_snd.dist continuous_const))
      continuous_const).inter ((isClosed_le (continuous_const.dist continuous_fst)
      continuous_const).inter (isClosed_le (continuous_snd.dist continuous_const) continuous_const))
  have hmem : (a, b) ∈ S := by simp only [S, Set.mem_setOf_eq, dist_self, zero_add, add_zero]; exact ⟨rfl, div_nonneg dist_nonneg (by norm_num), div_nonneg dist_nonneg (by norm_num)⟩
  letI : Nonempty S := ⟨⟨(a, b), hmem⟩⟩
  letI : CompleteSpace S := hS.isComplete.completeSpace_coe
  let f : S → ℝ := fun p => dist p.val.1 p.val.2
  have hf : Continuous f := (continuous_fst.comp continuous_subtype_val).dist
    (continuous_snd.comp continuous_subtype_val)
  obtain ⟨p, hp⟩ := minimal f hf (fun p => show 0 ≤ dist p.val.1 p.val.2 from dist_nonneg)
  obtain ⟨hseg, hleft, hright⟩ := p.property
  change dist a p.val.1 + dist p.val.1 p.val.2 + dist p.val.2 b = D at hseg
  change dist a p.val.1 ≤ D / 2 at hleft
  change dist p.val.2 b ≤ D / 2 at hright
  by_cases heq : p.val.1 = p.val.2
  · rw [heq] at hleft
    rw [heq, dist_self] at hseg
    refine ⟨p.val.2, ?_, ?_⟩ <;> change _ = D / 2 <;> linarith
  obtain ⟨z, hzx, hzy, hz⟩ := hc p.val.1 p.val.2 heq
  have haz : dist a z = dist a p.val.1 + dist p.val.1 z := by
    have h1 := dist_triangle a p.val.1 z
    have h2 := dist_triangle a z b
    have h3 := dist_triangle z p.val.2 b
    dsimp [D] at hseg
    linarith
  have hzb : dist z b = dist z p.val.2 + dist p.val.2 b := by
    have h1 := dist_triangle z p.val.2 b
    have h2 := dist_triangle a z b
    dsimp [D] at hseg
    linarith
  by_cases hhalf : dist a z ≤ D / 2
  · have hq : (z, p.val.2) ∈ S := by
      change _ = D ∧ _ ≤ D / 2 ∧ _ ≤ D / 2
      exact ⟨by linarith, hhalf, hright⟩
    let q : S := ⟨(z, p.val.2), hq⟩
    have hdist : dist p q = dist p.val.1 z := by
      change max (dist p.val.1 z) (dist p.val.2 p.val.2) = _
      simp [dist_nonneg]
    have h := hp q (by dsimp [f, q]; rw [hdist]; linarith)
    have hh := congrArg (fun t : S => t.val.1) h
    exact (hzx hh).elim
  · have hq : (p.val.1, z) ∈ S := by
      change _ = D ∧ _ ≤ D / 2 ∧ _ ≤ D / 2
      exact ⟨by linarith, hleft, by linarith⟩
    let q : S := ⟨(p.val.1, z), hq⟩
    have hdist : dist p q = dist z p.val.2 := by
      change max (dist p.val.1 p.val.1) (dist p.val.2 z) = _
      simp [dist_comm, dist_nonneg]
    have h := hp q (by dsimp [f, q]; rw [hdist]; linarith)
    have hh := congrArg (fun t : S => t.val.2) h
    exact (hzy hh).elim

abbrev CompleteMetricConvexMidpoint := @exercise_17
end Kaplansky.SetTheoryAndMetricSpaces.Section5_1
