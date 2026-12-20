import Kinsey.TopologyOfSurfaces.Chapter02.Functions
import Kinsey.TopologyOfSurfaces.Chapter02.Sequences

namespace Kinsey.TopologyOfSurfaces.Chapter02
open Set Filter
open scoped Topology
noncomputable section

def strip : Set XY := Icc (-1) 1 ×ˢ Icc 0 1
def foldStrip (p : XY) : XY := (|p.1|, p.2)
def roundAt (a b r : ℝ) : Set XY := {p | (p.1-a)^2 + (p.2-b)^2 < r^2}

theorem figure_2_13 (a b r : ℝ) (ha : 0 ≤ a) :
    strip ∩ foldStrip ⁻¹' (square ∩ roundAt a b r) =
      strip ∩ (roundAt a b r ∪ roundAt (-a) b r) ∧
    strip ∩ foldStrip ⁻¹' (square ∩ roundAt 0 b r) = strip ∩ roundAt 0 b r ∧
    relOpen square (square ∩ roundAt 0 b r) ∧ relOpen strip (strip ∩ roundAt 0 b r) := by
  have h (c : ℝ) (hc : 0 ≤ c) : strip ∩ foldStrip ⁻¹' (square ∩ roundAt c b r) =
      strip ∩ (roundAt c b r ∪ roundAt (-c) b r) := by
    ext ⟨x,y⟩
    simp only [strip, square, mem_inter_iff, mem_preimage, mem_prod, mem_Icc, foldStrip,
      roundAt, mem_setOf_eq, mem_union]
    apply and_congr_right
    rintro ⟨⟨hx,hx'⟩,hy⟩
    rw [and_iff_right (show (0 ≤ |x| ∧ |x| ≤ 1) ∧ 0 ≤ y ∧ y ≤ 1 from
      ⟨⟨abs_nonneg _,abs_le.mpr ⟨hx,hx'⟩⟩,hy⟩)]
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h]
      exact ⟨Or.inl, fun k => k.elim id fun e => by nlinarith⟩
    · rw [abs_of_nonpos h]
      exact ⟨fun e => Or.inr (by nlinarith), fun k => k.elim (fun e => by nlinarith)
        (fun e => by nlinarith)⟩
  have ho : IsOpen (roundAt 0 b r) := isOpen_lt (by fun_prop) continuous_const
  exact ⟨h a ha, by simpa using h 0 le_rfl,
    (theorem_2_14_1 inter_subset_left).mpr ⟨_,ho,rfl⟩,
    (theorem_2_14_1 inter_subset_left).mpr ⟨_,ho,rfl⟩⟩
abbrev ReflectedDiscPreimages := figure_2_13

theorem figure_2_15 : ContinuousOn foldStrip strip ∧ foldStrip '' strip = square ∧
    ¬ InjOn foldStrip strip ∧ ¬ ∃ g : XY → XY, LeftInvOn g foldStrip strip := by
  have hn : ¬ InjOn foldStrip strip := by
    intro h
    have := h (show ((-1,0) : XY) ∈ strip by norm_num [strip])
      (show ((1,0) : XY) ∈ strip by norm_num [strip]) (by norm_num [foldStrip])
    norm_num at this
  refine ⟨(show Continuous foldStrip by unfold foldStrip; fun_prop).continuousOn,?_,hn,
    fun ⟨_,h⟩ => hn h.injOn⟩
  ext p
  constructor
  · rintro ⟨z,⟨hx,hy⟩,rfl⟩
    exact ⟨⟨abs_nonneg _,abs_le.mpr hx⟩,hy⟩
  · rintro ⟨⟨h,k⟩,hy⟩
    exact ⟨p,⟨⟨(neg_nonpos.mpr zero_le_one).trans h,k⟩,hy⟩,
      by simp [foldStrip,abs_of_nonneg h]⟩
abbrev NoninvertibleFold := figure_2_15

def cut (p : XY) : XY := (if p.1 ≤ 0 then p.1 else p.1 + 1, p.2)
def splitStrip : Set XY := (Icc (-1) 0 ∪ Ioc 1 2) ×ˢ Icc 0 1
def glue (p : XY) : XY := (if p.1 ≤ 0 then p.1 else p.1 - 1, p.2)

theorem figure_2_14 (b : ℝ) (hb : b ∈ Icc (0 : ℝ) 1) :
    ¬ ContinuousWithinAt cut strip (0,b) ∧
    ∃ u : ℕ → XY, (∀ n, u n ∈ strip ∧ 0 < (u n).1) ∧
      Tendsto u atTop (𝓝 (0,b)) ∧ Tendsto (cut ∘ u) atTop (𝓝 (1,b)) ∧
      (1,b) ∉ splitStrip := by
  let u (n : ℕ) : XY := (reciprocal n,b)
  have hp (n : ℕ) : 0 < reciprocal n := by unfold reciprocal; positivity
  have hm (n : ℕ) : u n ∈ strip := by
    refine ⟨⟨(neg_nonpos.mpr zero_le_one).trans (hp n).le, ?_⟩,hb⟩
    change 1 / ((n : ℝ) + 1) ≤ 1
    rw [div_le_iff₀ (by positivity)]
    simp
  have ht : Tendsto u atTop (𝓝[strip] (0,b)) :=
    tendsto_nhdsWithin_iff.mpr ⟨reciprocalLimit.prodMk_nhds tendsto_const_nhds,
      Eventually.of_forall hm⟩
  have hk : Tendsto (cut ∘ u) atTop (𝓝 ((0+1,b) : XY)) := by
    simpa [Function.comp_def, cut,u,fun n => (hp n).not_ge] using
      (reciprocalLimit.add_const 1).prodMk_nhds (tendsto_const_nhds (x := b))
  refine ⟨fun h => ?_,u,fun n => ⟨hm n,hp n⟩,tendsto_nhds_of_tendsto_nhdsWithin ht,
    by simpa using hk,by norm_num [splitStrip]⟩
  have he := tendsto_nhds_unique (h.tendsto.comp ht) hk
  norm_num [cut] at he
abbrev JumpAtCut := figure_2_14

theorem p030_l05 : BijOn cut strip splitStrip ∧ LeftInvOn glue cut strip ∧
    RightInvOn glue cut splitStrip ∧ ¬ ContinuousOn cut strip := by
  have h : LeftInvOn glue cut strip := by
    intro p _
    rcases le_or_gt p.1 0 with hp | hp
    · simp [cut,glue,hp]
    · simp [cut,glue,hp.not_ge,show ¬ p.1+1 ≤ 0 by linarith]
  have k : RightInvOn glue cut splitStrip := by
    rintro p ⟨ha|ha,_⟩
    · simp [glue,cut,ha.2]
    · have hp := ha.1
      simp [glue,cut,show ¬ p.1 ≤ 0 by linarith,show ¬ p.1-1 ≤ 0 by linarith]
  refine ⟨⟨?_,h.injOn,?_⟩,h,k,fun hc => (figure_2_14 0 ⟨le_rfl,zero_le_one⟩).1
    (hc _ (by norm_num [strip]))⟩
  · rintro p ⟨⟨a,b⟩,hy⟩
    refine ⟨?_,hy⟩
    change (if p.1 ≤ 0 then p.1 else p.1+1) ∈ Icc (-1) 0 ∪ Ioc 1 2
    split
    · exact Or.inl ⟨a,by assumption⟩
    · exact Or.inr ⟨by linarith,by linarith⟩
  · intro p hp
    refine ⟨glue p, ⟨?_,hp.2⟩, k hp⟩
    change (if p.1 ≤ 0 then p.1 else p.1-1) ∈ Icc (-1) 1
    rcases hp.1 with ⟨a,b⟩ | ⟨a,b⟩
    · rw [if_pos b]; exact ⟨a,by linarith⟩
    · rw [if_neg (by linarith)]; exact ⟨by linarith,by linarith⟩
abbrev CuttingAndGluing := p030_l05

end
end Kinsey.TopologyOfSurfaces.Chapter02
