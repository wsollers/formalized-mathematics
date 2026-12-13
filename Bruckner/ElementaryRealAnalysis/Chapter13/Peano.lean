import Bruckner.ElementaryRealAnalysis.Chapter13.PeanoLimit
import Bruckner.ElementaryRealAnalysis.Chapter13.Picard
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! §13.12.6, Theorem 13.103. Reflect the field in the initial time and
reverse its sign to obtain the second half on the very same rectangle.
The two one-sided derivatives at the common endpoint agree. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Chapter11 Filter Set Topology

abbrev p923_l27 := @theorem_13_86
abbrev ContractionMethodWithVerticalLipschitzHypothesis := @p923_l27

abbrev p925_l09 := PicardSolutionOn
abbrev PeanoInitialValueProblem := p925_l09

variable {f : ℝ × ℝ → ℝ} {c y r M : ℝ}

theorem p927_l37 (h : Peano.Box f c y r M) :
    ∃ k : ℝ → ℝ, k c = y ∧ (∀ t ∈ Icc (c - r) c, (t, k t) ∈ PeanoWedge c y r M) ∧
      ∀ t ∈ Icc (c - r) c, HasDerivWithinAt k (f (t, k t)) (Icc (c - r) c) t := by
  let τ := fun t : ℝ => 2 * c - t
  have ht (t : ℝ) : τ (τ t) = t := by unfold τ; ring
  let R := fun z : ℝ × ℝ => (τ z.1, z.2)
  have hc : Continuous R := (continuous_const.sub continuous_fst).prodMk continuous_snd
  have hm : MapsTo R (PeanoRectangle c y r M) (PeanoRectangle c y r M) := by
    intro z hz
    refine ⟨?_, hz.2⟩
    change 2 * c - z.1 ∈ Icc (c - r) (c + r)
    constructor <;> linarith [hz.1.1, hz.1.2]
  have hb : Peano.Box (fun z => -f (R z)) c y r M :=
    ⟨h.radius, h.one, (h.cont.comp hc.continuousOn hm).neg, fun z hz => by
      rw [abs_neg]
      exact h.bound _ (hm hz)⟩
  obtain ⟨g, h0, hg, hd⟩ := p927_l36 hb
  have hs : MapsTo τ (Icc (c - r) c) (Icc c (c + r)) := by
    intro t h'
    change 2 * c - t ∈ Icc c (c + r)
    constructor <;> linarith [h'.1, h'.2]
  refine ⟨g ∘ τ, ?_, ?_, ?_⟩
  · change g (2 * c - c) = y
    rwa [show 2 * c - c = c by ring]
  · intro t h'
    have hw := hg _ (hs h')
    have hy : |g (τ t) - y| ≤ M * |τ t - c| := hw.2
    rw [show τ t - c = -(t - c) by unfold τ; ring, abs_neg] at hy
    exact h.mem ⟨h'.1, h'.2.trans h.right.le⟩ hy
  · intro t h'
    have hdτ : HasDerivWithinAt τ (-1) (Icc (c - r) c) t :=
      ((hasDerivAt_id' t).const_sub (2 * c)).hasDerivWithinAt
    have he := (hd (τ t) (hs h')).comp t hdτ hs
    change HasDerivWithinAt (g ∘ τ) (-f (τ (τ t), g (τ t)) * -1) _ _ at he
    rw [ht, neg_mul_neg, mul_one] at he
    exact he

abbrev PeanoLeftHalfByTimeReflection := @p927_l37

theorem p927_l38 {g k : ℝ → ℝ} (hr : 0 < r) (hg : g c = y) (hk : k c = y)
    (hgl : ∀ t ∈ Icc (c - r) c, (t, g t) ∈ PeanoWedge c y r M)
    (hkr : ∀ t ∈ Icc c (c + r), (t, k t) ∈ PeanoWedge c y r M)
    (hdl : ∀ t ∈ Icc (c - r) c, HasDerivWithinAt g (f (t, g t)) (Icc (c - r) c) t)
    (hdr : ∀ t ∈ Icc c (c + r), HasDerivWithinAt k (f (t, k t)) (Icc c (c + r)) t) :
    let v := fun t => if c ≤ t then k t else g t
    v c = y ∧ (∀ t ∈ Icc (c - r) (c + r), (t, v t) ∈ PeanoWedge c y r M) ∧
      ∀ t ∈ Icc (c - r) (c + r), HasDerivWithinAt v (f (t, v t)) (Icc (c - r) (c + r)) t := by
  intro v
  have vl (t) (ht : t ∈ Icc (c - r) c) : v t = g t := by
    rcases ht.2.eq_or_lt with he | he
    · subst t
      simp [v, hg, hk]
    · exact if_neg he.not_ge
  have vr (t) (ht : t ∈ Icc c (c + r)) : v t = k t := if_pos ht.1
  have dl (t) (ht : t ∈ Icc (c - r) c) :
      HasDerivWithinAt v (f (t, v t)) (Icc (c - r) c) t := by
    rw [vl t ht]
    exact (hdl t ht).congr_of_mem vl ht
  have dr (t) (ht : t ∈ Icc c (c + r)) :
      HasDerivWithinAt v (f (t, v t)) (Icc c (c + r)) t := by
    rw [vr t ht]
    exact (hdr t ht).congr_of_mem vr ht
  refine ⟨(vr c ⟨le_rfl, le_add_of_nonneg_right hr.le⟩).trans hk, ?_, ?_⟩
  · intro t ht
    rcases le_total t c with h | h
    · rw [vl t ⟨ht.1, h⟩]
      exact hgl t ⟨ht.1, h⟩
    · rw [vr t ⟨h, ht.2⟩]
      exact hkr t ⟨h, ht.2⟩
  · intro t ht
    rcases lt_trichotomy t c with h | h | h
    · apply (dl t ⟨ht.1, h.le⟩).mono_of_mem_nhdsWithin
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h)]
        with x hx hl using ⟨hx.1, le_of_lt hl⟩
    · subst t
      rw [← Icc_union_Icc_eq_Icc ht.1 ht.2]
      exact (dl c ⟨ht.1, le_rfl⟩).union (dr c ⟨le_rfl, ht.2⟩)
    · apply (dr t ⟨h.le, ht.2⟩).mono_of_mem_nhdsWithin
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h)]
        with x hx hr' using ⟨le_of_lt hr', hx.2⟩

abbrev PeanoGlueMatchingHalfSolutions := @p927_l38

theorem theorem_13_103 {D : Set (Rn 2)} {F : ℝ → ℝ → ℝ}
    (ho : IsOpen D) (hf : ContinuousOn (fun z : Rn 2 => F (z 0) (z 1)) D)
    (h₀ : !₂[c, y] ∈ D) :
    ∃ r : ℝ, 0 < r ∧ ∃ k, PeanoInitialValueProblem D F c y (Icc (c - r) (c + r)) k := by
  let P := fun z : ℝ × ℝ => (!₂[z.1, z.2] : Rn 2)
  have hu : ContinuousOn (Function.uncurry F) (P ⁻¹' D) :=
    hf.comp Picard.coordinates.continuousOn (fun _ hz => hz)
  obtain ⟨r, M, h, hs⟩ := p925_l16 (c := c) (y := y)
    (ho.preimage Picard.coordinates) hu h₀
  obtain ⟨k, hk, hkr, hdr⟩ := p927_l36 h
  obtain ⟨g, hg, hgl, hdl⟩ := p927_l37 h
  obtain ⟨hv, hw, hd⟩ := p927_l38 h.radius hg hk hgl hkr hdl hdr
  exact ⟨r, h.radius, fun t => if c ≤ t then k t else g t,
    ⟨sub_le_self _ h.radius.le, h.right.le⟩, hv, fun t ht => hs (hw t ht).1, hd⟩

abbrev PeanoLocalExistenceForContinuousFields := @theorem_13_103

end Bruckner.ElementaryRealAnalysis.Chapter13
