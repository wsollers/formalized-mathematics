import Bruckner.ElementaryRealAnalysis.Chapter05.MonotoneLimits
import Bruckner.ElementaryRealAnalysis.Chapter06.Density
import Bruckner.ElementaryRealAnalysis.Chapter07.LocalExtrema

/-! §7.5, Exercise 8. It suffices to test nondegenerate closed intervals.
On a weakly monotone interval, a repeated value forces a constant piece. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter07

open Set

def p448_l24 (f : ℝ → ℝ) : Prop :=
  ∀ a b : ℝ, a < b → ¬ StrictMonoOn f (Icc a b) ∧ ¬ StrictAntiOn f (Icc a b) ∧
    ¬ ∃ c, ∀ x ∈ Icc a b, f x = c

abbrev NowhereMonotonic := p448_l24

variable {f : ℝ → ℝ}

theorem p448_l24_iff (f : ℝ → ℝ) :
    NowhereMonotonic f ↔ ∀ a b, a < b → ¬ Chapter05.MonotonicOn f (Icc a b) := by
  constructor
  · intro h a b hab hm
    rcases hm with hi | hd
    · apply (h a b hab).1
      intro x hx y hy hxy
      apply (hi hx hy hxy.le).lt_of_ne
      intro he
      apply (h x y hxy).2.2
      refine ⟨f x, fun t ht => ?_⟩
      have ht' : t ∈ Icc a b := ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩
      exact le_antisymm ((hi ht' hy ht.2).trans he.ge) (hi hx ht' ht.1)
    · apply (h a b hab).2.1
      intro x hx y hy hxy
      apply (hd hx hy hxy.le).lt_of_ne
      intro he
      apply (h x y hxy).2.2
      refine ⟨f x, fun t ht => ?_⟩
      have ht' : t ∈ Icc a b := ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩
      exact le_antisymm (hd hx ht' ht.1) (he.ge.trans (hd ht' hy ht.2))
  · intro h a b hab
    refine ⟨fun hi => h a b hab (Or.inl hi.monotoneOn),
      fun hd => h a b hab (Or.inr hd.antitoneOn), ?_⟩
    rintro ⟨c, hc⟩
    exact h a b hab (Or.inl fun x hx y hy _ => (hc x hx).le.trans (hc y hy).ge)

abbrev NowhereMonotonicIffNoWeaklyMonotonePiece := p448_l24_iff

private theorem densePeaks (hf : Continuous f) (h : NowhereMonotonic f) :
    Dense {x | IsLocalMax f x} := by
  apply (Chapter06.definition_6_1 _).mpr
  intro a b hab
  obtain ⟨m, ham, hmb⟩ := exists_between hab
  have rise : ∃ x ∈ Icc a m, ∃ y ∈ Icc a m, x ≤ y ∧ f x < f y := by
    by_contra hn
    apply (p448_l24_iff f).mp h a m ham
    exact Or.inr fun x hx y hy hxy => le_of_not_gt fun he => hn ⟨x, hx, y, hy, hxy, he⟩
  have fall : ∃ u ∈ Icc m b, ∃ v ∈ Icc m b, u ≤ v ∧ f v < f u := by
    by_contra hn
    apply (p448_l24_iff f).mp h m b hmb
    exact Or.inl fun u hu v hv huv => le_of_not_gt fun he => hn ⟨u, hu, v, hv, huv, he⟩
  obtain ⟨x, hx, y, hy, hxy, hlt⟩ := rise
  obtain ⟨u, hu, v, hv, huv, hgt⟩ := fall
  obtain ⟨z, hz, hmax⟩ := (p445_l39 (hx.2.trans hv.1) hf.continuousOn).1
  have hl : x < z := hz.1.lt_of_ne fun he =>
    hlt.not_ge ((isMaxOn_iff.mp hmax y ⟨hxy, hy.2.trans hv.1⟩).trans (congrArg f he).ge)
  have hr : z < v := hz.2.lt_of_ne fun he =>
    hgt.not_ge ((isMaxOn_iff.mp hmax u ⟨hx.2.trans hu.1, huv⟩).trans (congrArg f he).le)
  exact ⟨z, hmax.isLocalMax (Icc_mem_nhds hl hr), hx.1.trans_lt hl, hr.trans_le hv.2⟩

theorem p448_l25 (hf : Continuous f) (h : NowhereMonotonic f) :
    Dense {x | IsLocalMax f x} ∧ Dense {x | IsLocalMin f x} := by
  have hn : NowhereMonotonic (fun x => -f x) := by
    apply (p448_l24_iff _).mpr
    intro a b hab hm
    apply (p448_l24_iff f).mp h a b hab
    rcases hm with hi | hd
    · exact Or.inr fun _ hx _ hy hxy => neg_le_neg_iff.mp (hi hx hy hxy)
    · exact Or.inl fun _ hx _ hy hxy => neg_le_neg_iff.mp (hd hx hy hxy)
  refine ⟨densePeaks hf h, (densePeaks hf.neg hn).mono ?_⟩
  intro x hx
  have hm : IsLocalMax (fun y => -f y) x := hx
  change IsLocalMin f x
  simpa only [neg_neg] using hm.neg

abbrev MaximaAndMinimaSeparatelyDense := @p448_l25

theorem exercise_7_5_8 (hf : Continuous f) (h : NowhereMonotonic f) :
    Chapter06.DenseIn (f '' {x | IsLocalMax f x}) (range f) ∧
    Chapter06.DenseIn (f '' {x | IsLocalMin f x}) (range f) ∧
    Chapter06.DenseIn (f '' {x | IsLocalExtr f x}) (range f) := by
  obtain ⟨hM, hm⟩ := p448_l25 hf h
  have he : Dense {x | IsLocalExtr f x} := hM.mono fun _ hx => Or.inr hx
  exact ⟨(Chapter06.note_147 hf hM).1, (Chapter06.note_147 hf hm).1,
    (Chapter06.note_147 hf he).1⟩

abbrev ExtremalValuesDenseInTheRange := @exercise_7_5_8

end Bruckner.ElementaryRealAnalysis.Chapter07
