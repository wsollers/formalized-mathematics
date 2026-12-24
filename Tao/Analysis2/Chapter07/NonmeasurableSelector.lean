import Tao.Analysis2.Chapter07.FiniteSplits
import Tao.Analysis2.Chapter07.FiniteFailure

/-! Exercise 7.4.5, PDF 176. If the representatives were measurable,
the finite family in Proposition 7.3.3 would be measurable too. -/

namespace Tao.Analysis2.Chapter07

noncomputable section
open Set Function

theorem exercise_7_4_5 {s} (hs : selector s) : ¬ Lebesgue (onLine (transversal s)) := by
  intro h
  obtain ⟨n,hn,h₁⟩ := p170_l44 hs
  letI := p170_l10.2
  let e : Fin (3*n) ↪ ShortRational := Fin.valEmbedding.trans (Infinite.natEmbedding _)
  let A (i) := onLine (shortTranslate s (e i))
  have hm (i) : Lebesgue (A i) := by
    let r := ((e i).val : ℝ)
    have he : A i = translate (fun _ => r) (onLine (transversal s)) := by
      ext x
      rw [translatedPoint]
      change (∃ y ∈ transversal s, r + y = x 0) ↔ -r + x 0 ∈ transversal s
      constructor
      · rintro ⟨y,hy,hx⟩
        simpa [← hx] using hy
      · exact fun hx => ⟨_,hx,by simp⟩
    rw [he]
    exact (lemma_7_4_4_b _ h).1
  have hd : Pairwise (Disjoint on A) := by
    intro i j hij
    exact (shortDisjoint hs (e.injective.ne hij)).preimage _
  obtain ⟨hu,hl⟩ := p170_l45 hs hn h₁ e
  have he := (lemma_7_4_5 hm hd).2
  unfold outerLine onLine at hu hl
  rw [preimage_iUnion] at hu
  exact (hu.trans_lt hl).ne he

abbrev RepresentativeSetNonmeasurable := @exercise_7_4_5

theorem remark_7_4_6 : ∃ E : Set (Coordinates 1), ¬ Lebesgue E := by
  obtain ⟨s,hs⟩ := p169_l29
  exact ⟨_,exercise_7_4_5 hs⟩

abbrev NonmeasurableSetsExist := remark_7_4_6
abbrev p160_l18 := remark_7_4_6
abbrev NonmeasurableSetWarning := p160_l18

end

end Tao.Analysis2.Chapter07
