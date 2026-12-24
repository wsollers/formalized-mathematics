import Tao.Analysis2.Chapter08.NonnegativeProperties

/-! PDF 187. For c = 1 − ε the sets where fₖ ≥ c s are measurable,
increase, and exhaust Ω. The case s(x) = 0 needs no strict gap. -/

namespace Tao.Analysis2.Chapter08

noncomputable section
open Set Chapter07
open scoped Classical ENNReal

variable {n : ℕ} {Ω : Set (Coordinates n)}
variable {s : Coordinates n → ℝ} {f : ℕ → Coordinates n → ℝ≥0∞}

def comparison (Ω : Set (Coordinates n)) (f : ℕ → Coordinates n → ℝ≥0∞)
    (s : Coordinates n → ℝ) (c : ℝ) (k : ℕ) :=
  {x ∈ Ω | ENNReal.ofReal (c * s x) ≤ f k x}

theorem p187_l57 (hf : ∀ k, NonnegativeMeasurable Ω (f k))
    (hs : SimpleOn Ω s) (c : ℝ) (k : ℕ) : Lebesgue (comparison Ω f s c k) := by
  letI := hs.2.fintype
  let A (i : s '' Ω) := level Ω s i.val ∩ {x ∈ Ω | ENNReal.ofReal (c * i.val) ≤ f k x}
  have he : comparison Ω f s c k = ⋃ i, A i := by
    ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨hx,ht⟩
      exact ⟨⟨s x,mem_image_of_mem _ hx⟩,⟨hx,rfl⟩,hx,ht⟩
    · rintro ⟨i,⟨hx,hi⟩,_,ht⟩
      exact ⟨hx,by rw [hi]; exact ht⟩
  rw [he]
  exact (lemma_7_4_4_d A fun i => (lemma_7_4_4_c (measurableLevel hs.1 _)
    (closedSuperlevel (hf k) _)).1).1

abbrev ComparisonSetsMeasurable := @p187_l57

theorem p187_l53 (hm : ∀ x ∈ Ω, Monotone (fun k => f k x))
    (hs : Minorant Ω s (fun x => ⨆ k, f k x)) {c : ℝ} (hc : c < 1) :
    Monotone (comparison Ω f s c) ∧ ⋃ k, comparison Ω f s c k = Ω := by
  refine ⟨fun _ _ h x hx => ⟨hx.1,hx.2.trans (hm x hx.1 h)⟩,?_⟩
  refine Subset.antisymm (iUnion_subset fun k x hx => hx.1) ?_
  intro x hx
  rcases (hs.nonneg x hx).eq_or_lt with h | h
  · exact mem_iUnion.mpr ⟨0,hx,by simp [← h]⟩
  have ht : ENNReal.ofReal (c * s x) < ⨆ k, f k x :=
    ((ENNReal.ofReal_lt_ofReal_iff h).mpr (mul_lt_of_lt_one_left h hc)).trans_le
      (hs.below x hx)
  obtain ⟨k,hk⟩ := lt_iSup_iff.mp ht
  exact mem_iUnion.mpr ⟨k,hx,hk.le⟩

abbrev ComparisonSetsExhaust := @p187_l53

end

end Tao.Analysis2.Chapter08
