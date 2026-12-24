import Tao.Analysis1.Chapter11.Sums
import Tao.Analysis2.Chapter08.SignedMovingSeries

/-! PDF 197. A common refinement gives one partition for both
Darboux sums. Its cells can include either, both or neither endpoint. -/

namespace Tao.Analysis2.Chapter08

noncomputable section
open Set Chapter07 Analysis1.Chapter11
open scoped Classical ENNReal

variable {I J : Set ℝ} {P : Finset (Set ℝ)} {f : ℝ → ℝ} {A ε : ℝ}

theorem p197_l24 (hf : RI I f A) (hε : 0 < ε) :
    ∃ P, Part I P ∧ A-ε ≤ weighted id P (lowCell f) ∧
      weighted id P (lowCell f) ≤ A ∧ A ≤ weighted id P (highCell f) ∧
      weighted id P (highCell f) ≤ A+ε := by
  obtain ⟨l,u,h,h₁,h₂⟩ := hf.approx hε
  obtain ⟨P,hP,hl,hu⟩ := exercise_11_2_2_hint h.left h.right
  obtain ⟨hlow,hhigh,_⟩ := envelopes hf.box hf.pos hf.bound
  obtain ⟨ha,hb⟩ := exercise_11_3_5_hint hP hf.bound
  exact ⟨P,hP,h₁.le.trans ((lemma_11_3_11 hP hf.bound hl).2 h.lo),
    (hlow.1 ha).trans_eq hf.low,hf.high.symm.trans_le (hhigh.1 hb),
    ((lemma_11_3_11 hP hf.bound hu).1 h.hi).trans h₂.le⟩

abbrev CommonDarbouxApproximation := @p197_l24

theorem p197_l39 (hJ : Box J) :
    Lebesgue (onLine J) ∧ outer (onLine J) = ENNReal.ofReal (width J) := by
  rcases J.eq_empty_or_nonempty with rfl|hne
  · simp [onLine,p171_l33.1,lemma_7_2_5_v,width,definition_11_1_8]
  have h := exercise_11_1_1_hint hJ hne
  constructor
  · rcases h.forms with e|e|e|e <;> rw [e]
    · exact lemma_7_4_11 _ (.inr (isClosed_Icc.preimage (continuous_apply 0)))
    · exact (lemma_7_4_4_c (lemma_7_4_11 _ (.inr (isClosed_Ici.preimage (continuous_apply 0))))
        (lemma_7_4_11 _ (.inl (isOpen_Iio.preimage (continuous_apply 0))))).1
    · exact (lemma_7_4_4_c (lemma_7_4_11 _ (.inl (isOpen_Ioi.preimage (continuous_apply 0))))
        (lemma_7_4_11 _ (.inr (isClosed_Iic.preimage (continuous_apply 0))))).1
    · exact lemma_7_4_11 _ (.inl (isOpen_Ioo.preimage (continuous_apply 0)))
  exact le_antisymm ((lemma_7_2_5_vii (preimage_mono h.2.2)).trans_eq (closedIntervalCost h.1))
    ((intervalCost h.1).ge.trans (lemma_7_2_5_vii (preimage_mono h.2.1)))

abbrev BoundedIntervalMeasure := @p197_l39

def cellSum (P : Finset (Set ℝ)) (v : Set ℝ → ℝ) (x : Coordinates 1) :=
  ∑ J ∈ P, v J * characteristic (onLine J) x

theorem cellSumAt (hP : Part I P) (v : Set ℝ → ℝ)
    (hJ : J ∈ P) {x : Coordinates 1} (hx : x 0 ∈ J) :
    cellSum P v x = v J := by
  unfold cellSum
  rw [Finset.sum_eq_single_of_mem J hJ]
  · rw [characteristic,indicator_of_mem (show x ∈ onLine J from hx),mul_one]
  intro K hK hne
  have hn : x ∉ onLine K := fun hk => hne (hP.unique _ hK _ hJ _ hk hx)
  rw [characteristic,indicator_of_notMem hn,mul_zero]

theorem p197_l41 (hP : Part I P) (hf : Bound I f) :
    ∀ x ∈ onLine I, cellSum P (lowCell f) x ≤ f (x 0) ∧
      f (x 0) ≤ cellSum P (highCell f) x := by
  intro x hx
  obtain ⟨J,hJ,hxJ⟩ := hP.cover _ hx
  rw [cellSumAt hP _ hJ hxJ,cellSumAt hP _ hJ hxJ]
  exact ⟨csInf_le (hf.sub (hP.sub J hJ)).lo (mem_image_of_mem _ hxJ),
    le_csSup (hf.sub (hP.sub J hJ)).hi (mem_image_of_mem _ hxJ)⟩

abbrev DarbouxStepsBracket := @p197_l41

end

end Tao.Analysis2.Chapter08
