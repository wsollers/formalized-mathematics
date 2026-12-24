import Tao.Analysis2.Chapter08.RiemannPartition

/-! PDF 197. Integrate finite signed sums of cell indicators,
then use both Darboux bounds on the common partition. -/

namespace Tao.Analysis2.Chapter08

noncomputable section
open Set Chapter07 Analysis1.Chapter11
open scoped Classical ENNReal

variable {I : Set ℝ} {P : Finset (Set ℝ)} {f : ℝ → ℝ} {A ε : ℝ}

theorem p197_l58 (hP : Part I P) (v : Set ℝ → ℝ) :
    SimpleOn (onLine I) (cellSum P v) ∧ RealIntegrable (onLine I) (cellSum P v) ∧
    realIntegral (onLine I) (cellSum P v) = weighted id P v := by
  have hm := (p197_l39 hP.base).1
  rw [weighted_all]
  suffices h : ∀ Q : Finset (Set ℝ), Q ⊆ P → SimpleOn (onLine I) (cellSum Q v) ∧
      RealIntegrable (onLine I) (cellSum Q v) ∧
      realIntegral (onLine I) (cellSum Q v) = ∑ J ∈ Q, v J * inc id J from h P Subset.rfl
  intro Q
  induction Q using Finset.induction_on with
  | empty =>
    intro _
    have hz : SimpleOn (onLine I) (fun _ => 0) :=
      ⟨measurableConstant hm 0,(finite_singleton 0).subset (by rintro _ ⟨x,_,rfl⟩; rfl)⟩
    have he : cellSum ∅ v = (fun _ => 0) := funext fun _ => Finset.sum_empty
    rw [he,Finset.sum_empty]
    exact ⟨hz,integrableZero hm,realIntegralZero hm⟩
  | @insert J Q hn ih =>
    intro hs
    obtain ⟨hJ,hQ⟩ := Finset.insert_subset_iff.mp hs
    obtain ⟨hu,hi,he⟩ := ih hQ
    obtain ⟨hM,hc⟩ := p197_l39 (hP.cell J hJ)
    have ht := example_8_1_2 hm hM
    have ht' := (lemma_8_1_3 ht ht (v J)).2
    obtain ⟨hj,hj'⟩ := realIndicatorIntegral hm hM (preimage_mono (hP.sub J hJ))
      (hc.trans_lt ENNReal.ofReal_lt_top)
    obtain ⟨hk,hk'⟩ := proposition_8_3_3_a hj (v J)
    obtain ⟨hl,hl'⟩ := proposition_8_3_3_b hk hi
    have hwidth : 0 ≤ width J := positiveId _ J (hP.cell J hJ) (hP.sub J hJ)
    rw [hk',he,hj',hc,ENNReal.toReal_ofReal hwidth] at hl'
    have eq : cellSum (insert J Q) v =
        (fun x => v J * characteristic (onLine J) x) + cellSum Q v :=
      funext fun x => Finset.sum_insert hn
    rw [eq,Finset.sum_insert hn]
    exact ⟨(lemma_8_1_3 ht' hu 1).1,hl,hl'⟩

abbrev IntegrateDarbouxSteps := @p197_l58

theorem p197_l78 (hf : RI I f A) (hε : 0 < ε) :
    ∃ l u, RealIntegrable (onLine I) l ∧ RealIntegrable (onLine I) u ∧
      (∀ x ∈ onLine I, l x ≤ f (x 0) ∧ f (x 0) ≤ u x) ∧
      A-ε ≤ realIntegral (onLine I) l ∧ realIntegral (onLine I) l ≤ A ∧
      A ≤ realIntegral (onLine I) u ∧ realIntegral (onLine I) u ≤ A+ε := by
  obtain ⟨P,hP,h⟩ := p197_l24 hf hε
  obtain ⟨_,hl,hl'⟩ := p197_l58 hP (lowCell f)
  obtain ⟨_,hu,hu'⟩ := p197_l58 hP (highCell f)
  exact ⟨_,_,hl,hu,p197_l41 hP hf.bound,by rw [hl',hu']; exact h⟩

abbrev IntegrableStepsNearIntegral := @p197_l78

end

end Tao.Analysis2.Chapter08
