import Tao.Analysis2.Chapter08.NonnegativeSeries

/-! The moving bump on PDF 189. The half-open interval has
unit length by squeezing between the open and closed intervals. -/

namespace Tao.Analysis2.Chapter08

noncomputable section
open Set Chapter07 Filter Topology
open scoped Classical ENNReal

variable {n : ℕ} {Ω E : Set (Coordinates n)}

def indicatorValue (E : Set (Coordinates n)) := E.indicator (fun _ => (1:ℝ≥0∞))

theorem indicatorFacts (hΩ : Lebesgue Ω) (he : Lebesgue E) (hs : E ⊆ Ω) :
    NonnegativeMeasurable Ω (indicatorValue E) ∧
    nonnegativeIntegral Ω (indicatorValue E) = outer E := by
  have hi : indicatorValue E = fun x => ENNReal.ofReal (characteristic E x) := by
    funext x
    by_cases hx : x ∈ E <;> simp [indicatorValue,characteristic,hx]
  rw [hi]
  have h := example_8_1_2 hΩ he
  exact ⟨castSimpleMeasurable h (fun x _ => indicatorNonneg E x),
    (p185_l45 h (fun x _ => indicatorNonneg E x)).trans (integralCharacteristic he hs)⟩

theorem p159_l11_constructed (hΩ : Lebesgue Ω) :
    nonnegativeIntegral Ω (fun _ => 1) = outer Ω := by
  have h : EqOn (fun _ => (1:ℝ≥0∞)) (indicatorValue Ω) Ω :=
    fun _ hx => (indicator_of_mem hx (fun _ => (1:ℝ≥0∞))).symm
  exact (integralCongr h).trans (indicatorFacts hΩ hΩ Subset.rfl).2

abbrev UnitIntegralOnConstructedSpace := @p159_l11_constructed

def bumpInterval (k : ℕ) := onLine (Ico ((k:ℝ)+1) (k+1+1))
def movingBump (k : ℕ) := indicatorValue (bumpInterval k)

theorem bumpMeasurable (k : ℕ) : Lebesgue (bumpInterval k) := by
  have he : bumpInterval k = onLine (Ici ((k:ℝ)+1)) ∩ onLine (Iio (k+1+1)) := rfl
  rw [he]
  exact (lemma_7_4_4_c (lemma_7_4_11 _ (.inr (isClosed_Ici.preimage (continuous_apply 0))))
    (lemma_7_4_11 _ (.inl (isOpen_Iio.preimage (continuous_apply 0))))).1

theorem bumpMeasure (k : ℕ) : outer (bumpInterval k) = 1 := by
  let a : ℝ := k+1
  have h : a ≤ a+1 := by linarith
  have h₁ : outerLine (Ioo a (a+1)) = 1 := by simpa using intervalCost h
  have h₂ : outerLine (Icc a (a+1)) = 1 := by simpa using closedIntervalCost h
  exact le_antisymm ((lemma_7_2_5_vii (preimage_mono Ico_subset_Icc_self)).trans_eq h₂)
    (h₁.ge.trans (lemma_7_2_5_vii (preimage_mono Ioo_subset_Ico_self)))

theorem p189_l78 :
    (∀ k, NonnegativeMeasurable univ (movingBump k)) ∧
    (∀ x, Tendsto (fun k => movingBump k x) atTop (𝓝 0)) ∧
    (∀ k, nonnegativeIntegral univ (movingBump k) = 1) ∧
    Tendsto (fun k => nonnegativeIntegral univ (movingBump k)) atTop (𝓝 1) ∧
    nonnegativeIntegral (univ : Set (Coordinates 1)) (fun _ => 0) ≠ 1 := by
  have hi (k) := indicatorFacts p171_l33.2 (bumpMeasurable k) (subset_univ _)
  have h (k) : nonnegativeIntegral univ (movingBump k) = 1 :=
    (hi k).2.trans (bumpMeasure k)
  refine ⟨fun k => (hi k).1,?_,h,?_,?_⟩
  · intro x
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨m,hm⟩ := exists_nat_gt (x 0)
    filter_upwards [eventually_ge_atTop m] with k hk
    have hs : x ∉ bumpInterval k := by
      intro hx
      have : (k:ℝ)+1 ≤ x 0 := hx.1
      linarith [show (m:ℝ) ≤ k by exact_mod_cast hk]
    exact (indicator_of_notMem hs (fun _ => (1:ℝ≥0∞))).symm
  · simp only [h]
    exact tendsto_const_nhds
  · rw [integralZero p171_l33.2]
    exact zero_ne_one

abbrev MovingBumpFailure := p189_l78

end

end Tao.Analysis2.Chapter08
