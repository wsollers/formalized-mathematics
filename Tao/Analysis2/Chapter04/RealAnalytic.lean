import Tao.Analysis2.Chapter04.PowerSeriesDerivative
import Tao.Analysis1.Chapter07.Boundary

/-! Definition 4.2.1, Example 4.2.2, Remark 4.2.13 and Exercise 4.2.2
(PDF 82, 84–85). -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Set Filter Topology Tao.Analysis1.Chapter07
open scoped ENNReal

variable {a x r : ℝ} {c : ℕ → ℝ} {E : Set ℝ} {f : ℝ → ℝ}

abbrev centered (a r : ℝ) := Ioo (a-r) (a+r)

theorem memCentered : x ∈ centered a r ↔ |x-a| < r := by
  rw [abs_lt]
  exact ⟨fun h => ⟨by linarith [h.1],by linarith [h.2]⟩,
    fun h => ⟨by linarith [h.1],by linarith [h.2]⟩⟩

def Expansion (E : Set ℝ) (f : ℝ → ℝ) (a r : ℝ) (c : ℕ → ℝ) :=
  0 < r ∧ centered a r ⊆ E ∧ ENNReal.ofReal r ≤ Radius c ∧
    ∀ x ∈ centered a r, SumsTo (terms a c x) (f x)

def definition_4_2_1 (E : Set ℝ) (f : ℝ → ℝ) (a : ℝ) := ∃ r c, Expansion E f a r c

abbrev RealAnalyticAt := definition_4_2_1

def definition_4_2_1_on (E : Set ℝ) (f : ℝ → ℝ) :=
  IsOpen E ∧ ∀ a ∈ E, RealAnalyticAt E f a

abbrev RealAnalyticOn := definition_4_2_1_on

theorem radiusLowerBound (a : ℝ) (h : ∀ x ∈ centered a r, SeriesConverges (terms a c x)) :
    ENNReal.ofReal r ≤ Radius c := by
  by_contra! hn
  obtain ⟨s,hs,h₁,h₂⟩ := ENNReal.lt_iff_exists_real_btwn.mp hn
  have he : |a+s-a| = s := by rw [add_sub_cancel_left,abs_of_nonneg hs]
  exact theorem_4_1_6_a (a := a) (x := a+s) (c := c) (by rwa [he])
    (h (a+s) (memCentered.mpr (he.trans_lt (ENNReal.ofReal_lt_ofReal_iff'.mp h₂).1)))

theorem expansionOfSums (hr : 0 < r) (hs : centered a r ⊆ E)
    (h : ∀ x ∈ centered a r, SumsTo (terms a c x) (f x)) : Expansion E f a r c :=
  ⟨hr,hs,radiusLowerBound a (fun x hx => ⟨_,h x hx⟩),h⟩

theorem Expansion.interior (h : Expansion E f a r c) : a ∈ interior E :=
  mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
    (Ioo_mem_nhds (by linarith [h.1] : a-r < a) (by linarith [h.1] : a < a+r)) h.2.1)

theorem Expansion.inside (h : Expansion E f a r c) (hx : x ∈ centered a r) :
    x ∈ convergenceInterval a c :=
  lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff h.1).mpr (memCentered.mp hx)) h.2.2.1

theorem Expansion.derivative (h : Expansion E f a r c) (hx : x ∈ centered a r) :
    HasDerivAt f (PowerSeriesSum a (derivativeCoefficients c) x) x := by
  apply (theorem_4_1_6_d (h.inside hx)).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  exact (sumOfConvergentTerms (h.2.2.2 y hy)).symm

theorem p082_l26 (h : RealAnalyticAt E f a) :
    ∃ r > 0, centered a r ⊆ E ∧ ContinuousOn f (centered a r) ∧
      DifferentiableOn ℝ f (centered a r) := by
  obtain ⟨r,c,h⟩ := h
  have hd : DifferentiableOn ℝ f (centered a r) :=
    fun _ hx => (h.derivative hx).differentiableAt.differentiableWithinAt
  exact ⟨r,h.1,h.2.1,hd.continuousOn,hd⟩

abbrev LocalContinuityAndDifferentiability := @p082_l26

def reciprocal (x : ℝ) := 1/(1-x)
def reciprocalCoefficients (a : ℝ) (n : ℕ) := (1-a)⁻¹^(n+1)

theorem reciprocalExpansion (ha : a ≠ 1) :
    Expansion ({1}ᶜ) reciprocal a |1-a| (reciprocalCoefficients a) := by
  have hp := abs_pos.mpr (sub_ne_zero.mpr ha.symm)
  have hs : centered a |1-a| ⊆ ({1}ᶜ : Set ℝ) := by
    intro x hx h
    rw [mem_singleton_iff] at h
    exact lt_irrefl _ (h ▸ memCentered.mp hx)
  apply expansionOfSums hp hs
  intro x hx
  have h₁ : 1-a ≠ 0 := sub_ne_zero.mpr ha.symm
  have h₂ : 1-x ≠ 0 := sub_ne_zero.mpr (show x ≠ 1 from hs hx).symm
  have hr : |(x-a)/(1-a)| < 1 := by
    rw [abs_div,div_lt_one hp]
    exact memCentered.mp hx
  have h := proposition_7_2_14_b ((lemma_7_3_3 _).2 hr).2 (1-a)⁻¹
  have he : terms a (reciprocalCoefficients a) x =
      fun n => (1-a)⁻¹ * ((x-a)/(1-a))^n := by
    funext n
    rw [terms,PowerTerm,definition_4_1_1,reciprocalCoefficients,pow_succ,div_eq_mul_inv,mul_pow]
    ring
  rw [he,show reciprocal x = (1-a)⁻¹ * (1/(1-(x-a)/(1-a))) by
    rw [show 1-(x-a)/(1-a) = (1-x)/(1-a) by field_simp; ring]
    unfold reciprocal
    field_simp]
  exact h

theorem example_4_2_2 :
    Expansion ({1}ᶜ) reciprocal 0 1 (fun _ => 1) ∧
      Expansion ({1}ᶜ) reciprocal 2 1 (fun n => (-1)^(n+1)) := by
  constructor
  · have he : reciprocalCoefficients 0 = fun _ => 1 := by
      funext n
      simp [reciprocalCoefficients]
    simpa [he] using reciprocalExpansion (a := 0) (by norm_num)
  · have he : reciprocalCoefficients 2 = fun n => (-1)^(n+1) := by
      funext n
      norm_num [reciprocalCoefficients]
    rw [← he]
    convert reciprocalExpansion (a := 2) (by norm_num) using 1
    norm_num

abbrev ReciprocalAtZeroAndTwo := example_4_2_2

theorem exercise_4_2_2 : RealAnalyticOn ({1}ᶜ) reciprocal :=
  ⟨isClosed_singleton.isOpen_compl,fun _ ha => ⟨_,_,reciprocalExpansion ha⟩⟩

abbrev ReciprocalAnalyticOffPole := exercise_4_2_2

theorem remark_4_2_13 :
    Expansion ({1}ᶜ) reciprocal 0 1 (fun _ => 1) ∧
    Expansion ({1}ᶜ) reciprocal (1/2) (1/2) (fun n => 2^(n+1)) ∧
    Radius (fun n => 2^(n+1)) = 1/2 := by
  refine ⟨example_4_2_2.1,?_,?_⟩
  · have he : reciprocalCoefficients (1/2) = fun n => 2^(n+1) := by
      funext n
      norm_num [reciprocalCoefficients]
    rw [← he]
    have h := reciprocalExpansion (a := 1/2) (by norm_num)
    norm_num at h
    exact h
  · have hr : Tao.Analysis1.Chapter06.Approaches (ratios (fun n => (2:ℝ)^(n+1))) 2 := by
      apply tendsto_const_nhds.congr
      intro i
      rw [ratios,pow_succ _ (i+1)]
      field_simp
    have ht := p197_l25 0 (fun _ => by positivity) hr
    have growth := ((Tao.Analysis1.Chapter06.EqualEnvelopes ..).mp ht).1
    apply (congrArg (fun L : EReal => L.toENNReal⁻¹) growth).trans
    norm_num [one_div]

abbrev ReciprocalAtDistinctCenters := remark_4_2_13

end

end Tao.Analysis2.Chapter04
