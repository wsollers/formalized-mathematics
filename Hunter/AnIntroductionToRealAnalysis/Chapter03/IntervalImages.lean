import Hunter.AnIntroductionToRealAnalysis.Chapter03.Intermediate
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic

noncomputable section
namespace Hunter.AnIntroductionToRealAnalysis.Chapter03

open Set Filter Topology Chapter01 Chapter02
open scoped Real

def cubic (x : ℝ) := x - x ^ 3
def peak : ℝ := 2 / (3 * √3)
def critical : ℝ := 1 / √3

lemma peak_pos : 0 < peak := by unfold peak; positivity

lemma critical_facts : critical ^ 2 = 1 / 3 ∧ critical ∈ Ioo (0 : ℝ) 1 ∧
    cubic critical = peak ∧ cubic (-critical) = -peak := by
  have he : critical ^ 2 = 1 / 3 := by
    rw [critical, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), one_pow]
  have hp : 0 < critical := by unfold critical; positivity
  have hm : cubic critical = peak := by
    rw [cubic, pow_succ, he, critical, peak]
    have hp' : 0 < √3 := by positivity
    field_simp <;> ring
  exact ⟨he, ⟨hp, by nlinarith⟩, hm, by rw [← hm]; unfold cubic; ring⟩

theorem p039_l06 {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (h : IsExtrOn cubic (Icc (-1) 1) x) :
    cubic x = 0 ∨ cubic x = peak ∨ cubic x = -peak := by
  rcases hx.1.eq_or_lt with he | hl
  · rw [← he]; left; norm_num [cubic]
  rcases hx.2.eq_or_lt with he | hu
  · rw [he]; left; norm_num [cubic]
  have hd : HasDerivAt cubic (1 - 3 * x ^ 2) x := by
    unfold cubic
    simpa [Pi.sub_def] using (hasDerivAt_id' x).sub (hasDerivAt_pow 3 x)
  have hz := (h.isLocalExtr (Icc_mem_nhds hl hu)).deriv_eq_zero
  rw [hd.deriv] at hz
  have hs : x ^ 2 = critical ^ 2 := by linarith [critical_facts.1]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with he | he
  · rw [he]; exact .inr (.inl critical_facts.2.2.1)
  · rw [he]; exact .inr (.inr critical_facts.2.2.2)

abbrev CubicExtremumCandidates := @p039_l06

theorem example_3_46 :
    ContinuousOn cubic (Icc (-1) 1) ∧ cubic '' Icc (-1) 1 = Icc (-peak) peak ∧
    cubic '' Icc (-1) 1 ≠ Icc (cubic (-1)) (cubic 1) := by
  have hf : ContinuousOn cubic (Icc (-1) 1) :=
    (continuous_id.sub (continuous_id.pow 3)).continuousOn
  obtain ⟨x, hx, y, hy, hl, hu, he⟩ := theorem_3_45 (by norm_num) hf
  have hp := peak_pos
  obtain ⟨_, ⟨hc, ht⟩, h1, h2⟩ := critical_facts
  have hmin := isMinOn_iff.mp hl (-critical) ⟨by linarith, by linarith⟩
  have hmax := isMaxOn_iff.mp hu critical ⟨by linarith, ht.le⟩
  have hxl : cubic x = -peak := by
    rcases p039_l06 hx hl.isExtr with e | e | e <;> linarith
  have hyu : cubic y = peak := by
    rcases p039_l06 hy hu.isExtr with e | e | e <;> linarith
  rw [hxl, hyu] at he
  refine ⟨hf, he, fun hn => ?_⟩
  have hm : peak ∈ cubic '' Icc (-1) 1 := by rw [he]; exact ⟨by linarith, le_rfl⟩
  rw [hn] at hm
  have hle := hm.2
  norm_num [cubic] at hle
  linarith

abbrev ExactCubicImage := example_3_46

def folded (x : ℝ) := x * (2 * x ^ 2 - 1)

theorem p039_l13_counterexample :
    ContinuousOn folded (Icc (-1) 1) ∧ ¬ MonotoneOn folded (Icc (-1) 1) ∧
      ¬ AntitoneOn folded (Icc (-1) 1) ∧
      folded '' Icc (-1) 1 = Icc (folded (-1)) (folded 1) := by
  have hf : ContinuousOn folded (Icc (-1) 1) :=
    (continuous_id.mul ((continuous_const.mul (continuous_id.pow 2)).sub continuous_const)).continuousOn
  refine ⟨hf, ?_, ?_, Subset.antisymm ?_ (intermediate_value_Icc (by norm_num) hf)⟩
  · intro h
    have h' := h (show (0 : ℝ) ∈ Icc (-1) 1 by norm_num)
      (show (1 / 2 : ℝ) ∈ Icc (-1) 1 by norm_num) (by norm_num)
    norm_num [folded] at h'
  · intro h
    have h' := h (show (-1 : ℝ) ∈ Icc (-1) 1 by norm_num)
      (show (1 : ℝ) ∈ Icc (-1) 1 by norm_num) (by norm_num)
    norm_num [folded] at h'
  · rintro _ ⟨x, ⟨hl, hr⟩, rfl⟩
    have h1 : |x| ≤ 1 := abs_le.mpr ⟨hl, hr⟩
    have h2 : |2 * x ^ 2 - 1| ≤ 1 :=
      abs_le.mpr ⟨by nlinarith [sq_nonneg x], by nlinarith⟩
    have h3 : |folded x| ≤ 1 := by
      rw [folded, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) h2).trans h1
    rw [show folded (-1) = -1 by norm_num [folded], show folded 1 = 1 by norm_num [folded]]
    exact abs_le.mp h3

abbrev EndpointFormulaWithoutMonotonicity := p039_l13_counterexample

theorem p039_l13_corrected {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hm : MonotoneOn f (Icc a b)) :
    f '' Icc a b = Icc (f a) (f b) :=
  hf.image_Icc_of_monotoneOn hab hm

abbrev IncreasingEndpointFormula := @p039_l13_corrected

lemma finite_isolated {S : Set ℝ} (hs : S.Finite) : ∀ x ∈ S, x ∉ derivedSet S :=
  fun _ _ h => Set.Infinite.of_accPt h hs

theorem example_3_47 :
    let A := Icc (-1 : ℝ) 1
    let S := Real.sign '' A
    IsCompact A ∧ ¬ ContinuousWithinAt Real.sign A 0 ∧ S = {-1, 0, 1} ∧
      (∀ x ∈ S, x ∉ derivedSet S) ∧ ¬ S.OrdConnected := by
  have he : Real.sign '' Icc (-1) 1 = {-1, 0, 1} := by
    ext y
    constructor
    · rintro ⟨x, _, rfl⟩
      rcases lt_trichotomy x 0 with h | h | h
      · simp [Real.sign_of_neg h]
      · simp [h]
      · simp [Real.sign_of_pos h]
    · simp only [mem_insert_iff, mem_singleton_iff]
      rintro (rfl | rfl | rfl)
      · exact ⟨-1, by norm_num, Real.sign_of_neg (by norm_num)⟩
      · exact ⟨0, by norm_num, Real.sign_zero⟩
      · exact ⟨1, by norm_num, Real.sign_of_pos zero_lt_one⟩
  refine ⟨isCompact_Icc, fun h => example_3_9.1 (h.continuousAt
    (Icc_mem_nhds (by norm_num) (by norm_num))), he, ?_, ?_⟩
  · rw [he]; exact finite_isolated (by simp)
  · rw [he]
    intro h
    have hm := h.out (show (0 : ℝ) ∈ ({-1, 0, 1} : Set ℝ) by simp)
      (show (1 : ℝ) ∈ ({-1, 0, 1} : Set ℝ) by simp)
      (show (1 / 2 : ℝ) ∈ Icc 0 1 by norm_num)
    norm_num at hm

abbrev DiscontinuousThreePointImage := example_3_47

theorem example_3_48 :
    IsCompact separated ∧ ContinuousOn Real.sign separated ∧
    Real.sign '' separated = {-1, 1} ∧
    (∀ x ∈ Real.sign '' separated, x ∉ derivedSet (Real.sign '' separated)) ∧
      ¬ (Real.sign '' separated).OrdConnected := by
  have he : Real.sign '' separated = {-1, 1} := by
    ext y
    simp only [mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (separated_sign hx).imp And.right And.right
    · rintro (rfl | rfl)
      · exact ⟨-1, by norm_num [separated], Real.sign_of_neg (by norm_num)⟩
      · exact ⟨1, by norm_num [separated], Real.sign_of_pos zero_lt_one⟩
  refine ⟨example_3_41.1, example_3_41.2.2.1, he, ?_, ?_⟩
  · rw [he]; exact finite_isolated (by simp)
  · rw [he]
    intro h
    have hm := h.out (show (-1 : ℝ) ∈ ({-1, 1} : Set ℝ) by simp)
      (show (1 : ℝ) ∈ ({-1, 1} : Set ℝ) by simp)
      (show (0 : ℝ) ∈ Icc (-1) 1 by norm_num)
    norm_num at hm

abbrev ContinuousTwoPointImage := example_3_48

theorem example_3_49 :
    IsClosed (Ici (0 : ℝ)) ∧ ¬ BddAbove (Ici (0 : ℝ)) ∧ ContinuousOn decay (Ici 0) ∧
    decay '' Ici 0 = Ioc 0 1 ∧ ¬ IsClosed (decay '' Ici 0) ∧ ¬ IsOpen (decay '' Ici 0) := by
  obtain ⟨hc, hf, he, hn⟩ := example_3_32
  refine ⟨hc, ?_, hf, he, hn, ?_⟩
  · rintro ⟨b, hb⟩
    have h : |b| + 1 ≤ b := hb (show |b| + 1 ∈ Ici (0 : ℝ) by
      exact (by positivity : 0 ≤ |b| + 1))
    linarith [le_abs_self b]
  · rw [he]
    intro ho
    obtain ⟨δ, hd, hs⟩ := (definition_1_12 _).mp ho 1 ⟨zero_lt_one, le_rfl⟩
    have hx := hs (show 1 + δ / 2 ∈ Ioo (1 - δ) (1 + δ) by constructor <;> linarith)
    linarith [hx.2]

abbrev HalfOpenImageOfRay := example_3_49

theorem p039_l27 {I : Set ℝ} {f : ℝ → ℝ} (hi : I.OrdConnected) (hf : ContinuousOn f I) :
    (f '' I).OrdConnected :=
  (hi.isPreconnected.image f hf).ordConnected

abbrev ImagesOfArbitraryIntervals := @p039_l27

end Hunter.AnIntroductionToRealAnalysis.Chapter03
