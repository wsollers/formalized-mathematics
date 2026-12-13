import Bruckner.ElementaryRealAnalysis.Chapter13.Ascoli
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-! Exercise 13.12.54. The modulus has domain the nonnegative half-line;
no concavity or subadditivity is part of its definition. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Set

variable {a b : ℝ} {σ : ℝ → ℝ}

def p922_l18 (σ : ℝ → ℝ) : Prop :=
  ContinuousOn σ (Ici 0) ∧ MonotoneOn σ (Ici 0) ∧ σ 0 = 0

abbrev IsContinuityModulus := p922_l18

def p922_l21 (a b : ℝ) (σ : ℝ → ℝ) : Set C(Icc a b, ℝ) :=
  {f | ∀ x y, |f x - f y| ≤ σ |x.val - y.val|}

abbrev CommonModulusClass := p922_l21

theorem exercise_13_12_54_a (hab : a ≤ b) (f : C(Icc a b, ℝ)) :
    ∃ σ, IsContinuityModulus σ ∧ f ∈ CommonModulusClass a b σ := by
  let g := IccExtend hab f
  have hg : Continuous g := continuous_IccExtend_iff.mpr f.continuous
  -- Keep a fixed compact parameter space as the step radius varies.
  let D := Icc a b × Icc (-1 : ℝ) 1
  let G : C(ℝ × D, ℝ) :=
    ⟨fun p => f p.2.1 - g (p.2.1.val + p.2.2.val * p.1), by
      exact (f.continuous.comp continuous_snd.fst).sub
        (hg.comp (continuous_snd.fst.subtype_val.add
          (continuous_snd.snd.subtype_val.mul continuous_fst)))⟩
  let σ (t : ℝ) := ‖G.curry t‖
  have hz (x : Icc a b) : g x.val = f x := IccExtend_of_mem hab f x.property
  have bound (t : ℝ) (x : Icc a b) (z : ℝ) (h : |z| ≤ t) :
      |f x - g (x.val + z)| ≤ σ t := by
    rcases ((abs_nonneg z).trans h).eq_or_lt with ht | ht
    · have he : z = 0 := abs_nonpos_iff.mp (h.trans ht.ge)
      rw [he, add_zero, hz, sub_self, abs_zero]
      exact norm_nonneg _
    let u : Icc (-1 : ℝ) 1 := ⟨z / t, abs_le.mp (by
      rw [abs_div, abs_of_pos ht, div_le_iff₀ ht, one_mul]
      exact h)⟩
    have hu := (G.curry t).norm_coe_le_norm (x, u)
    change ‖f x - g (x.val + z / t * t)‖ ≤ σ t at hu
    rwa [div_mul_cancel₀ _ ht.ne', Real.norm_eq_abs] at hu
  refine ⟨σ, ⟨G.curry.continuous.norm.continuousOn, ?_, ?_⟩, ?_⟩
  · intro s hs t _ hst
    refine ((G.curry s).norm_le (norm_nonneg (G.curry t))).mpr ?_
    rintro ⟨x, u⟩
    rw [Real.norm_eq_abs]
    apply bound t x (u.val * s)
    rw [abs_mul, abs_of_nonneg (show 0 ≤ s from hs)]
    exact (mul_le_of_le_one_left hs (abs_le.mpr u.property)).trans hst
  · apply norm_eq_zero.mpr
    apply ContinuousMap.ext
    intro p
    change f p.1 - g (p.1.val + p.2.val * 0) = 0
    rw [mul_zero, add_zero, hz, sub_self]
  · intro x y
    have h := bound |x.val - y.val| x (y.val - x.val) (abs_sub_comm _ _).le
    rwa [add_sub_cancel, hz] at h

abbrev EveryContinuousIntervalMapHasAModulus := @exercise_13_12_54_a

theorem exercise_13_12_54_b (a b : ℝ) (hσ : IsContinuityModulus σ) :
    UniformEquicontinuous (ascoliFamily (CommonModulusClass a b σ)) := by
  refine (definition_13_100 _).mpr fun ε hε => ?_
  obtain ⟨δ, hd, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (hσ.1 0 (mem_Ici.mpr le_rfl)) ε hε
  refine ⟨δ, hd, fun x y hxy f => (f.property x y).trans_lt ?_⟩
  rw [Subtype.dist_eq, Real.dist_eq] at hxy
  have h := hδ (mem_Ici.mpr (abs_nonneg (x.val - y.val))) (by
    simpa only [Real.dist_eq, sub_zero, abs_abs] using hxy)
  rw [Real.dist_eq, hσ.2.2, sub_zero] at h
  exact (le_abs_self _).trans_lt h

abbrev CommonModulusImpliesEquicontinuity := @exercise_13_12_54_b

theorem exercise_13_12_54_c {M : ℝ} (hM : 0 ≤ M) :
    IsContinuityModulus (fun t => M * t) ∧
      ∀ f : C(Icc a b, ℝ), (∀ x y, |f x - f y| ≤ M * |x.val - y.val|) →
        f ∈ CommonModulusClass a b (fun t => M * t) :=
  ⟨⟨(continuous_const.mul continuous_id).continuousOn,
    fun _ _ _ _ h => mul_le_mul_of_nonneg_left h hM, mul_zero _⟩, fun _ h => h⟩

abbrev LinearModulusForLipschitzMaps := @exercise_13_12_54_c

theorem exercise_13_12_54_d :
    IsContinuityModulus (fun t => t ^ 2) ∧
      (⟨fun x => x.val ^ 2, continuous_subtype_val.pow 2⟩ : C(Icc (0 : ℝ) 1, ℝ)) ∉
        CommonModulusClass 0 1 (fun t => t ^ 2) := by
  refine ⟨⟨(continuous_id.pow 2).continuousOn, fun x hx y _ h =>
    pow_le_pow_left₀ hx h _, by norm_num⟩, fun hh => ?_⟩
  have h := hh ⟨1, by norm_num⟩ ⟨1 / 2, by norm_num⟩
  change |(1 : ℝ) ^ 2 - (1 / 2) ^ 2| ≤ |1 - 1 / 2| ^ 2 at h
  norm_num at h

abbrev SquareModulusDoesNotControlItself := exercise_13_12_54_d

theorem exercise_13_12_54_d_concave (hσ : IsContinuityModulus σ)
    (hc : ConcaveOn ℝ (Ici 0) σ) (ha : 0 ≤ a) :
    (⟨fun x => σ x.val, hσ.1.comp_continuous continuous_subtype_val
      (fun x => ha.trans x.property.1)⟩ : C(Icc a b, ℝ)) ∈ CommonModulusClass a b σ := by
  have step (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) : σ y - σ x ≤ σ (y - x) := by
    rcases (hx.trans hxy).eq_or_lt with hy | hy
    · have h : x = 0 := by linarith
      simp [h, ← hy, hσ.2.2]
    have h₁ := div_nonneg hx hy.le
    have h₂ := div_nonneg (sub_nonneg.mpr hxy) hy.le
    have he : x / y + (y - x) / y = 1 := by rw [← add_div, add_sub_cancel, div_self hy.ne']
    have h₃ := hc.2 (mem_Ici.mpr hy.le) (mem_Ici.mpr le_rfl) h₁ h₂ he
    have h₄ := hc.2 (mem_Ici.mpr hy.le) (mem_Ici.mpr le_rfl) h₂ h₁ ((add_comm _ _).trans he)
    simp only [smul_eq_mul, hσ.2.2, mul_zero, add_zero, div_mul_cancel₀ _ hy.ne'] at h₃ h₄
    have he' : x / y * σ y + (y - x) / y * σ y = σ y := by
      rw [← add_mul, he, one_mul]
    linarith
  have ordered (x y : Icc a b) (h : x.val ≤ y.val) :
      |σ x.val - σ y.val| ≤ σ |x.val - y.val| := by
    have hx := ha.trans x.property.1
    have hm := hσ.2.1 (mem_Ici.mpr hx) (mem_Ici.mpr (hx.trans h)) h
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hm), abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact step _ _ hx h
  intro x y
  change |σ x.val - σ y.val| ≤ σ |x.val - y.val|
  rcases le_total x.val y.val with h | h
  · exact ordered x y h
  · simpa only [abs_sub_comm (σ y.val), abs_sub_comm y.val] using ordered y x h

abbrev ConcaveModulusControlsItselfOnNonnegativeIntervals := @exercise_13_12_54_d_concave

def p922_l28 : Set C(Icc (0 : ℝ) 1, ℝ) :=
  CommonModulusClass 0 1 Real.sqrt ∩ {f | f ⟨0, le_rfl, zero_le_one⟩ = 0}

abbrev AnchoredSquareRootModulusClass := p922_l28

theorem exercise_13_12_54_e :
    IsCompact p922_l28 ∧
      (⟨fun x => Real.sqrt x.val, continuous_subtype_val.sqrt⟩ : C(Icc (0 : ℝ) 1, ℝ)) ∈ p922_l28 ∧
      (⟨fun x => x.val ^ 2, continuous_subtype_val.pow 2⟩ : C(Icc (0 : ℝ) 1, ℝ)) ∉ p922_l28 := by
  have hs : IsContinuityModulus Real.sqrt :=
    ⟨Real.continuous_sqrt.continuousOn, fun _ _ _ _ h => Real.sqrt_le_sqrt h, Real.sqrt_zero⟩
  let z : Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  have hclosed : IsClosed p922_l28 := by
    unfold p922_l28 CommonModulusClass p922_l21
    refine IsClosed.inter ?_ (isClosed_eq (continuous_eval_const z) continuous_const)
    simp only [setOf_forall]
    refine isClosed_iInter fun x => isClosed_iInter fun y => ?_
    exact isClosed_le ((continuous_eval_const x).sub (continuous_eval_const y)).abs continuous_const
  refine ⟨(theorem_13_102 hclosed).mpr ⟨⟨1, zero_lt_one, ?_⟩,
    (exercise_13_12_54_b 0 1 hs).comp (fun f : p922_l28 => ⟨f.val, f.property.1⟩)⟩,
    ⟨exercise_13_12_54_d_concave hs Real.strictConcaveOn_sqrt.concaveOn le_rfl,
      Real.sqrt_zero⟩, ?_⟩
  · intro f x
    have h := f.property.1 x z
    have hz : f.val z = 0 := f.property.2
    rw [hz, sub_zero, show z.val = 0 from rfl, sub_zero, abs_of_nonneg x.property.1] at h
    exact h.trans (Real.sqrt_le_one.mpr x.property.2)
  · intro hf
    have h := hf.1 ⟨1, by norm_num⟩ ⟨1 / 2, by norm_num⟩
    change |(1 : ℝ) ^ 2 - (1 / 2) ^ 2| ≤ Real.sqrt |1 - 1 / 2| at h
    have hh := (Real.le_sqrt (abs_nonneg _) (abs_nonneg _)).mp h
    norm_num at hh

abbrev SquareRootClassCompactContainsRootNotSquare := exercise_13_12_54_e

end Bruckner.ElementaryRealAnalysis.Chapter13
