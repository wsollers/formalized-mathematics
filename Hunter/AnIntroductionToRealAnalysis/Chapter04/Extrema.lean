import Hunter.AnIntroductionToRealAnalysis.Chapter04.Sides
import Mathlib.Analysis.Calculus.LocalExtr.Basic

noncomputable section
namespace Hunter.AnIntroductionToRealAnalysis.Chapter04

open Filter Set Topology

variable {f : ℝ → ℝ} {a b c d : ℝ} {A : Set ℝ}

theorem definition_4_24 (f : ℝ → ℝ) (hc : c ∈ A) :
    (IsMaxOn f A c ↔ ∀ x ∈ A, f x ≤ f c) ∧
    (IsMinOn f A c ↔ ∀ x ∈ A, f c ≤ f x) ∧
    (IsLocalMaxOn f A c ↔ ∃ U ∈ 𝓝 c, ∀ x ∈ A ∩ U, f x ≤ f c) ∧
    (IsLocalMinOn f A c ↔ ∃ U ∈ 𝓝 c, ∀ x ∈ A ∩ U, f c ≤ f x) ∧
    (IsExtrOn f A c ↔ IsMinOn f A c ∨ IsMaxOn f A c) ∧
    (IsLocalExtrOn f A c ↔ IsLocalMinOn f A c ∨ IsLocalMaxOn f A c) := by
  have test (p : ℝ → Prop) : (∀ᶠ x in 𝓝[A] c, p x) ↔ ∃ U ∈ 𝓝 c, ∀ x ∈ A ∩ U, p x := by
    change {x | p x} ∈ 𝓝[A] c ↔ _
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    exact ⟨fun ⟨u, hu, h⟩ => ⟨u, hu, fun x hx => h ⟨hx.2, hx.1⟩⟩,
      fun ⟨u, hu, h⟩ => ⟨u, hu, fun x hx => h x ⟨hx.2, hx.1⟩⟩⟩
  exact ⟨Iff.rfl, Iff.rfl, test (fun x => f x ≤ f c), test (fun x => f c ≤ f x),
    Iff.rfl, Iff.rfl⟩

abbrev GlobalAndRelativeExtrema := @definition_4_24

theorem theorem_4_25 (hc : c ∈ interior A) (he : IsLocalExtrOn f A c)
    (hd : DifferentiableAt ℝ f c) : deriv f c = 0 :=
  (he.isLocalExtr (mem_interior_iff_mem_nhds.mp hc)).hasDerivAt_eq_zero hd.hasDerivAt

abbrev InteriorFermat := @theorem_4_25

theorem p054_l16 (hc : c ∈ interior A) :
    (IsLocalMaxOn f A c →
      (∀ᶠ h in 𝓝[>] (0 : ℝ), quotient f c h ≤ 0) ∧
      (∀ᶠ h in 𝓝[<] (0 : ℝ), 0 ≤ quotient f c h)) ∧
    (IsLocalMinOn f A c →
      (∀ᶠ h in 𝓝[>] (0 : ℝ), 0 ≤ quotient f c h) ∧
      (∀ᶠ h in 𝓝[<] (0 : ℝ), quotient f c h ≤ 0)) := by
  have ht : Tendsto (fun h => c + h) (𝓝 (0 : ℝ)) (𝓝[A] c) := by
    rw [nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp hc)]
    simpa [Pi.add_def] using (continuous_const.add continuous_id : Continuous (fun x : ℝ => c + x)).tendsto 0
  constructor
  · intro h
    have he := ht.eventually (show ∀ᶠ x in 𝓝[A] c, f x ≤ f c from h)
    constructor
    · filter_upwards [he.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t hx hp
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (le_of_lt hp)
    · filter_upwards [he.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t hx hp
      exact div_nonneg_of_nonpos (sub_nonpos.mpr hx) (le_of_lt hp)
  · intro h
    have he := ht.eventually (show ∀ᶠ x in 𝓝[A] c, f c ≤ f x from h)
    constructor
    · filter_upwards [he.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t hx hp
      exact div_nonneg (sub_nonneg.mpr hx) (le_of_lt hp)
    · filter_upwards [he.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t hx hp
      exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx) (le_of_lt hp)

abbrev ExtremalSecantSigns := @p054_l16

theorem p054_l44 :
    IsMinOn (id : ℝ → ℝ) (Icc 0 1) 0 ∧ HasDerivWithinAt (id : ℝ → ℝ) 1 (Ioi 0) 0 ∧
    deriv (id : ℝ → ℝ) 0 ≠ 0 :=
  ⟨fun _ hx => hx.1, (hasDerivAt_id _).hasDerivWithinAt,
    by rw [(hasDerivAt_id _).deriv]; exact one_ne_zero⟩

abbrev NonstationaryEndpointMinimum := p054_l44

theorem p054_l46 (hab : a < b) :
    (HasDerivWithinAt f d (Ioi a) a →
      (IsLocalMaxOn f (Icc a b) a → d ≤ 0) ∧ (IsLocalMinOn f (Icc a b) a → 0 ≤ d)) ∧
    (HasDerivWithinAt f d (Iio b) b →
      (IsLocalMaxOn f (Icc a b) b → 0 ≤ d) ∧ (IsLocalMinOn f (Icc a b) b → d ≤ 0)) := by
  have ha : 𝓝[>] a ≤ 𝓝[Icc a b] a := nhdsWithin_le_of_mem (Icc_mem_nhdsGT hab)
  have hb : 𝓝[<] b ≤ 𝓝[Icc a b] b := nhdsWithin_le_of_mem (Icc_mem_nhdsLT hab)
  constructor
  · intro h
    have ht := (hasDerivWithinAt_iff_tendsto_slope' (by simp)).mp h
    constructor
    · intro hm
      apply le_of_tendsto ht
      filter_upwards [ha hm, self_mem_nhdsWithin] with y hy hp
      rw [slope_def_field]
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy) (sub_nonneg.mpr (le_of_lt hp))
    · intro hm
      apply ge_of_tendsto ht
      filter_upwards [ha hm, self_mem_nhdsWithin] with y hy hp
      rw [slope_def_field]
      exact div_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr (le_of_lt hp))
  · intro h
    have ht := (hasDerivWithinAt_iff_tendsto_slope' (by simp)).mp h
    constructor
    · intro hm
      apply ge_of_tendsto ht
      filter_upwards [hb hm, self_mem_nhdsWithin] with y hy hp
      rw [slope_def_field]
      exact div_nonneg_of_nonpos (sub_nonpos.mpr hy) (sub_nonpos.mpr (le_of_lt hp))
    · intro hm
      apply le_of_tendsto ht
      filter_upwards [hb hm, self_mem_nhdsWithin] with y hy hp
      rw [slope_def_field]
      exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hy) (sub_nonpos.mpr (le_of_lt hp))

abbrev InwardEndpointSigns := @p054_l46

def definition_4_26 (f : ℝ → ℝ) (A : Set ℝ) (c : ℝ) :=
  c ∈ interior A ∧ (¬ DifferentiableAt ℝ f c ∨ HasDerivAt f 0 c)

abbrev CriticalPoint := definition_4_26

def p054_l52 (f : ℝ → ℝ) (A : Set ℝ) (c : ℝ) := c ∈ interior A ∧ HasDerivAt f 0 c

abbrev StationaryPoint := p054_l52

theorem p054_l54 (hc : c ∈ A) (he : IsExtrOn f A c) :
    c ∈ frontier A ∨ (c ∈ interior A ∧ ¬ DifferentiableAt ℝ f c) ∨ StationaryPoint f A c := by
  by_cases h : c ∈ interior A
  · by_cases hd : DifferentiableAt ℝ f c
    · exact .inr (.inr ⟨h, hd.hasDerivAt.congr_deriv (theorem_4_25 h he.localize hd)⟩)
    · exact .inr (.inl ⟨h, hd⟩)
  · exact .inl ⟨subset_closure hc, h⟩

abbrev ExtremumCandidates := @p054_l54

end Hunter.AnIntroductionToRealAnalysis.Chapter04
