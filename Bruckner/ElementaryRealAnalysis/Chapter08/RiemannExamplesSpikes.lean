import Bruckner.ElementaryRealAnalysis.Chapter05.LimitCompositionDirichlet
import Bruckner.ElementaryRealAnalysis.Chapter08.RiemannBounds
import Mathlib.Topology.MetricSpace.Infsep

/-! Example 8.14, PDF 535. Keep the exceptional value at zero and use
the strict superlevel set, not the weak threshold from Chapter 5. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter08

open Chapter04 Set
open Chapter05 (DirichletOnUnitInterval)

abbrev p535_l14_obstruction := Chapter05.p320_l04_obstruction
abbrev ZeroIsARationalPointOfContinuity := p535_l14_obstruction

abbrev p535_l14_corrected := Chapter05.p320_l04_corrected
abbrev ContinuityOfTheUnitIntervalDirichletFunction := p535_l14_corrected

abbrev p535_l16 := Chapter05.p319_l15
abbrev DirichletValuesIncludingTheZeroException := p535_l16

local notation "D" => DirichletOnUnitInterval

theorem p535_l18 {ε : ℝ} (hε : 0 < ε) : ∃ q : ℕ, 0 < q ∧ 2 / ε < (q : ℝ) := by
  obtain ⟨q, hq⟩ := exists_nat_gt (2 / ε)
  exact ⟨q, Nat.cast_pos.mp ((div_pos zero_lt_two hε).trans hq), hq⟩

abbrev ChooseReducedDenominatorCutoff := @p535_l18

theorem p535_l19 {q : ℕ} (hq : 0 < q) :
    ∃ E : Finset ℝ, ∀ z : ℝ, z ∈ E ↔ z ∈ Icc (0 : ℝ) 1 ∧ 1 / (q : ℝ) < D z := by
  have h : {z ∈ Icc (0 : ℝ) 1 | 1 / (q : ℝ) < D z}.Finite :=
    (Chapter05.p319_l25 q hq).subset fun _ hz => ⟨hz.1, hz.2.le⟩
  exact ⟨h.toFinset, fun _ => h.mem_toFinset⟩

abbrev FinitelyManyStrictlyLargeDirichletValues := @p535_l19

theorem p535_l20 (E : Finset ℝ) :
    ∃ r : ℝ, 0 < r ∧
      (∀ z ∈ E, ∀ y ∈ E, z ≠ y → 2 * r < |z - y|) ∧
      ∀ u v : ℝ, v - u < r → ((E : Set ℝ) ∩ Icc u v).Subsingleton := by
  obtain ⟨C, hC, hsep⟩ := E.finite_toSet.relatively_discrete
  obtain ⟨ρ, hρ, hp, hlt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hC
  have hρ' := ENNReal.ofReal_pos.mp hp
  have hs (z : ℝ) (hz : z ∈ E) (y : ℝ) (hy : y ∈ E) (hne : z ≠ y) :
      2 * (ρ / 2) < |z - y| := by
    have h := hlt.trans_le (hsep z hz y hy hne)
    rw [edist_dist, Real.dist_eq, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hρ] at h
    linarith
  refine ⟨ρ / 2, half_pos hρ', hs, ?_⟩
  rintro u v huv z ⟨hz, hzu, hzv⟩ y ⟨hy, hyu, hyv⟩
  by_contra hne
  have h : |z - y| ≤ v - u :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  linarith [hs z hz y hy hne]

abbrev SeparateLargeValuesBeforeChoosingTheMesh := p535_l20

theorem p535_l21 {ε r : ℝ} {q : ℕ} (hε : 0 < ε) (hq : 2 / ε < (q : ℝ))
    (hr : 0 < r) (M : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ δ < r ∧ (M : ℝ) * δ < ε / 2 ∧ 1 / (q : ℝ) < ε / 2 ∧
      (M : ℝ) * δ + 1 / (q : ℝ) < ε := by
  have hq' := (div_pos zero_lt_two hε).trans hq
  have hsmall : 1 / (q : ℝ) < ε / 2 := by
    rw [div_lt_iff₀ hq']
    nlinarith only [(div_lt_iff₀ hε).mp hq]
  have hM : 0 < (M : ℝ) + 1 := by positivity
  obtain ⟨δ, hδ, hd⟩ := exists_between (lt_min hr (div_pos (half_pos hε) hM))
  obtain ⟨hdr, hdM⟩ := lt_min_iff.mp hd
  have hlarge : (M : ℝ) * δ < ε / 2 := by
    nlinarith only [hδ, (lt_div_iff₀ hM).mp hdM]
  exact ⟨δ, hδ, hdr, hlarge, hsmall, (add_lt_add hlarge hsmall).trans_eq (add_halves ε)⟩

abbrev MeshAndDenominatorGiveTheTwoHalfEpsilonBounds := @p535_l21

theorem p535_l28 {q : ℕ} {E : Finset ℝ}
    (hE : ∀ z : ℝ, z ∈ E ↔ z ∈ Icc (0 : ℝ) 1 ∧ 1 / (q : ℝ) < D z)
    {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    ((z = 0 ∨ Irrational z) ∧ D z = 0) ∨
      (z ∈ E ∧ 1 / (q : ℝ) < D z) ∨
      (z ∈ RationalPoints ∧ z ≠ 0 ∧ z ∉ E ∧ 0 < D z ∧ D z ≤ 1 / (q : ℝ)) := by
  by_cases h₀ : z = 0
  · exact .inl ⟨.inl h₀, by rw [h₀, p535_l16.1]⟩
  by_cases hr : z ∈ RationalPoints
  · by_cases he : z ∈ E
    · exact .inr (.inl ⟨he, ((hE z).mp he).2⟩)
    exact .inr (.inr ⟨hr, h₀, he, (Chapter05.p319_l20_corrected z).2.mpr ⟨hr, h₀⟩,
      not_lt.mp fun h => he ((hE z).mpr ⟨hz, h⟩)⟩)
  exact .inl ⟨.inr hr, p535_l16.2.1 z hr⟩

abbrev ThreeCasesForEachDirichletTag := @p535_l28

end Bruckner.ElementaryRealAnalysis.Chapter08
