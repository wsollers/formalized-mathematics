import Hunter.AnIntroductionToRealAnalysis.Chapter02.Counterexamples
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

noncomputable section
namespace Hunter.AnIntroductionToRealAnalysis.Chapter02

open Filter Set Topology
open scoped Real

abbrev rightSide (A : Set ℝ) (c : ℝ) := 𝓝[>] c ⊓ 𝓟 A
abbrev leftSide (A : Set ℝ) (c : ℝ) := 𝓝[<] c ⊓ 𝓟 A
abbrev upperTail (A : Set ℝ) := atTop ⊓ 𝓟 A
abbrev lowerTail (A : Set ℝ) := atBot ⊓ 𝓟 A

variable {A : Set ℝ} {c : ℝ} {P : ℝ → Prop}

theorem p018_l19 (F G : Filter ℝ) [F.IsCountablyGenerated] (A : Set ℝ) (f : ℝ → ℝ) :
    Tendsto f (F ⊓ 𝓟 A) G ↔
      ∀ u : ℕ → ℝ, (∀ i, u i ∈ A) → Tendsto u atTop F → Tendsto (f ∘ u) atTop G := by
  constructor
  · intro h u hu ht
    exact h.comp (tendsto_inf.mpr ⟨ht, tendsto_principal.mpr (Eventually.of_forall hu)⟩)
  · intro h
    by_contra hn
    obtain ⟨s, hs, hb⟩ := not_tendsto_iff_exists_frequently_notMem.mp hn
    obtain ⟨u, ht, hu⟩ := exists_seq_forall_of_frequently (frequently_inf_principal.mp hb)
    obtain ⟨i, hi⟩ := ((h u (fun i => (hu i).1) ht).eventually_mem hs).exists
    exact (hu i).2 hi

abbrev SequentialTestForAllDirections := p018_l19

lemma eventually_right :
    (∀ᶠ x in rightSide A c, P x) ↔ ∃ δ > 0, ∀ x ∈ A, c < x → x < c + δ → P x := by
  rw [rightSide, eventually_inf_principal, (nhdsGT_basis c).eventually_iff]
  constructor
  · rintro ⟨b, hb, h⟩
    exact ⟨b - c, sub_pos.mpr hb, fun x hx hl hr => h ⟨hl, by linarith⟩ hx⟩
  · rintro ⟨δ, hd, h⟩
    exact ⟨c + δ, by linarith, fun x hx ha => h x ha hx.1 hx.2⟩

lemma eventually_left :
    (∀ᶠ x in leftSide A c, P x) ↔ ∃ δ > 0, ∀ x ∈ A, c - δ < x → x < c → P x := by
  rw [leftSide, eventually_inf_principal, (nhdsLT_basis c).eventually_iff]
  constructor
  · rintro ⟨a, ha, h⟩
    exact ⟨c - a, sub_pos.mpr ha, fun x hx hl hr => h ⟨by linarith, hr⟩ hx⟩
  · rintro ⟨δ, hd, h⟩
    exact ⟨c - δ, by linarith, fun x hx ha => h x ha hx.1 hx.2⟩

theorem definition_2_9 (_hc : c ∈ derivedSet A) (f : ℝ → ℝ) (L : ℝ) :
    (Tendsto f (rightSide A c) (𝓝 L) ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x ∈ A, c < x → x < c + δ → |f x - L| < ε) ∧
    (Tendsto f (leftSide A c) (𝓝 L) ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x ∈ A, c - δ < x → x < c → |f x - L| < ε) := by
  constructor <;> simp only [Metric.tendsto_nhds, eventually_right, eventually_left, Real.dist_eq]

abbrev SideLimitCriteria := @definition_2_9

lemma side_neBot (A : Set ℝ) (c : ℝ) :
    ((rightSide A c).NeBot ↔ c ∈ derivedSet (A ∩ Ioi c)) ∧
    ((leftSide A c).NeBot ↔ c ∈ derivedSet (A ∩ Iio c)) := by
  have hr : (A ∩ Ioi c) \ {c} = Ioi c ∩ A := by
    ext x
    exact ⟨fun h => ⟨h.1.2, h.1.1⟩, fun h => ⟨⟨h.2, h.1⟩, (show c < x from h.1).ne'⟩⟩
  have hl : (A ∩ Iio c) \ {c} = Iio c ∩ A := by
    ext x
    exact ⟨fun h => ⟨h.1.2, h.1.1⟩, fun h => ⟨⟨h.2, h.1⟩, (show x < c from h.1).ne⟩⟩
  rw [← approach_neBot, ← approach_neBot]
  constructor <;> simp only [approach, hr, hl, nhdsWithin_inter', rightSide, leftSide]

theorem example_2_10 :
    Tendsto Real.sign (𝓝[>] 0) (𝓝 1) ∧ Tendsto Real.sign (𝓝[<] 0) (𝓝 (-1)) :=
  ⟨tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun _ hx =>
    (Real.sign_of_pos hx).symm),
   tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun _ hx =>
    (Real.sign_of_neg hx).symm)⟩

abbrev SignSideLimits := example_2_10

theorem p018_l38 : ¬ ∃ L, Tendsto Real.sin atTop (𝓝 L) := by
  rintro ⟨L, h⟩
  have he (θ : ℝ) : L = Real.sin θ := by
    apply tendsto_nhds_unique (h.comp (phase_tendsto θ))
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun i => by
      simpa only [wave, sample, one_div, inv_inv, Function.comp_apply] using
        (wave_sample θ i).symm)
  have h01 := (he 0).symm.trans (he (π / 2))
  rw [Real.sin_zero, Real.sin_pi_div_two] at h01
  exact zero_ne_one h01

abbrev SineHasNoValueAtInfinity := p018_l38

lemma eventually_upper :
    (∀ᶠ x in upperTail A, P x) ↔ ∃ M : ℝ, ∀ x ∈ A, M < x → P x := by
  rw [upperTail, eventually_inf_principal, atTop_basis_Ioi.eventually_iff]
  exact ⟨fun ⟨M, _, h⟩ => ⟨M, fun _ hx hM => h hM hx⟩,
    fun ⟨M, h⟩ => ⟨M, trivial, fun x hM hx => h x hx hM⟩⟩

lemma eventually_lower :
    (∀ᶠ x in lowerTail A, P x) ↔ ∃ m : ℝ, ∀ x ∈ A, x < m → P x := by
  rw [lowerTail, eventually_inf_principal, atBot_basis_Iio.eventually_iff]
  exact ⟨fun ⟨m, _, h⟩ => ⟨m, fun _ hx hm => h hm hx⟩,
    fun ⟨m, h⟩ => ⟨m, trivial, fun x hm hx => h x hx hm⟩⟩

theorem definition_2_11 (A : Set ℝ) (f : ℝ → ℝ) (L : ℝ) :
    (¬ BddAbove A → (Tendsto f (upperTail A) (𝓝 L) ↔
      ∀ ε > 0, ∃ M : ℝ, ∀ x ∈ A, M < x → |f x - L| < ε)) ∧
    (¬ BddBelow A → (Tendsto f (lowerTail A) (𝓝 L) ↔
      ∀ ε > 0, ∃ m : ℝ, ∀ x ∈ A, x < m → |f x - L| < ε)) := by
  constructor <;> intro _ <;>
    simp only [Metric.tendsto_nhds, eventually_upper, eventually_lower, Real.dist_eq]

abbrev FiniteTailCriteria := definition_2_11

lemma tails_neBot (A : Set ℝ) :
    ((upperTail A).NeBot ↔ ¬ BddAbove A) ∧ ((lowerTail A).NeBot ↔ ¬ BddBelow A) := by
  rw [upperTail, lowerTail, ← frequently_mem_iff_neBot, ← frequently_mem_iff_neBot,
    frequently_atTop', frequently_atBot', not_bddAbove_iff, not_bddBelow_iff]
  constructor <;> simp only [and_comm]

def inverseDomain (A : Set ℝ) : Set ℝ := (fun x : ℝ => 1 / x) ⁻¹' A

lemma map_inverse_right (A : Set ℝ) :
    map (fun x : ℝ => 1 / x) (rightSide (inverseDomain A) 0) = upperTail A := by
  rw [rightSide, inverseDomain, map_inf_principal_preimage]
  simp only [one_div]
  exact congrArg (fun F => F ⊓ 𝓟 A) (show map (fun x : ℝ => x⁻¹) (𝓝[>] 0) = atTop from
    inv_nhdsGT_zero)

lemma map_inverse_left (A : Set ℝ) :
    map (fun x : ℝ => 1 / x) (leftSide (inverseDomain A) 0) = lowerTail A := by
  rw [leftSide, inverseDomain, map_inf_principal_preimage]
  simp only [one_div]
  exact congrArg (fun F => F ⊓ 𝓟 A) (show map (fun x : ℝ => x⁻¹) (𝓝[<] 0) = atBot from
    inv_nhdsLT_zero)

theorem p019_l04 (A : Set ℝ) (f : ℝ → ℝ) (G : Filter ℝ) :
    (¬ BddAbove A → (rightSide (inverseDomain A) 0).NeBot ∧
      (Tendsto f (upperTail A) G ↔
        Tendsto (fun t => f (1 / t)) (rightSide (inverseDomain A) 0) G)) ∧
    (¬ BddBelow A → (leftSide (inverseDomain A) 0).NeBot ∧
      (Tendsto f (lowerTail A) G ↔
        Tendsto (fun t => f (1 / t)) (leftSide (inverseDomain A) 0) G)) := by
  constructor
  · intro h
    have hn := (tails_neBot A).1.mpr h
    rw [← map_inverse_right] at hn ⊢
    exact ⟨(map_neBot_iff _).mp hn, tendsto_map'_iff⟩
  · intro h
    have hn := (tails_neBot A).2.mpr h
    rw [← map_inverse_left] at hn ⊢
    exact ⟨(map_neBot_iff _).mp hn, tendsto_map'_iff⟩

abbrev ReciprocalSubstitutions := p019_l04

lemma strict_top {F : Filter ℝ} {f : ℝ → ℝ} :
    Tendsto f F atTop ↔ ∀ M : ℝ, ∀ᶠ x in F, M < f x := by
  simp only [atTop_basis_Ioi.tendsto_right_iff, true_implies, mem_Ioi]

lemma strict_bot {F : Filter ℝ} {f : ℝ → ℝ} :
    Tendsto f F atBot ↔ ∀ m : ℝ, ∀ᶠ x in F, f x < m := by
  simp only [atBot_basis_Iio.tendsto_right_iff, true_implies, mem_Iio]

theorem definition_2_13 (_hc : c ∈ derivedSet A) (f : ℝ → ℝ) :
    (Tendsto f (approach A c) atTop ↔
      ∀ M : ℝ, ∃ δ > 0, ∀ x ∈ A, 0 < |x - c| → |x - c| < δ → M < f x) ∧
    (Tendsto f (approach A c) atBot ↔
      ∀ m : ℝ, ∃ δ > 0, ∀ x ∈ A, 0 < |x - c| → |x - c| < δ → f x < m) := by
  constructor <;> simp only [strict_top, strict_bot, eventually_approach]

abbrev DivergenceAtFinitePoint := @definition_2_13

theorem p019_l43 {F : Filter ℝ} [F.NeBot] {f : ℝ → ℝ}
    (h : Tendsto f F atTop ∨ Tendsto f F atBot) : ¬ ∃ L, Tendsto f F (𝓝 L) := by
  rintro ⟨L, hL⟩
  rcases h with h | h
  · exact not_tendsto_nhds_of_tendsto_atTop h L hL
  · exact not_tendsto_nhds_of_tendsto_atBot h L hL

abbrev InfiniteEscapePrecludesRealLimit := @p019_l43

end Hunter.AnIntroductionToRealAnalysis.Chapter02
