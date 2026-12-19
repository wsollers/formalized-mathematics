import Hunter.AnIntroductionToRealAnalysis.Chapter06.Ordered
import Mathlib.Topology.Order.LiminfLimsup

noncomputable section
namespace Hunter.AnIntroductionToRealAnalysis.Chapter06

open Filter Topology Set
open scoped NNReal ENNReal

def tailSup (u : ℕ → ℝ) (n : ℕ) : EReal := ⨆ i ≥ n, (u i : EReal)
abbrev upper (u : ℕ → ℝ) := limsup (fun i => (u i : EReal)) atTop

theorem definition_6_33 (u : ℕ → ℝ) :
    Antitone (tailSup u) ∧ Tendsto (tailSup u) atTop (𝓝 (upper u)) := by
  have h : Antitone (tailSup u) := by
    intro m n hmn
    exact iSup_le fun i => iSup_le fun hi =>
      le_iSup_of_le i (le_iSup_of_le (hmn.trans hi) le_rfl)
  refine ⟨h, ?_⟩
  rw [upper, limsup_eq_iInf_iSup_of_nat]
  exact tendsto_atTop_iInf h

abbrev UpperLimitByTails := definition_6_33

theorem p095_l28 {u : ℕ → ℝ} (ha : BddAbove (range u)) (hb : BddBelow (range u)) :
    ∃ L : ℝ, upper u = L := by
  obtain ⟨a, ha⟩ := ha
  obtain ⟨b, hb⟩ := hb
  have h : upper u ≤ a := by
    rw [upper, limsup_eq_iInf_iSup_of_nat]
    exact iInf_le_of_le 0 (iSup_le fun i => iSup_le fun _ =>
      EReal.coe_le_coe_iff.mpr (ha (mem_range_self i)))
  have g : (b : EReal) ≤ upper u := by
    rw [upper, limsup_eq_iInf_iSup_of_nat]
    exact le_iInf fun i => le_iSup_of_le i (le_iSup_of_le le_rfl
      (EReal.coe_le_coe_iff.mpr (hb (mem_range_self i))))
  exact ⟨_, (EReal.coe_toReal (h.trans_lt (EReal.coe_lt_top _)).ne
    ((EReal.bot_lt_coe _).trans_le g).ne').symm⟩

abbrev BoundedUpperLimitFinite := @p095_l28

theorem p095_l30 {u : ℕ → ℝ} (h : ¬ BddAbove (range u)) :
    (∀ n, tailSup u n = ⊤) ∧ upper u = ⊤ := by
  have ht (n : ℕ) : tailSup u n = ⊤ := by
    apply (EReal.eq_top_iff_forall_lt _).mpr
    intro b
    by_contra! hb
    apply h
    apply IsBoundedUnder.bddAbove_range
    refine ⟨b, eventually_atTop.mpr ⟨n, fun i hi => ?_⟩⟩
    exact EReal.coe_le_coe_iff.mp ((le_iSup_of_le i (le_iSup_of_le hi le_rfl) :
      (u i : EReal) ≤ tailSup u n).trans hb)
  exact ⟨ht, tendsto_nhds_unique (definition_6_33 u).2 (by simp [funext ht])⟩

abbrev UnboundedUpperTails := @p095_l30

theorem proposition_6_34 (u : ℕ → ℝ) (L : EReal) :
    upper u = L ↔
      (∀ b : ℝ, L < b → ∀ᶠ i in atTop, u i < b) ∧
      (∀ b : ℝ, (b : EReal) < L → ∃ᶠ i in atTop, b < u i) := by
  constructor
  · rintro rfl
    exact ⟨fun b h => (eventually_lt_of_limsup_lt h).mono fun _ hi =>
      EReal.coe_lt_coe_iff.mp hi, fun b h =>
      (frequently_lt_of_lt_limsup (h := h)).mono fun _ hi => EReal.coe_lt_coe_iff.mp hi⟩
  · rintro ⟨ha, hb⟩
    apply le_antisymm
    · by_contra! h
      obtain ⟨b, hl, hu⟩ := EReal.exists_between_coe_real h
      obtain ⟨i, hi, hi'⟩ := ((frequently_lt_of_lt_limsup (h := hu)).and_eventually
        (ha b hl)).exists
      exact hi.not_ge (EReal.coe_le_coe_iff.mpr hi'.le)
    · by_contra! h
      obtain ⟨b, hl, hu⟩ := EReal.exists_between_coe_real h
      obtain ⟨i, hi, hi'⟩ := ((hb b hu).and_eventually (eventually_lt_of_limsup_lt hl)).exists
      exact hi.not_ge (EReal.coe_lt_coe_iff.mp hi').le

abbrev UpperLimitCuts := proposition_6_34

theorem proposition_6_34_1 (u : ℕ → ℝ) (L : ℝ) :
    upper u = L ↔ (∀ b > L, ∀ᶠ i in atTop, u i < b) ∧
      (∀ b < L, ∃ᶠ i in atTop, b < u i) := by
  simp only [proposition_6_34, EReal.coe_lt_coe_iff]

abbrev FiniteUpperLimitCuts := proposition_6_34_1

theorem proposition_6_34_2 (u : ℕ → ℝ) : upper u = ⊥ ↔ Tendsto u atTop atBot := by
  rw [proposition_6_34]
  constructor
  · exact fun h => tendsto_atBot.mpr fun b =>
      (h.1 b (EReal.bot_lt_coe b)).mono fun _ hi => hi.le
  · exact fun h => ⟨fun b _ => h.eventually (eventually_lt_atBot b),
      fun _ h => (not_lt_of_ge bot_le h).elim⟩

abbrev NegativeInfiniteUpperLimit := proposition_6_34_2

theorem proposition_6_34_3 (u : ℕ → ℝ) :
    upper u = ⊤ ↔ ∀ b : ℝ, ∃ᶠ i in atTop, b < u i := by
  rw [proposition_6_34]
  exact ⟨fun h b => h.2 b (EReal.coe_lt_top b),
    fun h => ⟨fun _ h' => (not_lt_of_ge le_top h').elim, fun b _ => h b⟩⟩

abbrev PositiveInfiniteUpperLimit := proposition_6_34_3

def rootSize (u : ℕ → ℝ) (k : ℕ) : ℝ≥0 :=
  ‖u k‖₊ ^ (1 / (k : ℝ))

def rootRate (u : ℕ → ℝ) : ℝ≥0∞ :=
  limsup (fun k => (rootSize u k : ℝ≥0∞)) atTop

lemma rootSize_pow (u : ℕ → ℝ) {k : ℕ} (hk : k ≠ 0) :
    (rootSize u k : ℝ) ^ k = |u k| := by
  rw [rootSize, one_div, ← NNReal.coe_pow, NNReal.rpow_inv_natCast_pow _ hk]
  exact Real.norm_eq_abs _

theorem p096_l03 {u : ℕ → ℝ} {q : ℝ≥0} (h : rootRate u < q) :
    ∀ᶠ k in atTop, |u k| < (q : ℝ) ^ k := by
  unfold rootRate at h
  filter_upwards [eventually_lt_of_limsup_lt h, eventually_gt_atTop 0] with k hk hpos
  rw [← rootSize_pow u hpos.ne']
  exact pow_lt_pow_left₀ (by exact_mod_cast hk) (by positivity) hpos.ne'

abbrev RootGeometricUpperBound := @p096_l03

theorem p096_l13 {u : ℕ → ℝ} {q : ℝ≥0} (h : (q : ℝ≥0∞) < rootRate u) :
    ∃ᶠ k in atTop, (q : ℝ) ^ k < |u k| := by
  unfold rootRate at h
  apply ((frequently_lt_of_lt_limsup (h := h)).and_eventually (eventually_gt_atTop 0)).mono
  rintro k ⟨hk, hpos⟩
  rw [← rootSize_pow u hpos.ne']
  exact pow_lt_pow_left₀ (by exact_mod_cast hk) (by positivity) hpos.ne'

abbrev RootGeometricLowerBound := @p096_l13

theorem p095_l60 {r s : ℝ} (hr : 0 < r) (hs : r < s) (h : s < 1) :
    r < r / s ∧ r / s < 1 := by
  have hp := hr.trans hs
  exact ⟨(lt_div_iff₀ hp).mpr (mul_lt_of_lt_one_right hr h), (div_lt_one hp).mpr hs⟩

abbrev RootTestInternalCut := @p095_l60

theorem p096_l09 {r s : ℝ} (hs : 1 < s) (h : s < r) :
    1 < r / s ∧ r / s < r := by
  have hp := zero_lt_one.trans hs
  exact ⟨(one_lt_div hp).mpr h, (div_lt_iff₀ hp).mpr (lt_mul_of_one_lt_right (hp.trans h) hs)⟩

abbrev RootTestExternalCut := @p096_l09

theorem theorem_6_35 (a : ℕ → ℝ) :
    (rootRate a < 1 → Absolute (fun i => a (i + 1))) ∧
    (1 < rootRate a → ¬ Converges (fun i => a (i + 1))) := by
  constructor
  · intro h
    obtain ⟨q, hl, hu⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h
    have hs : Summable a := Summable.of_norm_bounded_eventually_nat
      (summable_geometric_of_lt_one q.coe_nonneg (by exact_mod_cast hu))
      ((p096_l03 hl).mono fun k h => by simpa only [Real.norm_eq_abs] using h.le)
    exact absolute_iff.mpr (hs.comp_injective (fun _ _ h => Nat.add_right_cancel h))
  · intro h hc
    have ht := (theorem_6_30 hc).abs
    rw [abs_zero] at ht
    have ha : Tendsto (fun k => |a k|) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat 1).mp ht
    obtain ⟨k, h₁, h₂⟩ := ((p096_l13 (u := a) (q := 1) (by simpa using h)).and_eventually
      (ha.eventually (gt_mem_nhds zero_lt_one))).exists
    exact h₂.not_ge (by simpa using h₁.le)

abbrev ExtendedRootTest := theorem_6_35

end Hunter.AnIntroductionToRealAnalysis.Chapter06
