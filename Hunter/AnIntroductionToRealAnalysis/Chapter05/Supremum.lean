import Hunter.AnIntroductionToRealAnalysis.Chapter05.Uniform
import Mathlib.Topology.Instances.ENNReal.Lemmas

noncomputable section
namespace Hunter.AnIntroductionToRealAnalysis.Chapter05

open Filter Topology Set Chapter02
open scoped ENNReal

def definition_5_26 (f : ℝ → ℝ) (A : Set ℝ) : ℝ≥0∞ :=
  ⨆ x : A, ENNReal.ofReal |f x|

abbrev SupMagnitude := definition_5_26

variable {A : Set ℝ} {f : ℝ → ℝ} {F : ℕ → ℝ → ℝ}

lemma value_le_sup (f : ℝ → ℝ) {x : ℝ} (hx : x ∈ A) :
    ENNReal.ofReal |f x| ≤ SupMagnitude f A :=
  le_iSup (fun y : A => ENNReal.ofReal |f y|) ⟨x, hx⟩

lemma sup_le_bound {M : ℝ} (h : ∀ x ∈ A, |f x| ≤ M) :
    SupMagnitude f A ≤ ENNReal.ofReal M :=
  iSup_le fun x => ENNReal.ofReal_le_ofReal (h _ x.property)

theorem p074_l08 (f : ℝ → ℝ) (A : Set ℝ) :
    BoundedOnDomain f A ↔ SupMagnitude f A < ∞ := by
  constructor
  · rintro ⟨M, _, hM⟩
    exact (sup_le_bound hM).trans_lt ENNReal.ofReal_lt_top
  · intro h
    exact ⟨_, ENNReal.toReal_nonneg (a := SupMagnitude f A),
      fun x hx => (ENNReal.ofReal_le_iff_le_toReal h.ne).mp (value_le_sup f hx)⟩

abbrev BoundedIffFiniteSup := p074_l08

theorem example_5_27 :
    SupMagnitude (fun x => x ^ 2) (Ioo 0 1) = 1 ∧
    SupMagnitude (fun x => x ^ 2 - x) (Ioo 0 1) = 1 / 4 ∧
    SupMagnitude (fun x => 1 / x) (Ioo 0 1) = ∞ := by
  have quarter : ENNReal.ofReal (1 / 4) = 1 / 4 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    simp
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_, ?_⟩
  · rw [← ENNReal.ofReal_one]
    apply sup_le_bound
    intro x hx
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ hx.1.le hx.2.le
  · by_contra! h
    set M := SupMagnitude (fun x => x ^ 2) (Ioo 0 1)
    have hm := ENNReal.toReal_lt_of_lt_ofReal
      (show M < ENNReal.ofReal 1 by simpa using h)
    have hs : Real.sqrt M.toReal < 1 :=
      (Real.sqrt_lt ENNReal.toReal_nonneg zero_le_one).mpr (by simpa using hm)
    obtain ⟨x, h₁, h₂⟩ := exists_between hs
    have hx : x ∈ Ioo (0 : ℝ) 1 := ⟨(Real.sqrt_nonneg _).trans_lt h₁, h₂⟩
    have hb : ENNReal.ofReal |x ^ 2| ≤ M := value_le_sup (fun y => y ^ 2) hx
    have ht := (ENNReal.ofReal_le_iff_le_toReal h.ne_top).mp hb
    exact (Real.lt_sq_of_sqrt_lt h₁).not_ge ((le_abs_self _).trans ht)
  · rw [← quarter]
    apply sup_le_bound
    intro x hx
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (x - 1 / 2)], by nlinarith [hx.1, hx.2]⟩
  · have h := value_le_sup (fun x => x ^ 2 - x) (show (1 / 2 : ℝ) ∈ Ioo 0 1 by
      constructor <;> norm_num)
    rw [← quarter, ← show |(1 / 2 : ℝ) ^ 2 - 1 / 2| = 1 / 4 by norm_num]
    exact h
  · exact top_unique (not_lt.mp (mt (p074_l08 _ _).mpr example_5_2.2.2))

abbrev OpenIntervalSuprema := example_5_27

lemma sup_lt_of_half {ε : ℝ} (he : 0 < ε) (h : ∀ x ∈ A, |f x| < ε / 2) :
    SupMagnitude f A < ENNReal.ofReal ε :=
  (sup_le_bound (fun x hx => (h x hx).le)).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff he).mpr (half_lt_self he))

lemma lt_of_sup_lt {ε : ℝ} (he : 0 < ε) (h : SupMagnitude f A < ENNReal.ofReal ε)
    {x : ℝ} (hx : x ∈ A) : |f x| < ε :=
  (ENNReal.ofReal_lt_ofReal_iff he).mp ((value_le_sup f hx).trans_lt h)

theorem definition_5_28 (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (A : Set ℝ) :
    TendstoUniformlyOn F f atTop A ↔
      Tendsto (fun i => SupMagnitude (F i - f) A) atTop (𝓝 0) := by
  rw [uniform_errors]
  constructor
  · intro h
    apply ENNReal.tendsto_nhds_zero.mpr
    intro ε he
    by_cases hinf : ε = ∞
    · subst ε
      exact Eventually.of_forall fun _ => le_top
    have ht := ENNReal.toReal_pos he.ne' hinf
    filter_upwards [h ε.toReal ht] with n hn
    exact (sup_le_bound (f := F n - f) fun x hx => (hn x hx).le).trans
      ENNReal.ofReal_toReal_le
  · intro h ε he
    filter_upwards [h.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr he))] with n hn x hx
    exact lt_of_sup_lt he hn hx

abbrev UniformIffSupErrorVanishes := definition_5_28

theorem definition_5_29 (F : ℕ → ℝ → ℝ) (A : Set ℝ) :
    UniformCauchySeqOn F atTop A ↔ ∀ ε > (0 : ℝ), ∃ N : ℕ, 0 < N ∧
      ∀ m n, N < m + 1 → N < n + 1 → SupMagnitude (F m - F n) A < ENNReal.ofReal ε := by
  rw [definition_5_12]
  constructor
  · intro h ε he
    obtain ⟨N, hn, hN⟩ := h (ε / 2) (half_pos he)
    exact ⟨N, hn, fun m n hm hn' => sup_lt_of_half he (hN m n hm hn')⟩
  · intro h ε he
    obtain ⟨N, hn, hN⟩ := h ε he
    exact ⟨N, hn, fun m n hm hn' _ hx => lt_of_sup_lt he (hN m n hm hn') hx⟩

abbrev UniformCauchyIffSmallSupBlocks := definition_5_29

end Hunter.AnIntroductionToRealAnalysis.Chapter05
