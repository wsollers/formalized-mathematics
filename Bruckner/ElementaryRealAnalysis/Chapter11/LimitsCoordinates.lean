import Bruckner.ElementaryRealAnalysis.Chapter11.Limits
import Bruckner.ElementaryRealAnalysis.Chapter11.Norms
import Bruckner.ElementaryRealAnalysis.Chapter11.Sequences
import Mathlib.Tactic.FinCases

/-! §11.6.2. Keep the Euclidean topology throughout. `maxNorm` is the
ordinary function-space norm of the coordinate tuple, not its L² norm. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter11

open Set Filter
open scoped Topology Real ENNReal

variable {n m : ℕ}

private theorem coord_le_max (z : Rn n) (i : Fin n) : |z i| ≤ maxNorm z := by
  rw [← Real.norm_eq_abs]
  exact norm_le_pi_norm (fun j => z j) i

theorem p693_l26 [Nonempty (Fin n)] (z : Rn n) :
    IsGreatest (range fun i => |z i|) (maxNorm z) := by
  simpa only [Real.norm_eq_abs] using IsGreatest.pi_norm (fun i => z i)

abbrev MaximumNormIsLargestAbsoluteCoordinate := @p693_l26

theorem p693_l29 (z : Rn 2) :
    ‖z‖ = √(z 0 ^ 2 + z 1 ^ 2) ∧ maxNorm z = max |z 0| |z 1| := by
  refine ⟨by rw [definition_11_3, Fin.sum_univ_two], ?_⟩
  refine le_antisymm ?_ (max_le (coord_le_max z 0) (coord_le_max z 1))
  obtain ⟨i, hi⟩ := (p693_l26 z).1
  rw [← hi]
  fin_cases i
  · exact le_max_left _ _
  · exact le_max_right _ _

abbrev PlanarEuclideanAndMaximumNormFormulas := p693_l29

theorem p694_l05 (x z : Rn 2) {r : ℝ} (hr : 0 < r) :
    (z ∈ Metric.ball x r ↔ (z 0 - x 0) ^ 2 + (z 1 - x 1) ^ 2 < r ^ 2) ∧
    (maxNorm (z - x) < r ↔
      z 0 ∈ Ioo (x 0 - r) (x 0 + r) ∧ z 1 ∈ Ioo (x 1 - r) (x 1 + r)) ∧
    (∀ i, (x i + r) - (x i - r) = 2 * r) := by
  refine ⟨?_, ?_, fun i => by ring⟩
  · rw [Metric.mem_ball, dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) hr.le,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    <;> rfl
  · have h (a b : ℝ) : |a - b| < r ↔ a ∈ Ioo (b - r) (b + r) := by
      rw [abs_lt, mem_Ioo]
      constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
    rw [(p693_l29 (z - x)).2, max_lt_iff]
    exact and_congr (h _ _) (h _ _)

abbrev PlanarBallsAreDisksAndAxisParallelSquares := @p694_l05

theorem p694_l14 (x : Rn n) (r : ℝ) :
    {z | ‖z - x‖ < r} ⊆ {z | maxNorm (z - x) < r} := by
  intro z hz
  have h : maxNorm (z - x) ≤ ‖z - x‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg (z - x))).mpr (PiLp.norm_apply_le (z - x))
  exact h.trans_lt hz

abbrev EuclideanBallLiesInMaximumBall := @p694_l14

theorem p694_l17 (x : Rn n) {r : ℝ} (hr : 0 < r) :
    ∃ s : ℝ, 0 < s ∧ s < r ∧ {z | maxNorm (z - x) < s} ⊆ {z | ‖z - x‖ < r} := by
  let e := CartesianCoordinateEquivalence n
  obtain ⟨δ, hδ, hd⟩ := Metric.tendsto_nhds_nhds.mp (e.symm.continuous.tendsto (e x)) r hr
  refine ⟨min δ (r / 2), lt_min hδ (half_pos hr), (min_le_right _ _).trans_lt
    (half_lt_self hr), ?_⟩
  intro z hz
  have hm : dist (e z) (e x) < δ := by
    rw [dist_eq_norm, ← map_sub]
    exact (show maxNorm (z - x) < min δ (r / 2) from hz).trans_le (min_le_left _ _)
  change ‖z - x‖ < r
  simpa only [e.symm_apply_apply, dist_eq_norm] using hd hm

abbrev SmallerMaximumBallLiesInEuclideanBall := @p694_l17

theorem exercise_11_6_4 (x : Rn n) {r : ℝ} (hr : 0 < r) :
    ({z | ‖z - x‖ < r} ⊆ {z | maxNorm (z - x) < r}) ∧
    ∃ s : ℝ, 0 < s ∧ {z | maxNorm (z - x) < s} ⊆ {z | ‖z - x‖ < r} := by
  obtain ⟨s, hs, _, h⟩ := p694_l17 x hr
  exact ⟨p694_l14 x r, s, hs, h⟩

abbrev VerifyBallInclusionsTenAndEleven := @exercise_11_6_4

theorem p694_l12 (x : Rn 2) {r : ℝ} (hr : 0 < r) :
    {z | oneNorm (z - x) < r} ⊆ Metric.ball x r ∧
    Metric.ball x r ⊆ {z | maxNorm (z - x) < r} ∧
    ∃ s : ℝ, 0 < s ∧ {z | maxNorm (z - x) < s} ⊆ Metric.ball x r := by
  have he : Metric.ball x r = {z | ‖z - x‖ < r} := by
    ext z
    simp only [Metric.mem_ball, dist_eq_norm, mem_setOf_eq]
  rw [he]
  refine ⟨?_, exercise_11_6_4 x hr⟩
  intro z hz
  exact (p679_l25 (z - x) 0).2.trans_lt hz

abbrev TranslatedPlanarBallComparisons := @p694_l12

theorem figure_11_4 :
    {z : Rn 2 | |z 0| + |z 1| < 1} ⊂ Metric.ball 0 1 ∧
    Metric.ball (0 : Rn 2) 1 ⊂ {z | maxNorm z < 1} := by
  obtain ⟨h₁, h₂, _⟩ := p694_l12 0 zero_lt_one
  simp only [sub_zero, oneNorm, Fin.sum_univ_two] at h₁ h₂
  constructor
  · refine (Set.ssubset_iff_of_subset h₁).mpr ⟨!₂[3/5, 3/5], ?_, ?_⟩
    · rw [Metric.mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg _) zero_le_one,
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      change (3/5 : ℝ) ^ 2 + (3/5 : ℝ) ^ 2 < 1 ^ 2
      norm_num
    · change ¬ (|(3/5 : ℝ)| + |(3/5 : ℝ)| < 1)
      norm_num
  · refine (Set.ssubset_iff_of_subset h₂).mpr ⟨!₂[4/5, 4/5], ?_, ?_⟩
    · change maxNorm (!₂[4/5, 4/5] : Rn 2) < 1
      rw [(p693_l29 _).2, max_lt_iff]
      change |(4/5 : ℝ)| < 1 ∧ |(4/5 : ℝ)| < 1
      norm_num
    · rw [Metric.mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg _) zero_le_one,
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      change ¬ ((4/5 : ℝ) ^ 2 + (4/5 : ℝ) ^ 2 < 1 ^ 2)
      norm_num

abbrev OpenUnitDiamondStrictlyInsideDiskInsideSquare := figure_11_4

theorem figure_11_4_contacts (z : Rn 2) (hu : ‖z‖ = 1) :
    (oneNorm z = 1 ↔ z 0 = 0 ∨ z 1 = 0) ∧
    (maxNorm z = 1 ↔ z 0 = 0 ∨ z 1 = 0) := by
  have h := (EuclideanSpace.real_norm_sq_eq z).symm
  rw [Fin.sum_univ_two, hu, one_pow] at h
  have ha : |z 0| ^ 2 + |z 1| ^ 2 = 1 := by rwa [sq_abs, sq_abs]
  have axis (hz : z 0 = 0 ∨ z 1 = 0) : oneNorm z = 1 ∧ maxNorm z = 1 := by
    rw [oneNorm, Fin.sum_univ_two, (p693_l29 z).2]
    rcases hz with h₀ | h₁
    · have h₁ : |z 1| = 1 := by
        apply (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp
        simpa [h₀] using ha
      simp [h₀, h₁]
    · have h₀ : |z 0| = 1 := by
        apply (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp
        simpa [h₁] using ha
      simp [h₀, h₁]
  refine ⟨⟨?_, fun hz => (axis hz).1⟩, ⟨?_, fun hz => (axis hz).2⟩⟩
  · intro he
    rw [oneNorm, Fin.sum_univ_two] at he
    have hp : |z 0| * |z 1| = 0 := by nlinarith [congrArg (fun t : ℝ => t ^ 2) he]
    simpa only [mul_eq_zero, abs_eq_zero] using hp
  · intro he
    rw [(p693_l29 z).2] at he
    rcases le_total |z 0| |z 1| with hl | hl
    · rw [max_eq_right hl] at he
      rw [he, one_pow, add_eq_right, sq_eq_zero_iff, abs_eq_zero] at ha
      exact Or.inl ha
    · rw [max_eq_left hl] at he
      rw [he, one_pow, add_eq_left, sq_eq_zero_iff, abs_eq_zero] at ha
      exact Or.inr ha

abbrev UnitDiamondDiskAndSquareMeetOnAxes := figure_11_4_contacts

theorem lemma_11_34 (u : ℕ → Rn n) (x : Rn n) :
    Tendsto u atTop (𝓝 x) ↔ ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, maxNorm (u k - x) < ε := by
  rw [definition_11_14]
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    exact ⟨N, fun k hk => p694_l14 x ε (show u k ∈ {z | ‖z - x‖ < ε} from hN k hk)⟩
  · intro h ε hε
    obtain ⟨s, hs, _, hb⟩ := p694_l17 x hε
    obtain ⟨N, hN⟩ := h s hs
    exact ⟨N, fun k hk => hb (show u k ∈ {z | maxNorm (z - x) < s} from hN k hk)⟩

abbrev EuclideanSequenceLimitByMaximumNorm := @lemma_11_34

private theorem max_pos_iff (v : Rn n) : 0 < maxNorm v ↔ 0 < ‖v‖ := by
  let e := CartesianCoordinateEquivalence n
  change 0 < ‖e v‖ ↔ 0 < ‖v‖
  simp only [norm_pos_iff, ne_eq, e.map_eq_zero_iff]

variable {E : Set (Rn n)} {x : Rn n}

/-- As suggested in Note 268, shrink the source radius in one direction
and the target radius in the other, using the same inclusions as for sequences. -/
theorem lemma_11_35 (hx : AccPt x (Filter.principal E)) (f : Rn n → Rn m) (y : Rn m) :
    Tendsto f (𝓝[E \ {x}] x) (𝓝 y) ↔
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ z ∈ E, 0 < maxNorm (z - x) → maxNorm (z - x) < δ → maxNorm (f z - y) < ε := by
  rw [definition_11_29 hx]
  constructor
  · intro h ε hε
    obtain ⟨r, hr, hfr⟩ := h ε hε
    obtain ⟨δ, hδ, _, hb⟩ := p694_l17 x hr
    refine ⟨δ, hδ, fun z hz hp hd => ?_⟩
    have hu : ‖z - x‖ < r := hb (show z ∈ {w | maxNorm (w - x) < δ} from hd)
    exact p694_l14 y ε (show f z ∈ {w | ‖w - y‖ < ε} from hfr z hz ((max_pos_iff _).mp hp) hu)
  · intro h ε hε
    obtain ⟨s, hs, _, hb⟩ := p694_l17 y hε
    obtain ⟨δ, hδ, hfs⟩ := h s hs
    refine ⟨δ, hδ, fun z hz hp hd => ?_⟩
    have hu : maxNorm (z - x) < δ := p694_l14 x δ (show z ∈ {w | ‖w - x‖ < δ} from hd)
    exact hb (show f z ∈ {w | maxNorm (w - y) < s} from hfs z hz ((max_pos_iff _).mpr hp) hu)

abbrev EuclideanFunctionLimitByMaximumNorm := @lemma_11_35

abbrev exercise_11_6_5 := @lemma_11_35

abbrev ProveTheMaximumNormFunctionLimitCriterion := @exercise_11_6_5

abbrev note_268 := @exercise_11_6_5

abbrev TransferSequenceBallComparisonsToFunctionLimits := @note_268

theorem theorem_11_36 (_hx : AccPt x (Filter.principal E)) (f : Rn n → Rn m) (y : Rn m) :
    Tendsto f (𝓝[E \ {x}] x) (𝓝 y) ↔
      ∀ i, Tendsto (fun z => f z i) (𝓝[E \ {x}] x) (𝓝 (y i)) := by
  rw [(PiLp.homeomorph 2 (fun _ : Fin m => ℝ)).isInducing.tendsto_nhds_iff]
  exact tendsto_pi_nhds

abbrev EuclideanMapLimitsByCoordinates := @theorem_11_36

theorem p696_l05 (z : Rn m) (i : Fin m) : |z i| ≤ ‖z‖ := (p679_l25 z i).1

abbrev EachAbsoluteCoordinateIsAtMostEuclideanLength := @p696_l05

theorem p696_l06 {α : Type*} (l : Filter α) (v : α → Rn m) :
    Tendsto (fun t => maxNorm (v t)) l (𝓝 0) ↔
      ∀ i, Tendsto (fun t => v t i) l (𝓝 0) := by
  change Tendsto (fun t => ‖(fun i => v t i)‖) l (𝓝 0) ↔ _
  rw [← tendsto_zero_iff_norm_tendsto_zero]
  exact tendsto_pi_nhds

abbrev MaximumNormVanishesIffEveryCoordinateDoes := @p696_l06

theorem p696_l09 (f : Rn n → Rn m) (y : Rn m) (E : Set (Rn n)) (x : Rn n) :
    Tendsto (fun z => maxNorm (f z - y)) (𝓝[E \ {x}] x) (𝓝 0) ↔
      ∀ i, Tendsto (fun z => |f z i - y i|) (𝓝[E \ {x}] x) (𝓝 0) := by
  rw [p696_l06 _ (fun z => f z - y)]
  apply forall_congr'
  intro i
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [Real.norm_eq_abs, PiLp.sub_apply]

abbrev VanishingMaxErrorIffAllCoordinateErrorsVanish := @p696_l09

/-- For `p = 1, 2, ∞` the same tuple is viewed with its sum, Euclidean
or maximum norm. This transports both open sets and arbitrary limits. -/
theorem p696_l16 {α : Type*} (p : ℝ≥0∞) [Fact (1 ≤ p)] (S : Set (Rn n))
    (l : Filter α) (v : α → Rn n) (a : Rn n) :
    let e := (PiLp.homeomorph 2 (fun _ : Fin n => ℝ)).trans (PiLp.homeomorph p _).symm
    (IsOpen S ↔ IsOpen (e '' S)) ∧ (Tendsto v l (𝓝 a) ↔ Tendsto (e ∘ v) l (𝓝 (e a))) := by
  intro e
  exact ⟨e.isOpen_image.symm, e.isInducing.tendsto_nhds_iff⟩

abbrev FiniteLpNormsPreserveOpenSetsAndLimits := @p696_l16

end Bruckner.ElementaryRealAnalysis.Chapter11
