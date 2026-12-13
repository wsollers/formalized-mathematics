import Bruckner.ElementaryRealAnalysis.Chapter11.Sequences
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Choose
import Mathlib.Topology.MetricSpace.Sequences

/-! §11.4, PDF 680–682. Accumulation is ambient: the limit need not be in `E`.
Strictly increasing maps select positions `φ k + 1` at book index `k + 1`. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter11

open Filter Set Topology

variable {n : ℕ} {E : Set (Rn n)} {x : Rn n} {u : ℕ → Rn n}

theorem p680_l29 (hx : AccPt x (Filter.principal E)) :
    ∃ u : ℕ → Rn n, (∀ k, u k ∈ E ∧ u k ≠ x) ∧ dist (u 0) x < 1 ∧
      (∀ k, 0 < dist (u (k + 1)) x ∧ dist (u (k + 1)) x < 1 / 2 * dist (u k) x) ∧
      Function.Injective u ∧ Tendsto u atTop (𝓝 x) := by
  let P (z : Rn n) := z ∈ E ∧ z ≠ x
  have near (r : ℝ) (hr : 0 < r) : ∃ z : Subtype P, dist z.val x < r := by
    obtain ⟨z, ⟨hz, hE⟩, hne⟩ := accPt_iff_nhds.mp hx _ (Metric.ball_mem_nhds x hr)
    exact ⟨⟨z, hE, hne⟩, Metric.mem_ball.mp hz⟩
  obtain ⟨z₀, hz₀⟩ := near 1 zero_lt_one
  have half (z : Subtype P) : ∃ w : Subtype P, dist w.val x < 1 / 2 * dist z.val x :=
    near (1 / 2 * dist z.val x) (mul_pos (by norm_num) (dist_pos.mpr z.property.2))
  choose nextPoint hnext using half
  let z (k : ℕ) := nextPoint^[k] z₀
  let u (k : ℕ) := (z k).val
  have hpos (k : ℕ) : 0 < dist (u k) x := dist_pos.mpr (z k).property.2
  have hstep (k : ℕ) : dist (u (k + 1)) x < 1 / 2 * dist (u k) x := by
    have he : z (k + 1) = nextPoint (z k) := Function.iterate_succ_apply' _ _ _
    unfold u
    rw [he]
    exact hnext _
  have hanti : StrictAnti (fun k => dist (u k) x) :=
    strictAnti_nat_of_succ_lt fun k =>
      (hstep k).trans (mul_lt_of_lt_one_left (hpos k) (by norm_num))
  have hbound (k : ℕ) : dist (u k) x ≤ (1 / 2 : ℝ) ^ k := by
    induction k with
    | zero =>
      rw [pow_zero]
      exact hz₀.le
    | succ k ih =>
      rw [pow_succ']
      exact (hstep k).le.trans (mul_le_mul_of_nonneg_left ih (by norm_num))
  refine ⟨u, fun k => (z k).property, hz₀, fun k => ⟨hpos _, hstep k⟩, ?_, ?_⟩
  · exact fun _ _ h => hanti.injective (congrArg (fun t => dist t x) h)
  · exact (p679_l07 u x).mpr (squeeze_zero (fun _ => dist_nonneg) hbound
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)))

abbrev HalvingDistancesGiveDistinctApproximants := @p680_l29

theorem theorem_11_17 (E : Set (Rn n)) (x : Rn n) :
    AccPt x (Filter.principal E) ↔
      ∃ u : ℕ → Rn n, (∀ k, u k ∈ E) ∧ Function.Injective u ∧ Tendsto u atTop (𝓝 x) := by
  constructor
  · intro hx
    obtain ⟨u, hu, _, _, hi, ht⟩ := p680_l29 hx
    exact ⟨u, fun k => (hu k).1, hi, ht⟩
  · rintro ⟨u, hu, hi, ht⟩
    apply accPt_iff_nhds.mpr
    intro U hU
    have hev : ∀ᶠ k in atTop, u k ∈ U := ht.eventually_mem hU
    obtain ⟨k, hk⟩ := eventually_atTop.mp hev
    by_cases he : u k = x
    · refine ⟨u (k + 1), ⟨hk _ (Nat.le_succ k), hu _⟩, ?_⟩
      intro h
      exact Nat.succ_ne_self k (hi (h.trans he.symm))
    · exact ⟨u k, ⟨hk k le_rfl, hu k⟩, he⟩

abbrev AccumulationIffDistinctSequenceConverges := @theorem_11_17

theorem theorem_11_18 (E : Set (Rn n)) :
    IsClosed E ↔ ∀ x, AccPt x (Filter.principal E) → x ∈ E :=
  isClosed_iff_accPt

abbrev ClosedIffContainsAllAmbientLimitPoints := @theorem_11_18

theorem p681_l12 (s : ℕ → ℝ) (hs : Bornology.IsBounded (range s)) :
    ∃ a : ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (s ∘ φ) atTop (𝓝 a) := by
  obtain ⟨a, _, h⟩ := tendsto_subseq_of_bounded hs (x := s) (fun k => mem_range_self k)
  exact ⟨a, h⟩

abbrev OneDimensionalBolzanoWeierstrass := p681_l12

theorem p681_l23 {M : ℝ} (hb : ∀ k, ‖u k‖ ≤ M) (k : ℕ) (j : Fin n) :
    |u k j| ≤ M :=
  (p679_l25 (u k) j).1.trans (hb k)

abbrev CommonBoundForEveryCoordinate := @p681_l23

theorem p681_l27 (hb : Bornology.IsBounded (range u)) (j : Fin n) (φ : ℕ → ℕ) :
    ∃ a : ℝ, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Tendsto (fun k => u (φ (ψ k)) j) atTop (𝓝 a) := by
  obtain ⟨M, hM⟩ := hb.exists_norm_le
  apply p681_l12 (fun k => u (φ k) j)
  refine isBounded_iff_forall_norm_le.mpr ⟨M, ?_⟩
  rintro _ ⟨k, rfl⟩
  rw [Real.norm_eq_abs]
  exact p681_l23 (u := u) (fun l => hM _ (mem_range_self l)) (φ k) j

abbrev ExtractConvergenceOfAnotherCoordinate := @p681_l27

theorem p682_l08 {s : ℕ → ℝ} {a : ℝ} {ψ : ℕ → ℕ} (hs : Tendsto s atTop (𝓝 a))
    (hψ : StrictMono ψ) : Tendsto (s ∘ ψ) atTop (𝓝 a) :=
  hs.comp hψ.tendsto_atTop

abbrev CoordinateLimitSurvivesFurtherSelection := @p682_l08

theorem p682_l10 (hb : Bornology.IsBounded (range u)) (S : Finset (Fin n)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ j ∈ S, ∃ a : ℝ, Tendsto (fun k => u (φ k) j) atTop (𝓝 a) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨id, strictMono_id, by simp⟩
  | @insert j S _ ih =>
    obtain ⟨φ, hφ, ht⟩ := ih
    obtain ⟨a, ψ, hψ, ha⟩ := p681_l27 hb j φ
    refine ⟨φ ∘ ψ, hφ.comp hψ, ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact ⟨a, ha⟩
    · obtain ⟨b, hb'⟩ := ht i hi
      exact ⟨b, p682_l08 hb' hψ⟩

abbrev SuccessiveExtractionOverFiniteCoordinateFamilies := @p682_l10

theorem theorem_11_19 (hb : Bornology.IsBounded (range u)) :
    ∃ x : Rn n, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 x) := by
  obtain ⟨φ, hφ, ht⟩ := p682_l10 hb Finset.univ
  choose a ha using fun j => ht j (Finset.mem_univ j)
  exact ⟨WithLp.toLp 2 a, φ, hφ, theorem_11_15.mpr ha⟩

abbrev EuclideanBolzanoWeierstrass := @theorem_11_19

end Bruckner.ElementaryRealAnalysis.Chapter11
