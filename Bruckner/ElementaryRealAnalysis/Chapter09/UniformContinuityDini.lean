import Bruckner.ElementaryRealAnalysis.Chapter05.UniformCore
import Bruckner.ElementaryRealAnalysis.Chapter09.UniformCauchy
import Bruckner.ElementaryRealAnalysis.Chapter09.UniformContinuity
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.MetricSpace.Lipschitz

/-! §9.4.1. Monotonicity in the space variable, a directed-cover proof
of Dini, divergence to infinity, and the Lipschitz application of Note 246. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter09

open Set Filter
open scoped Topology NNReal

variable {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {a b : ℝ}

theorem exercise_9_4_6 (_hc : ∀ n, ContinuousOn (F n) (Icc a b))
    (hm : ∀ n, MonotoneOn (F n) (Icc a b)) (hp : PointwiseLimitOn F f (Icc a b))
    (hf : ContinuousOn f (Icc a b)) : UniformLimitOn F f (Icc a b) := by
  by_cases hab : a < b
  · apply (definition_9_9_iff _ _ _).mpr
    intro ε hε
    have he := half_pos hε
    obtain ⟨δ, hδ, hsmall⟩ :=
      (Chapter05.definition_5_46 _ _).mp (Chapter05.theorem_5_48 hf) _ he
    obtain ⟨m, x, hx, hmesh⟩ := Chapter05.p344_l24 hab hδ
    have hmono : StrictMonoOn x (Iic m) := strictMonoOn_Iic_of_lt_succ hx.2.2.2
    have hin (i : ℕ) (hi : i ≤ m) : x i ∈ Icc a b := by
      rw [← hx.2.1, ← hx.2.2.1]
      exact ⟨hmono.monotoneOn (Nat.zero_le m) hi (Nat.zero_le i),
        hmono.monotoneOn hi (mem_Iic.mpr le_rfl) hi⟩
    let D := x '' Iic m
    have hD : D.Finite := (Set.finite_Iic m).image x
    have hsub : D ⊆ Icc a b := by
      rintro _ ⟨i, hi, rfl⟩
      exact hin i hi
    have hgrid := exercise_9_3_3 (F := F) (f := f) hD (fun t ht => hp t (hsub ht))
    obtain ⟨N, hN⟩ := (definition_9_9_iff _ _ _).mp hgrid _ he
    refine ⟨N, fun n hn t ht => ?_⟩
    obtain ⟨i, hi, hit⟩ := mem_iUnion₂.mp ((Chapter04.p268_l06 hx).1.subset ht)
    have hl := hin i hi.le
    have hr := hin (i + 1) hi
    have hu := abs_lt.mp (hN n hn (x i) ⟨i, hi.le, rfl⟩)
    have hv := abs_lt.mp (hN n hn (x (i + 1)) ⟨i + 1, hi, rfl⟩)
    have hlt : |t - x i| < δ := by
      rw [abs_of_nonneg (sub_nonneg.mpr hit.1)]
      exact (sub_le_sub hit.2 le_rfl).trans_lt (hmesh i hi)
    have hrt : |x (i + 1) - t| < δ := by
      rw [abs_of_nonneg (sub_nonneg.mpr hit.2)]
      exact (sub_le_sub le_rfl hit.1).trans_lt (hmesh i hi)
    have hleft := abs_lt.mp (hsmall t ht (x i) hl hlt)
    have hright := abs_lt.mp (hsmall (x (i + 1)) hr t ht hrt)
    apply abs_lt.mpr
    constructor
    · linarith only [hu.1, hleft.2, hm n hl ht hit.1]
    · linarith only [hv.2, hright.2, hm n ht hr hit.2]
  · refine exercise_9_3_3 ?_ hp
    exact (Set.finite_singleton a).subset fun t ht =>
      mem_singleton_iff.mpr (le_antisymm (ht.2.trans (le_of_not_gt hab)) ht.1)

abbrev NondecreasingFunctionsConvergeUniformlyToContinuousLimit := @exercise_9_4_6

/- The open sets where the threshold has already been passed form an
increasing cover in the relative topology of the closed interval. -/
private theorem uniformThreshold {G : ℕ → ℝ → ℝ} {c : ℝ}
    (hc : ∀ n, ContinuousOn (G n) (Icc a b))
    (hm : ∀ x ∈ Icc a b, Monotone (fun n => G n x))
    (hp : ∀ x ∈ Icc a b, ∃ n, c < G n x) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ Icc a b, c < G n x := by
  let S := Icc a b
  letI : CompactSpace S := isCompact_iff_compactSpace.mp isCompact_Icc
  let U (n : ℕ) : Set S := {x | c < G n x.val}
  have ho (n : ℕ) : IsOpen (U n) := isOpen_lt continuous_const (hc n).restrict
  have hcover : (Set.univ : Set S) ⊆ ⋃ n, U n := by
    intro x _
    exact mem_iUnion.mpr (hp x.val x.property)
  have hu : Monotone U := by
    intro i j hij x hx
    exact lt_of_lt_of_le hx (hm x.val x.property hij)
  obtain ⟨N, hN⟩ := isCompact_univ.elim_directed_cover U ho hcover
    (fun i j => ⟨max i j, hu (le_max_left i j), hu (le_max_right i j)⟩)
  exact ⟨N, fun n hn x hx => hu hn (hN (mem_univ (⟨x, hx⟩ : S)))⟩

theorem exercise_9_4_7 (hc : ∀ n, ContinuousOn (F n) (Icc a b))
    (hdec : ∀ x ∈ Icc a b, ∀ n, F (n + 1) x ≤ F n x)
    (hp : PointwiseLimitOn F f (Icc a b)) (hf : ContinuousOn f (Icc a b)) :
    UniformLimitOn F f (Icc a b) := by
  have hm (x : ℝ) (hx : x ∈ Icc a b) : Antitone (fun n => F n x) :=
    antitone_nat_of_succ_le (hdec x hx)
  apply (definition_9_9_iff _ _ _).mpr
  intro ε hε
  let G (n : ℕ) (x : ℝ) := f x - F n x
  have hrise (x : ℝ) (hx : x ∈ Icc a b) : Monotone (fun n => G n x) :=
    fun _ _ hij => sub_le_sub le_rfl (hm x hx hij)
  have hpass (x : ℝ) (hx : x ∈ Icc a b) : ∃ n, -ε < G n x := by
    obtain ⟨n, hn⟩ := ((hp x hx).eventually (gt_mem_nhds
      (show f x < f x + ε from lt_add_of_pos_right _ hε))).exists
    change F n x < f x + ε at hn
    dsimp [G]
    exact ⟨n, by linarith⟩
  obtain ⟨N, hN⟩ := uniformThreshold (G := G) (fun n => hf.sub (hc n)) hrise hpass
  refine ⟨N, fun n hn x hx => ?_⟩
  have hle : f x ≤ F n x :=
    le_of_tendsto (hp x hx) ((eventually_ge_atTop n).mono fun _ h => hm x hx h)
  have h : -ε < f x - F n x := hN n hn x hx
  rw [abs_of_nonneg (sub_nonneg.mpr hle)]
  linarith

abbrev DiniByHeineBorelDirectedCover := @exercise_9_4_7

theorem exercise_9_4_8 (hc : ∀ n, ContinuousOn (F n) (Icc a b))
    (hinc : ∀ x ∈ Icc a b, ∀ n, F n x ≤ F (n + 1) x)
    (hp : ∀ x ∈ Icc a b, Tendsto (fun n => F n x) atTop atTop) :
    ∀ M : ℝ, 0 < M → ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ Icc a b, M < F n x :=
  fun M _ => uniformThreshold hc (fun x hx => monotone_nat_of_le_succ (hinc x hx))
    (fun x hx => ((hp x hx).eventually_gt_atTop M).exists)

abbrev IncreasingDivergenceOnClosedIntervalIsUniform := @exercise_9_4_8

variable {M : ℝ≥0}

theorem p590_l12 (M : ℝ≥0) (F : ℕ → ℝ → ℝ) (a b : ℝ) :
    (∀ n, LipschitzOnWith M (F n) (Icc a b)) ↔
      ∀ n, ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |F n x - F n y| ≤ (M : ℝ) * |x - y| := by
  simp only [lipschitzOnWith_iff_dist_le_mul, Real.dist_eq]

abbrev CommonLipschitzConstantByAbsoluteDifferences := p590_l12

theorem exercise_9_4_10_a (hM : ∀ n, LipschitzOnWith M (F n) (Icc a b))
    (hp : PointwiseLimitOn F f (Icc a b)) :
    ContinuousOn f (Icc a b) ∧ LipschitzOnWith M f (Icc a b) := by
  have h : LipschitzOnWith M f (Icc a b) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    exact le_of_tendsto ((hp x hx).dist (hp y hy))
      (Eventually.of_forall fun n => (hM n).dist_le_mul x hx y hy)
  exact ⟨h.continuousOn, h⟩

abbrev PointwiseLimitInheritsCommonLipschitzBound := @exercise_9_4_10_a

theorem note_246 (hM : ∀ n, LipschitzOnWith M (F n) (Icc a b)) :
    ∀ n, MonotoneOn (fun x => F n x + (M : ℝ) * x) (Icc a b) := by
  intro n x hx y hy hxy
  have h := (p590_l12 M F a b).mp hM n x hx y hy
  rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy), mul_sub] at h
  linarith only [(le_abs_self _).trans h]

abbrev AddingCommonLipschitzSlopeMakesFunctionsNondecreasing := @note_246

theorem exercise_9_4_10_b (hM : ∀ n, LipschitzOnWith M (F n) (Icc a b))
    (hp : PointwiseLimitOn F f (Icc a b)) : UniformLimitOn F f (Icc a b) := by
  let G (n : ℕ) (x : ℝ) := F n x + (M : ℝ) * x
  let g (x : ℝ) := f x + (M : ℝ) * x
  have hlin : ContinuousOn (fun x => (M : ℝ) * x) (Icc a b) :=
    continuousOn_const.mul continuousOn_id
  have hu : UniformLimitOn G g (Icc a b) :=
    exercise_9_4_6 (fun n => (hM n).continuousOn.add hlin) (note_246 hM)
      (fun x hx => (hp x hx).add tendsto_const_nhds) ((exercise_9_4_10_a hM hp).1.add hlin)
  apply (definition_9_9_iff _ _ _).mpr
  simpa only [G, g, add_sub_add_right_eq_sub] using (definition_9_9_iff _ _ _).mp hu

abbrev CommonLipschitzBoundUpgradesPointwiseToUniform := @exercise_9_4_10_b

theorem exercise_9_4_10_c :
    ∃ (G : ℕ → ℝ → ℝ) (g : ℝ → ℝ), (∀ n, ∃ K : ℝ≥0, LipschitzOnWith K (G n) (Icc 0 1)) ∧
      PointwiseLimitOn G g (Icc 0 1) ∧ ¬ ContinuousOn g (Icc 0 1) ∧
      (¬ ∃ K : ℝ≥0, LipschitzOnWith K g (Icc 0 1)) ∧ ¬ UniformLimitOn G g (Icc 0 1) := by
  let G (n : ℕ) (x : ℝ) := x ^ (n + 1)
  obtain ⟨_, _, hp, hd, hnu, _⟩ := example_9_25
  have hdisc : ¬ ContinuousOn PowerEndpointLimit (Icc 0 1) :=
    fun h => hd (h 1 (right_mem_Icc.mpr zero_le_one))
  refine ⟨G, PowerEndpointLimit, ?_, hp, hdisc, ?_, hnu⟩
  · intro n
    have hs : ContDiff ℝ 1 (G n) := contDiff_id.pow (n + 1)
    exact hs.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  · rintro ⟨K, hK⟩
    exact hdisc hK.continuousOn

abbrev VaryingLipschitzBoundsLoseBothConclusions := exercise_9_4_10_c

end Bruckner.ElementaryRealAnalysis.Chapter09
