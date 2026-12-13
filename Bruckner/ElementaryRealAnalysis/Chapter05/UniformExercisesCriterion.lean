import Bruckner.ElementaryRealAnalysis.Chapter05.UniformCore
import Mathlib.Topology.Sequences
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Tactic.Choose

/-! §5.6, Exercises 3–5 and Note 120. A pair of sequences need not approach
any particular endpoint. The obstruction is that their distance vanishes
while the distinct pairs escape every cluster point in the domain. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter05

open Set Filter
open scoped Topology

private theorem eventuallyAvoidsPoint {x : ℕ → ℝ} {a : ℝ}
    (h : ¬ MapClusterPt a atTop x) : ∀ᶠ n in atTop, x n ≠ a := by
  by_contra hn
  apply h
  apply mapClusterPt_iff_frequently.mpr
  intro U hU
  exact (not_eventually.mp hn).mono fun n he => (not_not.mp he).symm ▸ mem_of_mem_nhds hU

-- Thin both sequences at once: after selecting an index, jump beyond the last
-- occurrence of each of its two values in the opposite sequence.
private theorem thinDistinctPairs {x y : ℕ → ℝ} (hne : ∀ n, x n ≠ y n)
    (hx : ∀ i, ¬ MapClusterPt (y i) atTop x) (hy : ∀ i, ¬ MapClusterPt (x i) atTop y) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i j, x (φ i) ≠ y (φ j) := by
  choose N hN using fun i => eventually_atTop.mp
    ((eventuallyAvoidsPoint (hx i)).and (eventuallyAvoidsPoint (hy i)))
  let φ : ℕ → ℕ := fun n => Nat.recOn n 0 (fun _ k => max (k + 1) (N k))
  have hφ : StrictMono φ := strictMono_nat_of_lt_succ fun i =>
    lt_of_lt_of_le (Nat.lt_succ_self (φ i)) (le_max_left _ (N (φ i)))
  have hstep {i j : ℕ} (hij : i < j) : N (φ i) ≤ φ j :=
    (le_max_right (φ i + 1) (N (φ i))).trans (hφ.monotone (show i + 1 ≤ j from hij))
  refine ⟨φ, hφ, fun i j => ?_⟩
  rcases lt_trichotomy i j with h | rfl | h
  · exact (hN (φ i) (φ j) (hstep h)).2.symm
  · exact hne _
  · exact (hN (φ j) (φ i) (hstep h)).1

private theorem closedSelectedRange {X : Set ℝ} {x : ℕ → ℝ} (hx : ∀ n, x n ∈ X)
    (hno : ∀ a ∈ X, ¬ MapClusterPt a atTop x) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    IsClosed (range (fun n => (⟨x (φ n), hx (φ n)⟩ : X))) := by
  apply isClosed_range_of_not_tendsto
  intro a ψ hψ hlim
  have ht : Tendsto (x ∘ (φ ∘ ψ)) atTop (𝓝 (a : ℝ)) :=
    (continuous_subtype_val.tendsto a).comp hlim
  exact hno a a.property (MapClusterPt.of_comp (hφ.comp hψ).tendsto_atTop ht.mapClusterPt)

private theorem separateEscapingPairs {X : Set ℝ} {x y : ℕ → ℝ}
    (hx : ∀ n, x n ∈ X) (hy : ∀ n, y n ∈ X) (hne : ∀ n, x n ≠ y n)
    (hd : Tendsto (fun n => x n - y n) atTop (𝓝 0))
    (hno : ∀ a ∈ X, ¬ MapClusterPt a atTop x) :
    ∃ f : ℝ → ℝ, ContinuousOn f X ∧ Chapter04.GloballyBoundedOn f X ∧
      ¬ UniformContinuousOn f X := by
  classical
  have hno' : ∀ a ∈ X, ¬ MapClusterPt a atTop y := by
    intro a ha h
    obtain ⟨ψ, hψ, ht⟩ := h.tendsto_subseq
    have ht' : Tendsto (x ∘ ψ) atTop (𝓝 a) := by
      simpa only [Function.comp_def, sub_add_cancel, zero_add] using
        (hd.comp hψ.tendsto_atTop).add ht
    exact hno a ha (MapClusterPt.of_comp hψ.tendsto_atTop ht'.mapClusterPt)
  obtain ⟨φ, hφ, hsep⟩ := thinDistinctPairs hne (fun i => hno _ (hy i))
    (fun i => hno' _ (hx i))
  let u : ℕ → X := fun n => ⟨x (φ n), hx (φ n)⟩
  let v : ℕ → X := fun n => ⟨y (φ n), hy (φ n)⟩
  have huv : Disjoint (range u) (range v) := by
    apply disjoint_left.mpr
    rintro _ ⟨i, rfl⟩ ⟨j, hji⟩
    exact hsep i j (congrArg Subtype.val hji.symm)
  obtain ⟨g, hzero, hone, hg⟩ := exists_continuous_zero_one_of_isClosed
    (closedSelectedRange hx hno hφ) (closedSelectedRange hy hno' hφ) huv
  let f : ℝ → ℝ := fun t => if ht : t ∈ X then g ⟨t, ht⟩ else 0
  have hf (t : ℝ) (ht : t ∈ X) : f t = g ⟨t, ht⟩ := dif_pos ht
  refine ⟨f, continuousOn_iff_continuous_restrict.mpr ?_, ⟨1, ?_⟩, ?_⟩
  · have he : X.restrict f = ⇑g := funext fun t => hf t t.property
    rw [he]
    exact g.continuous
  · intro t ht
    rw [hf t ht, abs_of_nonneg (hg ⟨t, ht⟩).1]
    exact (hg _).2
  · intro hu
    obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.mp hu 1 zero_lt_one
    obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp (hd.comp hφ.tendsto_atTop) δ hδ).exists
    have hdist : dist (x (φ n)) (y (φ n)) < δ := by
      simpa only [Function.comp_apply, Real.dist_eq, sub_zero] using hn
    have hbad := h _ (hx (φ n)) _ (hy (φ n)) hdist
    have hu₀ : g (u n) = 0 := hzero (mem_range_self n)
    have hv₁ : g (v n) = 1 := hone (mem_range_self n)
    rw [hf _ (hx (φ n)), hf _ (hy (φ n))] at hbad
    change dist (g (u n)) (g (v n)) < 1 at hbad
    norm_num [hu₀, hv₁, Real.dist_eq] at hbad

theorem note_5_6_5_missing {X : Set ℝ} {a : ℝ} (ha : a ∈ closure X) (ha' : a ∉ X) :
    ∃ f : ℝ → ℝ, ContinuousOn f X ∧ Chapter04.GloballyBoundedOn f X ∧
      ¬ UniformContinuousOn f X := by
  obtain ⟨x, hx, ht⟩ := mem_closure_iff_seq_limit.mp ha
  have havoid (i : ℕ) : ∀ᶠ n in atTop, x n ≠ x i :=
    ht.eventually_ne (fun h => ha' (h.symm ▸ hx i))
  obtain ⟨φ, hφ, hne⟩ := extraction_forall_of_eventually havoid
  refine separateEscapingPairs (y := x ∘ φ) hx (fun n => hx (φ n)) (fun n => (hne n).symm)
    (by simpa only [sub_self] using ht.sub (ht.comp hφ.tendsto_atTop)) ?_
  intro b hb h
  obtain ⟨ψ, hψ, hb'⟩ := h.tendsto_subseq
  exact ha' (tendsto_nhds_unique hb' (ht.comp hψ.tendsto_atTop) ▸ hb)

abbrev MissingLimitAllowsBoundedNonuniformMap := @note_5_6_5_missing

theorem p346_l21 {f : ℝ → ℝ} (hu : ¬ Chapter04.GloballyBoundedOn f (Ioo 0 1)) :
    ¬ UniformContinuousOn f (Ioo 0 1) :=
  fun hf => hu (theorem_5_47 (Metric.isBounded_Ioo _ _) hf)

abbrev UnboundedMapOnOpenUnitIntervalNotUniform := @p346_l21

theorem exercise_5_6_3 :
    ∃ f : ℝ → ℝ, ContinuousOn f (Ioo 0 1) ∧ Chapter04.GloballyBoundedOn f (Ioo 0 1) ∧
      ¬ UniformContinuousOn f (Ioo 0 1) :=
  note_5_6_5_missing (a := 0) (by rw [closure_Ioo zero_ne_one]; simp) (by simp)

abbrev BoundedContinuousButNotUniformOnOpenUnitInterval := exercise_5_6_3

theorem exercise_5_6_4 {X : Set ℝ} (hX : X.Finite) (f : ℝ → ℝ) :
    UniformContinuousOn f X :=
  exercise_5_6_1 hX.isCompact (hX.continuousOn f)

abbrev EveryMapUniformOnFiniteSet := @exercise_5_6_4

-- The countable case of the exercise needs no enumeration hypothesis.
theorem exercise_5_6_5 (X : Set ℝ) :
    (∀ f : ℝ → ℝ, ContinuousOn f X → UniformContinuousOn f X) ↔
    ∀ x y : ℕ → ℝ, (∀ n, x n ∈ X) → (∀ n, y n ∈ X) → (∀ n, x n ≠ y n) →
      Tendsto (fun n => x n - y n) atTop (𝓝 0) → ∃ a ∈ X, MapClusterPt a atTop x := by
  constructor
  · intro h x y hx hy hne hd
    by_contra hn
    obtain ⟨f, hf, _, hnu⟩ := separateEscapingPairs hx hy hne hd
      (fun a ha hc => hn ⟨a, ha, hc⟩)
    exact hnu (h f hf)
  · intro h f hf
    by_contra hnu
    obtain ⟨x, y, c, hc, hx, hy, hd, hgap⟩ := p345_l22 hnu
    have hne (n : ℕ) : x n ≠ y n := by
      intro he
      have hg := hgap n
      rw [he, sub_self, abs_zero] at hg
      exact (hc.trans hg).false
    obtain ⟨a, ha, hcl⟩ := h x y hx hy hne hd
    obtain ⟨φ, hφ, hu⟩ := hcl.tendsto_subseq
    have hv : Tendsto (y ∘ φ) atTop (𝓝 a) := by
      simpa only [Function.comp_def, sub_sub_cancel, sub_zero] using
        hu.sub (hd.comp hφ.tendsto_atTop)
    have hfu : Tendsto (fun n => f (x (φ n))) atTop (𝓝 (f a)) :=
      (hf a ha).tendsto.comp (tendsto_nhdsWithin_iff.mpr
        ⟨hu, Eventually.of_forall (fun n => hx (φ n))⟩)
    have hfv : Tendsto (fun n => f (y (φ n))) atTop (𝓝 (f a)) :=
      (hf a ha).tendsto.comp (tendsto_nhdsWithin_iff.mpr
        ⟨hv, Eventually.of_forall (fun n => hy (φ n))⟩)
    have hle : c ≤ |f a - f a| :=
      ge_of_tendsto' (hfu.sub hfv).abs (fun n => (hgap (φ n)).le)
    rw [sub_self, abs_zero] at hle
    exact hc.not_ge hle

abbrev AllContinuousMapsUniformIffClosePairsCluster := exercise_5_6_5

theorem note_5_6_5_compact {X : Set ℝ} (hX : IsCompact X) :
    ∀ f : ℝ → ℝ, ContinuousOn f X → UniformContinuousOn f X :=
  fun _ hf => exercise_5_6_1 hX hf

abbrev CompactSetsHaveUniversalUniformContinuity := @note_5_6_5_compact

end Bruckner.ElementaryRealAnalysis.Chapter05
