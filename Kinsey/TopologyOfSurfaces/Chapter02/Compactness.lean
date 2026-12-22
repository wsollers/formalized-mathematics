import Kinsey.TopologyOfSurfaces.Chapter02.Sequences
import Kinsey.TopologyOfSurfaces.Chapter02.Radial
import Mathlib.Topology.Sequences
import Mathlib.Topology.Order.MonotoneConvergence

namespace Kinsey.TopologyOfSurfaces.Chapter02
open Set Metric Filter Bornology
open scoped Topology
noncomputable section

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

theorem definition_2_23 (A : Set X) :
    IsCompact A ↔ ∀ u : ℕ → X, (∀ n, u n ∈ A) → ∃ x ∈ A, MapClusterPt x atTop u := by
  constructor
  · intro h u hu
    exact h.exists_mapClusterPt (tendsto_principal.mpr (Eventually.of_forall hu))
  · intro h
    apply isCompact_iff_isSeqCompact.mpr
    intro u hu
    obtain ⟨x,hx,hc⟩ := h u hu
    exact ⟨x,hx,hc.tendsto_subseq⟩
abbrev InternalSequenceCluster := @definition_2_23

def counting (n : ℕ) : ℝ := (n : ℝ) + 1

theorem p033_l02 : (∀ x, ¬ MapClusterPt x atTop counting) ∧ ¬ IsCompact (univ : Set ℝ) := by
  have h : ∀ x, ¬ MapClusterPt x atTop counting := by
    intro x hx
    obtain ⟨n,hn⟩ := exists_nat_gt x
    obtain ⟨m,hm,hb⟩ := frequently_atTop.mp
      (mapClusterPt_iff_frequently.mp hx _ (Iio_mem_nhds (lt_add_one x))) n
    change (m : ℝ) + 1 < x + 1 at hb
    linarith [Nat.cast_le (α := ℝ) |>.mpr hm]
  refine ⟨h, fun k => ?_⟩
  obtain ⟨x,_,hx⟩ := (definition_2_23 _).mp k counting (fun _ => trivial)
  exact h x hx
abbrev CountingEscapes := p033_l02

theorem p033_l04 :
    (∀ n : ℕ, reciprocal (n+1) ∈ Ioo (0:ℝ) 1) ∧
    MapClusterPt 0 atTop (fun n => reciprocal (n+1)) ∧ ¬ IsCompact (Ioo (0:ℝ) 1) := by
  have h (n : ℕ) : reciprocal (n+1) ∈ Ioo (0:ℝ) 1 := by
    unfold reciprocal
    constructor
    · positivity
    · rw [div_lt_iff₀ (by positivity), one_mul]
      exact lt_add_of_pos_left _ (by positivity)
  have ht : Tendsto (fun n => reciprocal (n+1)) atTop (𝓝 0) :=
    reciprocalLimit.comp (tendsto_add_atTop_nat 1)
  exact ⟨h,ht.mapClusterPt,fun k =>
    lt_irrefl (0:ℝ) (k.isClosed.mem_of_tendsto ht (Eventually.of_forall h)).1⟩
abbrev EscapingToAnEndpoint := p033_l04

theorem p033_l20 {n : ℕ} {A : Set (Point n)} (h : ¬ IsBounded A) :
    ∃ u : ℕ → Point n, (∀ i, u i ∈ A ∧ counting i < ‖u i‖) ∧
      ∀ x, ¬ MapClusterPt x atTop u := by
  have ex (i : ℕ) : ∃ x ∈ A, counting i < ‖x‖ := by
    by_contra! he
    apply h
    exact (Metric.isBounded_iff_subset_closedBall 0).mpr
      ⟨counting i, fun x hx => by simpa [mem_closedBall] using he x hx⟩
  choose u hu hk using ex
  refine ⟨u,fun i => ⟨hu i,hk i⟩,fun x hx => ?_⟩
  obtain ⟨i,hi⟩ := exists_nat_gt ‖x‖
  obtain ⟨j,hj,hb⟩ := frequently_atTop.mp
    (mapClusterPt_iff_frequently.mp hx _ (ball_mem_nhds x zero_lt_one)) i
  have ha := hk j
  unfold counting at ha
  have he := dist_triangle (u j) x 0
  rw [dist_zero_right,dist_zero_right] at he
  linarith [mem_ball.mp hb,show (i:ℝ) ≤ j by exact_mod_cast hj]
abbrev UnboundedEscapeSequence := @p033_l20

def cube (n : ℕ) : Set (Point n) := {x | ∀ i, x i ∈ Icc (-1 : ℝ) 1}

theorem lemma_2_25 (n : ℕ) : IsCompact (cube n) := by
  let e := PiLp.homeomorph 2 (fun _ : Fin n => ℝ)
  have h := isCompact_univ_pi (s := fun _ : Fin n => Icc (-1 : ℝ) 1) (fun _ => isCompact_Icc)
  have eq : cube n = e ⁻¹' univ.pi (fun _ => Icc (-1 : ℝ) 1) := by
    ext x
    rw [mem_preimage, mem_univ_pi] <;> rfl
  rw [eq]
  exact e.isCompact_preimage.mpr h
abbrev EuclideanCubeCompact := lemma_2_25

def halfCube {n : ℕ} (σ : Fin n → Bool) : Set (Point n) :=
  {x | ∀ i, x i ∈ if σ i then Icc 0 1 else Icc (-1) 0}

theorem figure_2_17 {n : ℕ} (u : ℕ → Point n) (h : ∀ j, u j ∈ cube n) :
    Fintype.card (Fin n → Bool) = 2^n ∧ cube n = ⋃ σ : Fin n → Bool, halfCube σ ∧
    ∃ σ, {j | u j ∈ halfCube σ}.Infinite := by
  have he : cube n = ⋃ σ : Fin n → Bool, halfCube σ := by
    ext x
    rw [mem_iUnion]
    constructor
    · intro hx
      refine ⟨fun i => decide (0 ≤ x i), fun i => ?_⟩
      by_cases hi : 0 ≤ x i
      · simpa [hi] using (show x i ∈ Icc 0 1 from ⟨hi,(hx i).2⟩)
      · simpa [hi] using (show x i ∈ Icc (-1) 0 from ⟨(hx i).1,le_of_not_ge hi⟩)
    · rintro ⟨σ,hσ⟩ i
      have k := hσ i
      split at k <;> constructor <;> linarith [k.1,k.2]
  refine ⟨by simp, he, ?_⟩
  simp_rw [← Nat.frequently_atTop_iff_infinite,← frequently_exists]
  exact (Eventually.of_forall fun j => mem_iUnion.mp (he ▸ h j)).frequently
abbrev CubeBisection := @figure_2_17

theorem p033_l41 (a b : ℕ → ℝ) (ha : Monotone a) (hb : Antitone b)
    (hw : ∀ n, b n - a n = 2 * (1/2:ℝ)^n) :
    ∃ x, Tendsto a atTop (𝓝 x) ∧ Tendsto b atTop (𝓝 x) ∧ (⋂ n, Icc (a n) (b n)) = {x} := by
  have hab (i : ℕ) : a i ≤ b i := sub_nonneg.mp ((hw i).symm ▸ (by positivity : 0 ≤ 2 * (1/2:ℝ)^i))
  have ht := tendsto_atTop_ciSup ha (show BddAbove (range a) from
    ⟨b 0,by rintro _ ⟨i,rfl⟩; exact (hab i).trans (hb (Nat.zero_le i))⟩)
  have hs : Tendsto (fun n : ℕ => 2 * (1/2:ℝ)^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1/2:ℝ) < 1)).const_mul 2
  have hu : Tendsto b atTop (𝓝 (⨆ i, a i)) := by
    have e : b = fun n => a n + 2 * (1/2:ℝ)^n := funext fun n => by linarith [hw n]
    rw [e]
    simpa using ht.add hs
  refine ⟨_,ht,hu,?_⟩
  ext y
  rw [mem_iInter, mem_singleton_iff]
  constructor
  · intro hy
    exact le_antisymm (ge_of_tendsto hu (Eventually.of_forall fun n => (hy n).2))
      (le_of_tendsto ht (Eventually.of_forall fun n => (hy n).1))
  · rintro rfl n
    exact ⟨ge_of_tendsto ht ((eventually_ge_atTop n).mono fun _ h => ha h),
      le_of_tendsto hu ((eventually_ge_atTop n).mono fun _ h => hb h)⟩
abbrev NestedDyadicLimit := p033_l41

theorem lemma_2_26 {A B : Set X} (hb : IsCompact B) (h : A ⊆ B) (hc : relClosed B A) :
    IsCompact A := by
  obtain ⟨C,hC,e⟩ := (theorem_2_14_2 h).mp hc
  rw [e]
  exact hb.inter_right hC
abbrev CompactClosedSubspace := @lemma_2_26

theorem exercise_2_27 {A B : Set X} (hb : IsCompact B) (h : A ⊆ B) (hc : relClosed B A) :
    IsCompact A := by
  apply (definition_2_23 _).mpr
  intro u hu
  obtain ⟨x,hx,hk⟩ := (definition_2_23 _).mp hb u (fun n => h (hu n))
  obtain ⟨C,hC,e⟩ := (theorem_2_14_2 h).mp hc
  rw [e] at hu ⊢
  exact ⟨x,⟨hx,hC.mem_of_mapClusterPt hk (Eventually.of_forall fun n => (hu n).2)⟩,hk⟩
abbrev ClusterProofWithoutHeineBorel := @exercise_2_27

theorem theorem_2_24 {n : ℕ} (A : Set (Point n)) :
    IsCompact A ↔ IsClosed A ∧ IsBounded A := Metric.isCompact_iff_isClosed_bounded
abbrev HeineBorel := @theorem_2_24

theorem exercise_2_28_compact {A : Set X} {B : Set Y} (e : A ≃ₜ B) :
    IsCompact A ↔ IsCompact B := by
  rw [isCompact_iff_compactSpace,isCompact_iff_compactSpace]
  exact ⟨fun h => by letI := h; exact e.compactSpace,
    fun h => by letI := h; exact e.symm.compactSpace⟩
abbrev CompactnessInvariant := @exercise_2_28_compact

theorem exercise_2_28_closed : Nonempty (Ioo (-1 : ℝ) 1 ≃ₜ (univ : Set ℝ)) ∧
    ¬ IsClosed (Ioo (-1 : ℝ) 1) ∧ IsClosed (univ : Set ℝ) := by
  refine ⟨⟨p030_l11.trans (Homeomorph.Set.univ _).symm⟩, fun h => ?_, isClosed_univ⟩
  have hm : (1:ℝ) ∈ closure (Ioo (-1) 1) := by rw [closure_Ioo (by norm_num)]; norm_num
  rw [h.closure_eq] at hm
  exact lt_irrefl _ hm.2
abbrev ClosednessNotInvariant := exercise_2_28_closed

theorem exercise_2_28_bounded : Nonempty (Ioo (-1 : ℝ) 1 ≃ₜ (univ : Set ℝ)) ∧
    IsBounded (Ioo (-1 : ℝ) 1) ∧ ¬ IsBounded (univ : Set ℝ) :=
  ⟨exercise_2_28_closed.1, Metric.isBounded_Ioo _ _,fun h =>
    p033_l02.2 (Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_univ,h⟩)⟩
abbrev BoundednessNotInvariant := exercise_2_28_bounded

theorem p035_l12 : IsCompact (Icc (-1 : ℝ) 1) := isCompact_Icc
abbrev CompactEndedInterval := p035_l12

end
end Kinsey.TopologyOfSurfaces.Chapter02
