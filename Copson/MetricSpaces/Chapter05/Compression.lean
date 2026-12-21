import Copson.MetricSpaces.Chapter05.OpenComponents
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

noncomputable section
open Set Real
namespace Copson.MetricSpaces.Chapter05

def p075_l33 (x : ℝ) := tanh x / 2 + 1 / 2
abbrev CompressLine := p075_l33

theorem p075_l34 : Continuous CompressLine := by
  have continuous : Continuous Real.tanh := by
    simp_rw [show Real.tanh = fun x => sinh x / cosh x from funext tanh_eq_sinh_div_cosh]
    exact continuous_sinh.div continuous_cosh fun x => (cosh_pos x).ne'
  exact (continuous.div_const 2).add continuous_const
abbrev CompressionContinuous := p075_l34

theorem p075_l34_b : StrictMono CompressLine := by
  intro a b ordered
  have increase : tanh a < tanh b :=
    (artanh_lt_artanh_iff ⟨neg_one_lt_tanh a, tanh_lt_one a⟩
      ⟨neg_one_lt_tanh b, tanh_lt_one b⟩).mp (by rwa [artanh_tanh, artanh_tanh])
  unfold CompressLine p075_l33
  linarith
abbrev CompressionStrictlyIncreasing := p075_l34_b

theorem p075_l35 : BijOn CompressLine univ (Ioo 0 1) := by
  refine ⟨?_, p075_l34_b.injective.injOn, ?_⟩
  · intro x _
    simp only [CompressLine, p075_l33, mem_Ioo]
    constructor <;> linarith [neg_one_lt_tanh x, tanh_lt_one x]
  · rintro y ⟨positive, bounded⟩
    refine ⟨artanh (2 * y - 1), trivial, ?_⟩
    rw [CompressLine, p075_l33, tanh_artanh (show 2 * y - 1 ∈ Ioo (-1 : ℝ) 1 from
      ⟨by linarith, by linarith⟩)]
    ring
abbrev CompressionBijectionOntoUnitInterval := p075_l35

lemma compressionRange : range CompressLine = Ioo 0 1 := by
  rw [← image_univ]
  exact p075_l35.image_eq

theorem p075_l36 (U : Set ℝ) :
    IsOpen U ∧ U.OrdConnected ↔
      IsOpen (CompressLine '' U) ∧ (CompressLine '' U).OrdConnected ∧
        CompressLine '' U ⊆ Ioo 0 1 := by
  constructor
  · rintro ⟨opened, interval⟩
    refine ⟨?_, (interval.isPreconnected.image _ p075_l34.continuousOn).ordConnected,
      by rw [← compressionRange]; exact image_subset_range _ _⟩
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x, member, rfl⟩
    obtain ⟨a, b, ⟨left, right⟩, within⟩ :=
      mem_nhds_iff_exists_Ioo_subset.mp (opened.mem_nhds member)
    have inclusion := image_mono (f := CompressLine) within
    rw [p075_l34.image_Ioo_of_strictMono p075_l34_b] at inclusion
    exact Filter.mem_of_superset (Ioo_mem_nhds (p075_l34_b left) (p075_l34_b right)) inclusion
  · rintro ⟨opened, interval, _⟩
    have inverse := preimage_image_eq U p075_l34_b.injective
    exact ⟨inverse ▸ opened.preimage p075_l34, inverse ▸ interval.preimage_mono p075_l34_b.monotone⟩
abbrev CompressionPreservesOpenIntervals := p075_l36

theorem p075_l37 {V : Set ℝ} (within : V ⊆ Ioo (0 : ℝ) 1) (opened : IsOpen V)
    (interval : V.OrdConnected) : ∃! U, IsOpen U ∧ U.OrdConnected ∧ CompressLine '' U = V := by
  refine ⟨CompressLine ⁻¹' V, ⟨opened.preimage p075_l34, interval.preimage_mono p075_l34_b.monotone,
    image_preimage_eq_of_subset (by rwa [compressionRange])⟩, ?_⟩
  rintro U ⟨_, _, equality⟩
  rw [← equality, preimage_image_eq U p075_l34_b.injective]
abbrev UnitIntervalSubintervalHasUniquePreimage := @p075_l37

theorem p075_l32 (U : Set ℝ) (x : ℝ) :
    CompressLine '' connectedComponentIn U x = connectedComponentIn (CompressLine '' U) (CompressLine x) := by
  by_cases member : x ∈ U
  · have back : CompressLine ⁻¹' connectedComponentIn (CompressLine '' U) (CompressLine x) ⊆ U := by
      have inclusion := preimage_mono (f := CompressLine)
        (connectedComponentIn_subset (CompressLine '' U) (CompressLine x))
      rwa [preimage_image_eq U p075_l34_b.injective] at inclusion
    have inverseConnected : IsPreconnected
        (CompressLine ⁻¹' connectedComponentIn (CompressLine '' U) (CompressLine x)) :=
      (isPreconnected_connectedComponentIn.ordConnected.preimage_mono p075_l34_b.monotone).isPreconnected
    refine Subset.antisymm (p075_l34.image_connectedComponentIn_subset member) ?_
    intro y inside
    obtain ⟨z, _, rfl⟩ := connectedComponentIn_subset _ _ inside
    exact ⟨z, inverseConnected.subset_connectedComponentIn
      (mem_connectedComponentIn (mem_image_of_mem _ member) : CompressLine x ∈
        connectedComponentIn (CompressLine '' U) (CompressLine x)) back inside, rfl⟩
  · have outside : CompressLine x ∉ CompressLine '' U := by
      rintro ⟨y, inside, equal⟩
      exact member (p075_l34_b.injective equal ▸ inside)
    rw [connectedComponentIn_eq_empty member, connectedComponentIn_eq_empty outside, image_empty]
abbrev CompressionTransportsComponents := p075_l32

end Copson.MetricSpaces.Chapter05
