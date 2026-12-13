import Bruckner.ElementaryRealAnalysis.Chapter05.Limits
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Order.LiminfLimsup

/-! §5.3. Take the extrema in `EReal` but leave the function real-valued.
The puncture applies only to the domain, not to the range. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter05

open Filter Set
open scoped Topology

variable {E : Set ℝ} {x : ℝ}

/-- This applies to sequences at `atTop` and to functions at any accumulation point. -/
theorem p324_l26 {ι : Type*} (f : ι → ℝ) (l : Filter ι) [l.NeBot] :
    IsLeast {a | MapClusterPt a l (fun i => (f i : EReal))}
      (liminf (fun i => (f i : EReal)) l) ∧
    IsGreatest {a | MapClusterPt a l (fun i => (f i : EReal))}
      (limsup (fun i => (f i : EReal)) l) := by
  exact ⟨isLeast_mapClusterPt_liminf, isGreatest_mapClusterPt_limsup⟩

abbrev ExtendedExtremeLimitsAlwaysExist := @p324_l26

private theorem interval_basis (E : Set ℝ) (x : ℝ) :
    (𝓝[E] x).HasBasis (fun δ : ℝ => 0 < δ) (fun δ => Ioo (x - δ) (x + δ) ∩ E) := by
  simpa only [Real.ball_eq_Ioo] using (Metric.nhdsWithin_basis_ball (x := x) (s := E))

theorem definition_5_26 (hx : x ∈ derivedSet E) (f : ℝ → ℝ) :
    limsup (fun y => (f y : EReal)) (𝓝[E \ {x}] x) =
      (⨅ δ > (0 : ℝ), ⨆ y ∈ Ioo (x - δ) (x + δ) ∩ (E \ {x}), (f y : EReal)) ∧
    liminf (fun y => (f y : EReal)) (𝓝[E \ {x}] x) =
      (⨆ δ > (0 : ℝ), ⨅ y ∈ Ioo (x - δ) (x + δ) ∩ (E \ {x}), (f y : EReal)) := by
  have h := interval_basis (E \ {x}) x
  exact ⟨h.limsup_eq_iInf_iSup, h.liminf_eq_iSup_iInf⟩

abbrev UpperAndLowerLimitsByPuncturedIntervals := @definition_5_26

/-- Any two intervals in the definition share a point of the punctured domain. -/
theorem exercise_5_3_1 (hx : x ∈ derivedSet E) (f : ℝ → ℝ) :
    limsup (fun y => (f y : EReal)) (𝓝[E \ {x}] x) ≥
      liminf (fun y => (f y : EReal)) (𝓝[E \ {x}] x) := by
  haveI : (𝓝[E \ {x}] x).NeBot := (p285_l11 E x).mp hx
  have h := interval_basis (E \ {x}) x
  rw [(definition_5_26 hx f).1, (definition_5_26 hx f).2]
  refine iSup₂_le fun δ hδ => le_iInf₂ fun ε hε => ?_
  obtain ⟨y, hy, hy'⟩ := Filter.nonempty_of_mem
    (inter_mem (h.mem_of_mem hδ) (h.mem_of_mem hε))
  exact (iInf₂_le (f := fun z (_ : z ∈ Ioo (x - δ) (x + δ) ∩ (E \ {x})) =>
    (f z : EReal)) y hy).trans
      (le_iSup₂ (f := fun z (_ : z ∈ Ioo (x - ε) (x + ε) ∩ (E \ {x})) =>
        (f z : EReal)) y hy')

abbrev FunctionLowerLimitLeUpperLimit := @exercise_5_3_1

/-- The greatest sequential value is attained, even when it is infinite. -/
theorem exercise_5_3_3 (hx : x ∈ derivedSet E) (f : ℝ → ℝ) :
    IsGreatest {a : EReal | ∃ u : ℕ → ℝ, (∀ n, u n ∈ E \ {x}) ∧
      Tendsto u atTop (𝓝 x) ∧ Tendsto (fun n => (f (u n) : EReal)) atTop (𝓝 a)}
      (limsup (fun y => (f y : EReal)) (𝓝[E \ {x}] x)) := by
  haveI : (𝓝[E \ {x}] x).NeBot := (p285_l11 E x).mp hx
  constructor
  · obtain ⟨u, hu, ht⟩ := exists_seq_tendsto_limsup
      (f := 𝓝[E \ {x}] x) (u := fun y => (f y : EReal))
    obtain ⟨htx, hm⟩ := tendsto_nhdsWithin_iff.mp ht
    obtain ⟨N, hN⟩ := eventually_atTop.mp hm
    exact ⟨fun n => u (n + N), fun n => hN _ (Nat.le_add_left N n),
      htx.comp (tendsto_add_atTop_nat N), hu.comp (tendsto_add_atTop_nat N)⟩
  · rintro a ⟨u, hm, ht, ha⟩
    have hu : Tendsto u atTop (𝓝[E \ {x}] x) :=
      tendsto_nhdsWithin_iff.mpr ⟨ht, Eventually.of_forall hm⟩
    have hc : MapClusterPt a (𝓝[E \ {x}] x) (fun y => (f y : EReal)) :=
      MapClusterPt.of_comp (u := fun y => (f y : EReal)) hu ha.mapClusterPt
    exact hc.le_limsup

abbrev UpperLimitIsGreatestSequentialLimit := @exercise_5_3_3

theorem exercise_5_3_5 (hx : x ∈ derivedSet E) (f : ℝ → ℝ) :
    (x ∈ E →
      (⨅ δ > (0 : ℝ), ⨆ y ∈ Ioo (x - δ) (x + δ) ∩ E, (f y : EReal)) =
        max (f x : EReal) (limsup (fun y => (f y : EReal)) (𝓝[E \ {x}] x))) ∧
    (x ∉ E →
      (⨅ δ > (0 : ℝ), ⨆ y ∈ Ioo (x - δ) (x + δ) ∩ E, (f y : EReal)) =
        limsup (fun y => (f y : EReal)) (𝓝[E \ {x}] x)) := by
  rw [← (interval_basis E x).limsup_eq_iInf_iSup (u := fun y => (f y : EReal))]
  constructor
  · intro h
    have hE : insert x (E \ {x}) = E := by
      ext y
      by_cases hy : y = x
      · subst y; simp [h]
      · simp [hy]
    have hf : 𝓝[E] x = pure x ⊔ 𝓝[E \ {x}] x := by
      rw [← nhdsWithin_insert, hE]
    rw [hf, limsup_sup_filter, (tendsto_pure_nhds (fun y => (f y : EReal)) x).limsup_eq,
      sup_eq_max]
  · intro h
    have hE : E \ {x} = E :=
      Subset.antisymm sdiff_subset (fun y hy => ⟨hy, fun e => h ((mem_singleton_iff.mp e) ▸ hy)⟩)
    rw [hE]

abbrev UpperLimitIncludingTheCenter := @exercise_5_3_5

/-- In the second case of the note the revised value can never be larger. -/
theorem note_113 (hx : x ∈ derivedSet E) (f : ℝ → ℝ) :
    limsup (fun y => (f y : EReal)) (𝓝[E \ {x}] x) <
      (⨅ δ > (0 : ℝ), ⨆ y ∈ Ioo (x - δ) (x + δ) ∩ E, (f y : EReal)) ↔
    x ∈ E ∧ limsup (fun y => (f y : EReal)) (𝓝[E \ {x}] x) < (f x : EReal) := by
  by_cases h : x ∈ E
  · rw [(exercise_5_3_5 hx f).1 h]
    simp [h, lt_max_iff]
  · rw [(exercise_5_3_5 hx f).2 h]
    simp [h]

abbrev WhenIncludingTheCenterIncreasesTheUpperLimit := @note_113

/-- On the right use all right endpoints above `x`, and dually on the left. -/
theorem exercise_5_3_6 (E : Set ℝ) (x : ℝ) (f : ℝ → ℝ) :
    ((𝓝[E ∩ Ioi x] x).NeBot →
      limsup (fun y => (f y : EReal)) (𝓝[E ∩ Ioi x] x) =
        ⨅ b > x, ⨆ y ∈ Ioo x b ∩ E, (f y : EReal)) ∧
    ((𝓝[E ∩ Iio x] x).NeBot →
      limsup (fun y => (f y : EReal)) (𝓝[E ∩ Iio x] x) =
        ⨅ a < x, ⨆ y ∈ Ioo a x ∩ E, (f y : EReal)) := by
  constructor
  · intro _
    rw [inter_comm E (Ioi x), nhdsWithin_inter']
    exact ((nhdsGT_basis x).inf_principal E).limsup_eq_iInf_iSup
  · intro _
    rw [inter_comm E (Iio x), nhdsWithin_inter']
    exact ((nhdsLT_basis x).inf_principal E).limsup_eq_iInf_iSup

abbrev OneSidedUpperLimitsByOpenIntervals := exercise_5_3_6

namespace LimitExtremes

theorem split_puncture (E : Set ℝ) (x : ℝ) :
    𝓝[E \ {x}] x = 𝓝[E ∩ Ioi x] x ⊔ 𝓝[E ∩ Iio x] x := by
  rw [← nhdsWithin_union, ← inter_union_distrib_left, union_comm (Ioi x), Iio_union_Ioi,
    sdiff_eq]

theorem four_values (hr : (𝓝[E ∩ Ioi x] x).NeBot) (hl : (𝓝[E ∩ Iio x] x).NeBot)
    (f : ℝ → ℝ) (a : EReal) :
    Tendsto (fun y => (f y : EReal)) (𝓝[E \ {x}] x) (𝓝 a) ↔
      liminf (fun y => (f y : EReal)) (𝓝[E ∩ Ioi x] x) = a ∧
      limsup (fun y => (f y : EReal)) (𝓝[E ∩ Ioi x] x) = a ∧
      liminf (fun y => (f y : EReal)) (𝓝[E ∩ Iio x] x) = a ∧
      limsup (fun y => (f y : EReal)) (𝓝[E ∩ Iio x] x) = a := by
  haveI : (𝓝[E ∩ Ioi x] x).NeBot := hr
  haveI : (𝓝[E ∩ Iio x] x).NeBot := hl
  rw [split_puncture, tendsto_sup]
  exact ⟨fun h => ⟨h.1.liminf_eq, h.1.limsup_eq, h.2.liminf_eq, h.2.limsup_eq⟩,
    fun h => ⟨tendsto_of_liminf_eq_limsup h.1 h.2.1,
      tendsto_of_liminf_eq_limsup h.2.2.1 h.2.2.2⟩⟩

end LimitExtremes

theorem exercise_5_3_8 (hx : x ∈ derivedSet E) (hr : (𝓝[E ∩ Ioi x] x).NeBot)
    (hl : (𝓝[E ∩ Iio x] x).NeBot) (f : ℝ → ℝ) :
    (∃ L : ℝ, Tendsto f (𝓝[E \ {x}] x) (𝓝 L)) ↔
    ∃ L : ℝ,
      liminf (fun y => (f y : EReal)) (𝓝[E ∩ Ioi x] x) = L ∧
      limsup (fun y => (f y : EReal)) (𝓝[E ∩ Ioi x] x) = L ∧
      liminf (fun y => (f y : EReal)) (𝓝[E ∩ Iio x] x) = L ∧
      limsup (fun y => (f y : EReal)) (𝓝[E ∩ Iio x] x) = L := by
  apply exists_congr
  intro L
  rw [← EReal.tendsto_coe]
  exact LimitExtremes.four_values hr hl f L

abbrev FiniteLimitIffFourOneSidedExtremesAgree := @exercise_5_3_8

theorem exercise_5_3_9 (hx : x ∈ derivedSet E) (hr : (𝓝[E ∩ Ioi x] x).NeBot)
    (hl : (𝓝[E ∩ Iio x] x).NeBot) (f : ℝ → ℝ) :
    Tendsto f (𝓝[E \ {x}] x) atTop ↔
      liminf (fun y => (f y : EReal)) (𝓝[E ∩ Ioi x] x) = ⊤ ∧
      limsup (fun y => (f y : EReal)) (𝓝[E ∩ Ioi x] x) = ⊤ ∧
      liminf (fun y => (f y : EReal)) (𝓝[E ∩ Iio x] x) = ⊤ ∧
      limsup (fun y => (f y : EReal)) (𝓝[E ∩ Iio x] x) = ⊤ := by
  rw [← EReal.tendsto_coe_nhds_top_iff]
  exact LimitExtremes.four_values hr hl f ⊤

abbrev InfiniteLimitIffFourOneSidedExtremesAreTop := @exercise_5_3_9

end Bruckner.ElementaryRealAnalysis.Chapter05
