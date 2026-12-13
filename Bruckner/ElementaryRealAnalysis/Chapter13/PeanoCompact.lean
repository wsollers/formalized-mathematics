import Bruckner.ElementaryRealAnalysis.Chapter13.PeanoIntegral
import Bruckner.ElementaryRealAnalysis.Chapter13.FunctionMetrics
import Mathlib.Tactic.Choose
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.Sequences

/-! §13.12.6. Compactness is asserted for the **closure** of the polygon
family, not for the family itself. Only the approximants, not the vector
field, share a Lipschitz constant. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Chapter04 Filter Set Topology
open scoped NNReal

variable {f : ℝ × ℝ → ℝ} {c y r M : ℝ}

namespace Peano

theorem compactFamily {ι : Type*} {B : ℝ} (hM : 0 ≤ M)
    (F : ι → ContinuousIntervalMaps c (c + r))
    (hb : ∀ i t, |F i t| ≤ B)
    (hl : ∀ i, LipschitzWith ⟨M, hM⟩ (F i)) :
    UniformEquicontinuous (fun i t => F i t) ∧ IsCompact (closure (range F)) := by
  refine ⟨LipschitzWith.uniformEquicontinuous _ _ hl, ?_⟩
  let e := (ContinuousMap.isometryEquivBoundedOfCompact (Icc c (c + r)) ℝ).toHomeomorph
  rw [← e.isCompact_image, e.image_closure]
  refine BoundedContinuousFunction.arzela_ascoli (Icc (-B) B) isCompact_Icc _ ?_ ?_
  · rintro _ t ⟨_, ⟨i, rfl⟩, rfl⟩
    exact abs_le.mp (hb i t)
  · apply UniformEquicontinuous.equicontinuous
    apply LipschitzWith.uniformEquicontinuous _ ⟨M, hM⟩
    rintro ⟨_, _, ⟨i, rfl⟩, rfl⟩
    exact hl i

theorem graphBound {x z : ℝ} (hw : (x, z) ∈ PeanoWedge c y r M) :
    |z| ≤ |y| + M * r := by
  have hl : y - M * r ≤ z := hw.1.2.1
  have hu : z ≤ y + M * r := hw.1.2.2
  exact abs_le.mpr ⟨by linarith [neg_le_abs y], by linarith [le_abs_self y]⟩

theorem extract {ι : Type*} {K : ι → ℝ → ℝ} (hc : ∀ i, Continuous (K i))
    (h : c ≤ c + r) (s : ℕ → ι)
    (hk : IsCompact (closure (range (fun i =>
      (⟨_, (hc i).continuousOn.restrict⟩ : ContinuousIntervalMaps c (c + r)))))) :
    ∃ g ∈ closure (range (fun i =>
        (⟨_, (hc i).continuousOn.restrict⟩ : ContinuousIntervalMaps c (c + r)))),
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        TendstoUniformlyOn (fun n => K (s (φ n))) (IccExtend h g) atTop (Icc c (c + r)) := by
  let F : ι → ContinuousIntervalMaps c (c + r) := fun i => ⟨_, (hc i).continuousOn.restrict⟩
  obtain ⟨g, hg, φ, hφ, ht⟩ := hk.tendsto_subseq (x := F ∘ s)
    (fun n => subset_closure (mem_range_self (s n)))
  have hu := ContinuousMap.tendsto_iff_tendstoUniformly.mp ht
  refine ⟨g, hg, φ, hφ, Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_⟩
  filter_upwards [Metric.tendstoUniformly_iff.mp hu ε hε] with n hn
  intro x hx
  rw [IccExtend_of_mem _ _ hx]
  exact hn ⟨x, hx⟩

end Peano

theorem p924_l25 (h : Peano.Box f c y r M)
    {n : ℕ → ℕ} {u : ℕ → ℕ → ℝ}
    (hp : ∀ i, IntervalPartition c (c + r) (n i) (u i)) :
    let K := fun i => EulerPolygon f y (u i) (n i)
    ∃ k, Continuous k ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      TendstoUniformlyOn (K ∘ φ) k atTop (Icc c (c + r)) := by
  intro K
  have hc : ∀ i, Continuous (K i) := fun i => (p924_l17 (hp i) f y).1
  let F : ℕ → ContinuousIntervalMaps c (c + r) := fun i => ⟨_, (hc i).continuousOn.restrict⟩
  have hb (i) (t : Icc c (c + r)) : |F i t| ≤ |y| + M * r :=
    Peano.graphBound ((p926_l32_corrected h (hp i)).1 _ t.property)
  have hl (i) : LipschitzWith ⟨M, h.pos.le⟩ (F i) := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    change dist (K i s) (K i t) ≤ M * dist (s : ℝ) (t : ℝ)
    rw [Real.dist_eq, Real.dist_eq]
    exact (p926_l32_corrected h (hp i)).2 _ s.property _ t.property
  obtain ⟨g, _, φ, hφ, ht⟩ := Peano.extract hc h.right.le id
    (Peano.compactFamily h.pos.le F hb hl).2
  exact ⟨IccExtend h.right.le g, continuous_IccExtend_iff.mpr g.continuous, φ, hφ, ht⟩

abbrev EulerSequencesHaveUniformlyConvergentSubsequences := @p924_l25

theorem p927_l10 (h : Peano.Box f c y r M) :
    ∃ K : Ioi (0 : ℝ) → ℝ → ℝ, ∀ ε : Ioi (0 : ℝ), Peano.Approx f c y r M ε (K ε) := by
  choose K hK using fun ε : Ioi (0 : ℝ) => p925_l26 h ε.property
  exact ⟨K, hK⟩

abbrev EulerToleranceFamily := @p927_l10

variable {K : Ioi (0 : ℝ) → ℝ → ℝ}

abbrev Peano.maps (hK : ∀ ε : Ioi (0 : ℝ), Peano.Approx f c y r M ε (K ε))
    (ε : Ioi (0 : ℝ)) : ContinuousIntervalMaps c (c + r) :=
  ⟨_, (hK ε).cont.continuousOn.restrict⟩

theorem p927_l11 (h : Peano.Box f c y r M)
    (hK : ∀ ε : Ioi (0 : ℝ), Peano.Approx f c y r M ε (K ε)) :
    (∀ ε, ∀ t ∈ Icc c (c + r), |K ε t| ≤ |y| + M * r) ∧
    UniformEquicontinuous (fun ε t => Peano.maps hK ε t) ∧
    IsCompact (closure (range (Peano.maps hK))) := by
  have hb (ε) (t) (ht : t ∈ Icc c (c + r)) := Peano.graphBound ((hK ε).graph t ht)
  refine ⟨hb, Peano.compactFamily h.pos.le (Peano.maps hK) (fun ε t => hb ε t t.property) ?_⟩
  intro ε
  apply LipschitzWith.of_dist_le_mul
  intro s t
  exact ((hK ε).lipschitz h).dist_le_mul _ s.property _ t.property

abbrev BoundedEquicontinuousEulerFamilyHasCompactClosure := @p927_l11

abbrev Peano.tolerance (n : ℕ) : Ioi (0 : ℝ) := ⟨1 / ((n : ℝ) + 1), mem_Ioi.mpr (by positivity)⟩

theorem p927_l28 (h : Peano.Box f c y r M)
    (hK : ∀ ε : Ioi (0 : ℝ), Peano.Approx f c y r M ε (K ε)) :
    ∃ g ∈ closure (range (Peano.maps hK)), ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Continuous (IccExtend h.right.le g) ∧
      TendstoUniformlyOn (fun n => K (Peano.tolerance (φ n))) (IccExtend h.right.le g)
        atTop (Icc c (c + r)) := by
  obtain ⟨g, hg, φ, hφ, hu⟩ := Peano.extract (K := K) (fun ε => (hK ε).cont)
    h.right.le Peano.tolerance (p927_l11 h hK).2.2
  exact ⟨g, hg, φ, hφ, continuous_IccExtend_iff.mpr g.continuous, hu⟩

abbrev EulerReciprocalTolerancesHaveContinuousUniformLimit := @p927_l28

end Bruckner.ElementaryRealAnalysis.Chapter13
