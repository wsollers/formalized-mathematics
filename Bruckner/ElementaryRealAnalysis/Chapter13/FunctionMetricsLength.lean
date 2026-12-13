import Bruckner.ElementaryRealAnalysis.Chapter13.Metric
import Bruckner.ElementaryRealAnalysis.Chapter04.Components
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Real

/-! Exercise 13.3.10. No boundedness near either endpoint is required.
The sum is indexed by the actual component intervals, including the
empty family when the two functions coincide. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Chapter04 Set MeasureTheory
open scoped ENNReal

abbrev p832_l26_space := C(Ioo (0 : ℝ) 1, ℝ)
abbrev ContinuousOpenUnitMaps := p832_l26_space

def p832_l26 (f g : ContinuousOpenUnitMaps) : Set ℝ :=
  Subtype.val '' {x | f x ≠ g x}

abbrev DisagreementSet := p832_l26

theorem p832_l26_open (f g : ContinuousOpenUnitMaps) :
    IsOpen (DisagreementSet f g) ∧ DisagreementSet f g ⊆ Ioo 0 1 :=
  ⟨isOpen_Ioo.isOpenMap_subtype_val _ (isOpen_ne_fun f.continuous g.continuous),
    by rintro _ ⟨t, _, rfl⟩; exact t.property⟩

abbrev DisagreementIsAnOpenSubsetOfTheUnitInterval := p832_l26_open

theorem p832_l27 (f g : ContinuousOpenUnitMaps) :
    let U := DisagreementSet f g
    (ComponentIntervals U).Countable ∧ (ComponentIntervals U).Pairwise Disjoint ∧
      ⋃₀ (ComponentIntervals U) = U ∧
      ∀ I ∈ ComponentIntervals U, sInf I < sSup I ∧ I = Ioo (sInf I) (sSup I) := by
  obtain ⟨ho, hs⟩ := p832_l26_open f g
  dsimp only
  rcases (DisagreementSet f g).eq_empty_or_nonempty with he | hn
  · rw [he]
    simp [ComponentIntervals, p253_l23]
  obtain ⟨S, ⟨_, hc, _, hI, hd, hu⟩, _⟩ := theorem_4_15 ho hn
  rw [p254_l16 hI hd hu]
  refine ⟨hc, hd, hu, fun I hi => ?_⟩
  obtain ⟨hne, hop, hconn⟩ := hI I hi
  have hsub : I ⊆ Ioo (0 : ℝ) 1 := (subset_sUnion_of_mem hi).trans (hu.subset.trans hs)
  have hl : BddBelow I := ⟨0, fun _ hx => (hsub hx).1.le⟩
  have hr : BddAbove I := ⟨1, fun _ hx => (hsub hx).2.le⟩
  have hi' := interior_maximal (subset_Icc_csInf_csSup hl hr) hop
  rw [interior_Icc] at hi'
  have hcon : IsConnected I := ⟨hne, hconn.isPreconnected⟩
  exact ⟨nonempty_Ioo.mp (hne.mono hi'), hi'.antisymm (hcon.Ioo_csInf_csSup_subset hl hr)⟩

abbrev DisagreementDecomposesIntoDisjointOpenIntervals := p832_l27

def p832_l27_distance (f g : ContinuousOpenUnitMaps) : ℝ :=
  ∑' I : ↥(ComponentIntervals (DisagreementSet f g)), (sSup I.val - sInf I.val)

abbrev DisagreementLength := p832_l27_distance

private theorem finiteDisagreement (f g : ContinuousOpenUnitMaps) :
    volume (DisagreementSet f g) ≠ ∞ :=
  measure_ne_top_of_subset (p832_l26_open f g).2 (by simp)

theorem p832_l27_sum (f g : ContinuousOpenUnitMaps) :
    HasSum (fun I : ↥(ComponentIntervals (DisagreementSet f g)) =>
      sSup I.val - sInf I.val) (volume.real (DisagreementSet f g)) := by
  obtain ⟨hc, hd, hu, hi⟩ := p832_l27 f g
  let S := ComponentIntervals (DisagreementSet f g)
  letI : Countable ↥S := hc.to_subtype
  have hop (I : S) : IsOpen I.val := by
    rw [(hi _ I.property).2]
    exact isOpen_Ioo
  have hv : volume (DisagreementSet f g) = ∑' I : S, volume I.val := by
    have he : (⋃ I : S, I.val) = DisagreementSet f g := sUnion_eq_iUnion.symm.trans hu
    exact (congrArg volume he.symm).trans
      (measure_iUnion (f := fun I : S => I.val)
        (fun {I J} h => hd I.property J.property (fun e => h (Subtype.ext e)))
        (fun I => (hop I).measurableSet))
  have hf : (∑' I : S, volume I.val) ≠ ∞ := hv ▸ finiteDisagreement f g
  have h := ENNReal.hasSum_toReal hf
  rw [← ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top hf), ← hv] at h
  change HasSum (fun I : S => volume.real I.val) (volume.real (DisagreementSet f g)) at h
  have hlen (I : S) : volume.real I.val = sSup I.val - sInf I.val := by
    obtain ⟨hlt, he⟩ := hi I.val I.property
    exact (congrArg volume.real he).trans (Real.volume_real_Ioo_of_le hlt.le)
  exact (show (fun I : S => volume.real I.val) = (fun I : S => sSup I.val - sInf I.val)
    from funext hlen) ▸ h

abbrev SumOfComponentLengthsEqualsDisagreementMeasure := p832_l27_sum

private theorem lengthEq (f g : ContinuousOpenUnitMaps) :
    DisagreementLength f g = volume.real (DisagreementSet f g) :=
  (p832_l27_sum f g).tsum_eq

theorem exercise_13_3_10 : MetricLaws DisagreementLength := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f g
    rw [lengthEq]
    exact measureReal_nonneg
  · intro f g
    rw [lengthEq]
    constructor
    · intro hz
      apply ContinuousMap.ext
      intro x
      by_contra hne
      have hn : (DisagreementSet f g).Nonempty := ⟨x.val, x, hne, rfl⟩
      have hp : 0 < volume (DisagreementSet f g) := (p832_l26_open f g).1.measure_pos volume hn
      exact (ENNReal.toReal_pos hp.ne' (finiteDisagreement f g)).ne' hz
    · rintro rfl
      simp [DisagreementSet, p832_l26]
  · intro f g
    have he : DisagreementSet f g = DisagreementSet g f := by
      have h : {x | f x ≠ g x} = {x | g x ≠ f x} := Set.ext fun _ => ne_comm
      exact congrArg (Set.image (Subtype.val : Ioo (0 : ℝ) 1 → ℝ)) h
    rw [lengthEq, lengthEq, he]
  · intro f g h
    have hsub : DisagreementSet f g ⊆ DisagreementSet f h ∪ DisagreementSet h g := by
      rintro _ ⟨x, hx, rfl⟩
      by_cases h₁ : f x = h x
      · exact Or.inr ⟨x, fun h₂ => hx (h₁.trans h₂), rfl⟩
      · exact Or.inl ⟨x, h₁, rfl⟩
    have hfin : volume (DisagreementSet f h ∪ DisagreementSet h g) ≠ ∞ :=
      measure_ne_top_of_subset (union_subset (p832_l26_open f h).2 (p832_l26_open h g).2)
        (by simp)
    simp only [lengthEq]
    exact (measureReal_mono hsub hfin).trans (measureReal_union_le _ _)

abbrev DisagreementLengthIsAMetric := exercise_13_3_10

end Bruckner.ElementaryRealAnalysis.Chapter13
