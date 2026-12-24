import Tao.Analysis2.Chapter07.RayCriteria
import Mathlib.Topology.Order.LiminfLimsup

/-! Lemma 7.5.10. Number the positive integers starting with index
zero. A strict lower bound for an infimum admits an intermediate
rational, which supplies a common lower bound on every term. -/

namespace Tao.Analysis2.Chapter07

noncomputable section
open Set Filter Topology

variable {n : ℕ} {Ω : Set (Coordinates n)} {f : ℕ → Coordinates n → EReal}

theorem p178_l31 (h : ∀ k, ExtendedMeasurable Ω (f k)) :
    ExtendedMeasurable Ω (fun x => ⨆ k, f k x) := by
  intro a
  have he : Ω ∩ (fun x => ⨆ k, f k x) ⁻¹' Ioi (a:EReal) =
      ⋃ k, Ω ∩ (f k) ⁻¹' Ioi (a:EReal) := by
    ext x
    simp [lt_iSup_iff]
  rw [he]
  exact (lemma_7_4_9 (E := fun k => Ω ∩ (f k) ⁻¹' Ioi (a:EReal))
    fun k => h k a).1

abbrev CountableSupremumMeasurable := @p178_l31

theorem p178_l41 (h : ∀ k, ExtendedMeasurable Ω (f k)) :
    ExtendedMeasurable Ω (fun x => ⨅ k, f k x) := by
  intro a
  let E (q : {q : ℚ // a < (q:ℝ)}) (k : ℕ) :=
    Ω ∩ (f k) ⁻¹' Ioi ((q.val : ℝ) : EReal)
  have he : Ω ∩ (fun x => ⨅ k, f k x) ⁻¹' Ioi (a:EReal) = ⋃ q, ⋂ k, E q k := by
    ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨hx,ht⟩
      change (a:EReal) < ⨅ k, f k x at ht
      obtain ⟨q,hq,hr⟩ := EReal.exists_rat_btwn_of_lt ht
      exact ⟨⟨q,EReal.coe_lt_coe_iff.mp hq⟩,mem_iInter.mpr fun k =>
        ⟨hx,hr.trans_le (iInf_le _ k)⟩⟩
    · rintro ⟨q,hq⟩
      exact ⟨(mem_iInter.mp hq 0).1,(EReal.coe_lt_coe_iff.mpr q.property).trans_le
        (le_iInf fun k => le_of_lt (mem_iInter.mp hq k).2)⟩
  rw [he]
  exact (lemma_7_4_9 (E := fun q => ⋂ k, E q k) fun q =>
    (lemma_7_4_9 (E := E q) fun k => h k q.val).2).1

abbrev CountableInfimumMeasurable := @p178_l41

theorem p178_l43 (h : ∀ k, ExtendedMeasurable Ω (f k)) :
    ExtendedMeasurable Ω (fun x => limsup (fun k => f k x) atTop) ∧
    ExtendedMeasurable Ω (fun x => liminf (fun k => f k x) atTop) := by
  simp only [limsup_eq_iInf_iSup_of_nat',liminf_eq_iSup_iInf_of_nat']
  constructor
  · exact p178_l41 (f := fun j x => ⨆ k, f (k+j) x) fun j =>
      p178_l31 (f := fun k => f (k+j)) fun k => h _
  · exact p178_l31 (f := fun j x => ⨅ k, f (k+j) x) fun j =>
      p178_l41 (f := fun k => f (k+j)) fun k => h _

abbrev MeasurableTailLimits := @p178_l43

theorem p178_l29 (h : ∀ k, ExtendedMeasurable Ω (f k)) {g : Coordinates n → EReal}
    (ht : ∀ x ∈ Ω, Tendsto (fun k => f k x) atTop (𝓝 (g x))) :
    ExtendedMeasurable Ω g := by
  intro a
  have he : Ω ∩ g ⁻¹' Ioi (a:EReal) =
      Ω ∩ (fun x => limsup (fun k => f k x) atTop) ⁻¹' Ioi (a:EReal) := by
    ext x
    by_cases hx : x ∈ Ω
    · simp [hx,(ht x hx).limsup_eq]
    · simp [hx]
  rw [he]
  exact (p178_l43 h).1 a

abbrev PointwiseLimitMeasurable := @p178_l29

theorem lemma_7_5_10 (h : ∀ k, ExtendedMeasurable Ω (f k)) :
    ExtendedMeasurable Ω (fun x => ⨆ k, f k x) ∧
    ExtendedMeasurable Ω (fun x => ⨅ k, f k x) ∧
    ExtendedMeasurable Ω (fun x => limsup (fun k => f k x) atTop) ∧
    ExtendedMeasurable Ω (fun x => liminf (fun k => f k x) atTop) ∧
    ∀ g : Coordinates n → EReal, (∀ x ∈ Ω, Tendsto (fun k => f k x) atTop (𝓝 (g x))) →
      ExtendedMeasurable Ω g :=
  ⟨p178_l31 h,p178_l41 h,(p178_l43 h).1,(p178_l43 h).2,fun _ ht => p178_l29 h ht⟩

abbrev LimitsOfMeasurableMaps := @lemma_7_5_10

end

end Tao.Analysis2.Chapter07
