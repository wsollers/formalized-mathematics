import Kaplansky.SetTheoryAndMetricSpaces.Section4_2.OpenSets
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Tactic.Linarith

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Section4_2
open Set
open scoped Topology

theorem exercise_11 {U : Set ℝ} (hU : IsOpen U) (hb : Bornology.IsBounded U) :
    ∃ ι : Type, _root_.Countable ι ∧ ∃ a b : ι → ℝ,
      (∀ i, a i < b i) ∧ Pairwise (fun i j => Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j))) ∧
      U = ⋃ i, Ioo (a i) (b i) := by
  let I := {V : Set ℝ // ∃ x ∈ U, V = connectedComponentIn U x}
  have hsub (i : I) : i.val ⊆ U := by
    obtain ⟨x, hx, he⟩ := i.property
    rw [he]; exact connectedComponentIn_subset _ _
  have hopen (i : I) : IsOpen i.val := by
    obtain ⟨x, hx, he⟩ := i.property
    rw [he]; exact hU.connectedComponentIn
  have hconn (i : I) : IsConnected i.val := by
    obtain ⟨x, hx, he⟩ := i.property
    rw [he]; exact isConnected_connectedComponentIn_iff.mpr hx
  have hd : Pairwise (fun i j : I => Disjoint i.val j.val) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro z hzi hzj
    obtain ⟨x, hx, he⟩ := i.property
    obtain ⟨y, hy, he'⟩ := j.property
    rw [he] at hzi
    rw [he'] at hzj
    apply hij
    apply Subtype.ext
    exact he.trans ((connectedComponentIn_eq hzi).trans ((connectedComponentIn_eq hzj).symm.trans he'.symm))
  have hcount : _root_.Countable I := hd.countable_of_isOpen_disjoint hopen fun i => (hconn i).nonempty
  have hint (i : I) : i.val = Ioo (sInf i.val) (sSup i.val) := by
    have hbi := hb.subset (hsub i)
    apply subset_antisymm
    · intro x hx
      obtain ⟨l, r, hxl, hxr⟩ := mem_nhds_iff_exists_Ioo_subset.mp ((hopen i).mem_nhds hx)
      have hy : (l+x)/2 ∈ i.val := hxr (by constructor <;> linarith [hxl.1, hxl.2])
      have hz : (x+r)/2 ∈ i.val := hxr (by constructor <;> linarith [hxl.1, hxl.2])
      exact ⟨lt_of_le_of_lt (csInf_le hbi.bddBelow hy) (by linarith [hxl.1]),
        lt_of_lt_of_le (by linarith [hxl.2]) (le_csSup hbi.bddAbove hz)⟩
    · exact (hconn i).Ioo_csInf_csSup_subset hbi.bddBelow hbi.bddAbove
  refine ⟨I, hcount, (fun i => sInf i.val), (fun i => sSup i.val), ?_, ?_, ?_⟩
  · intro i
    obtain ⟨x, hx⟩ := (hconn i).nonempty
    rw [hint i] at hx
    exact hx.1.trans hx.2
  · intro i j hij
    simpa only [← hint i, ← hint j] using hd hij
  · ext x
    constructor
    · intro hx
      let i : I := ⟨connectedComponentIn U x, x, hx, rfl⟩
      apply mem_iUnion.mpr
      refine ⟨i, ?_⟩
      rw [← hint i]
      exact mem_connectedComponentIn hx
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact hsub i (by rwa [hint i])
abbrev BoundedOpenRealIntervals := @exercise_11

theorem exercise_12 {U : Set ℝ} (hU : IsOpen U) (hne : U.Nonempty) :
    Cardinal.mk U = Cardinal.continuum := by
  obtain ⟨a, b, hab, hsub⟩ := hU.exists_Ioo_subset hne
  apply le_antisymm
  · exact (Cardinal.mk_set_le U).trans_eq Cardinal.mk_real
  · rw [← Cardinal.mk_Ioo_real hab]
    exact Cardinal.mk_le_mk_of_subset hsub
abbrev NonemptyRealOpenCardinality := @exercise_12

end Kaplansky.SetTheoryAndMetricSpaces.Section4_2
