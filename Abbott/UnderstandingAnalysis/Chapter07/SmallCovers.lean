import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.CantorSet
import Mathlib.Analysis.SpecificLimits.Basic

/-!
Covers by open intervals of small total length, with finitely or countably many
intervals. Countable covers describe sets of measure zero; for compact sets a finite
number of intervals is enough.
-/

namespace Abbott.UnderstandingAnalysis.Chapter07
open Set MeasureTheory

variable {E : Set ℝ}

def HasSmallFiniteCovers (E : Set ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (a b : Fin N → ℝ), (∀ i, a i < b i) ∧
    E ⊆ (⋃ i, Ioo (a i) (b i)) ∧ (∑ i, (b i-a i)) < ε

def IsNullSet (E : Set ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ a b : ℕ → ℝ, (∀ n, a n < b n) ∧
    E ⊆ (⋃ n, Ioo (a n) (b n)) ∧ ∃ s, HasSum (fun n => b n-a n) s ∧ s < ε

theorem nullIff (E : Set ℝ) : IsNullSet E ↔ volume E = 0 := by
  constructor
  · intro h
    refine nonpos_iff_eq_zero.mp (ENNReal.le_of_forall_pos_le_add fun ε e _ => ?_)
    obtain ⟨a,b,k,l,s,S,r⟩ := h ε e
    calc volume E ≤ ∑' n, volume (Ioo (a n) (b n)) := (measure_mono l).trans (measure_iUnion_le _)
      _ = ENNReal.ofReal s := by
        simp only [Real.volume_Ioo]
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => sub_nonneg.mpr (k n).le) S.summable,S.tsum_eq]
      _ ≤ 0+ε := by
        rw [zero_add,← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal r.le
  · intro h ε e
    have t : StieltjesFunction.id.outer E < ENNReal.ofReal (ε/2) := by
      have : StieltjesFunction.id.outer E = volume E := by
        rw [Real.volume_val,StieltjesFunction.measure]; rfl
      rw [this,h]; exact ENNReal.ofReal_pos.mpr (half_pos e)
    rw [StieltjesFunction.outer,OuterMeasure.ofFunction_apply] at t
    obtain ⟨S,t⟩ := iInf_lt_iff.mp t
    obtain ⟨cov,t⟩ := iInf_lt_iff.mp t
    have fin := ENNReal.ne_top_of_tsum_ne_top t.ne_top
    let r (n : ℕ) := (StieltjesFunction.id.length (S n)).toReal+ε/2/2/2^n
    have pos (n : ℕ) : 0 < r n := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg (by positivity)
    have H (n : ℕ) : ∃ a : ℝ, S n ⊆ Ioo a (a+r n) := by
      have u : StieltjesFunction.id.length (S n) < ENNReal.ofReal (r n) :=
        (ENNReal.lt_ofReal_iff_toReal_lt (fin n)).mpr (lt_add_of_pos_right _ (by positivity))
      rw [StieltjesFunction.length_eq] at u
      obtain ⟨x,u⟩ := iInf_lt_iff.mp u
      obtain ⟨y,u⟩ := iInf_lt_iff.mp u
      obtain ⟨m,u⟩ := iInf_lt_iff.mp u
      have v : y-x < r n := (ENNReal.ofReal_lt_ofReal_iff (pos n)).mp u
      refine ⟨x,fun z hz => ?_⟩
      have := m ⟨hz,fun c => (not_isBot z) c⟩
      exact ⟨this.1,by linarith [this.2]⟩
    choose a ha using H
    refine ⟨a,fun n => a n+r n,fun n => lt_add_of_pos_right _ (pos n),
      cov.trans (iUnion_mono ha),_,by simpa only [add_sub_cancel_left,r] using
        (ENNReal.hasSum_toReal t.ne_top).add (hasSum_geometric_two' (ε/2)),?_⟩
    have := ENNReal.toReal_lt_of_lt_ofReal t
    rw [ENNReal.tsum_toReal_eq fin] at this
    linarith

theorem finiteCoversNull (h : HasSmallFiniteCovers E) : IsNullSet E := by
  refine (nullIff E).mpr (nonpos_iff_eq_zero.mp (ENNReal.le_of_forall_pos_le_add fun ε e _ => ?_))
  obtain ⟨N,a,b,k,l,r⟩ := h ε e
  refine (measure_mono l).trans ((measure_iUnion_le _).trans ?_)
  simp only [Real.volume_Ioo,tsum_fintype]
  rw [zero_add,← ENNReal.ofReal_sum_of_nonneg fun i _ => sub_nonneg.mpr (k i).le,
    ← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal r.le

theorem compactFiniteCovers (k : IsCompact E) (h : IsNullSet E) : HasSmallFiniteCovers E := by
  intro ε e
  obtain ⟨a,b,l,m,s,S,r⟩ := h ε e
  obtain ⟨t,ht⟩ := k.elim_finite_subcover _ (fun _ => isOpen_Ioo) m
  let i := t.equivFin.symm
  refine ⟨t.card,fun j => a (i j),fun j => b (i j),fun j => l _,fun x hx => ?_,?_⟩
  · obtain ⟨n,hn,y⟩ := mem_iUnion₂.mp (ht hx)
    exact mem_iUnion.mpr ⟨i.symm ⟨n,hn⟩,by simpa using y⟩
  · rw [i.sum_comp fun n : t => b n-a n,Finset.sum_coe_sort t fun n => b n-a n]
    exact (sum_le_hasSum t (fun n _ => sub_nonneg.mpr (l n).le) S).trans_lt r

theorem cantorSmallCovers : IsNullSet cantorSet ↔ HasSmallFiniteCovers cantorSet :=
  ⟨compactFiniteCovers isCompact_cantorSet,finiteCoversNull⟩

end Abbott.UnderstandingAnalysis.Chapter07
