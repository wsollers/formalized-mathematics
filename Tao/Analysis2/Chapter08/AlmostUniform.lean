import Tao.Analysis2.Chapter08.GeometricExceptionalSets
import Tao.Analysis2.Chapter08.FatouHypothesis

/-! Exercise 8.2.9. Pointwise convergence makes the literal
“for all n” exception empty. Use the stronger “for some n”
tail sets to obtain uniform convergence off a small set. -/

namespace Tao.Analysis2.Chapter08

noncomputable section
open Set Chapter07 Filter Topology
open scoped Classical ENNReal

variable {f : ℕ → Coordinates 1 → ℝ} {ε : ℝ}

def tailException (f : ℕ → Coordinates 1 → ℝ) (a : ℝ) (N : ℕ) :=
  {x ∈ unitLine | ∃ k ≥ N, a < f k x}

theorem p192_l08 (ht : ∀ x ∈ unitLine, Tendsto (fun k => f k x) atTop (𝓝 0))
    (m N : ℕ) : {x ∈ unitLine | ∀ k ≥ N, 1 / ((m:ℝ)+1) < f k x} = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr ?_
  rintro x ⟨hx,h⟩
  have hh := (ht x hx).eventually (gt_mem_nhds (by positivity : (0:ℝ) < 1 / ((m:ℝ)+1)))
  obtain ⟨k,hk,hk'⟩ := ((eventually_ge_atTop N).and hh).exists
  exact (h k hk).not_ge (le_of_lt hk')

abbrev LiteralTailExceptionEmpty := @p192_l08

theorem tailExceptionMeasurable (hm : ∀ k, MeasurableOnDomain unitLine (f k))
    (a : ℝ) (N : ℕ) : Lebesgue (tailException f a N) := by
  let A (k : ℕ) := unitLine ∩ (f (k+N)) ⁻¹' Ioi a
  have he : tailException f a N = ⋃ k, A k := by
    ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨hx,k,hk,he⟩
      refine ⟨k-N,hx,?_⟩
      rw [Nat.sub_add_cancel hk]
      exact he
    · rintro ⟨k,hx,h⟩
      exact ⟨hx,k+N,by omega,h⟩
  rw [he]
  exact (lemma_7_4_9 (E := A) fun k => hm _ _ isOpen_Ioi).1

theorem p192_l07 (hm : ∀ k, MeasurableOnDomain unitLine (f k))
    (ht : ∀ x ∈ unitLine, Tendsto (fun k => f k x) atTop (𝓝 0))
    (he : 0 < ε) (m : ℕ) :
    ∃ N, outer (tailException f (1 / ((m:ℝ)+1)) N) ≤ ENNReal.ofReal (ε / 2^(m+1)) := by
  let a := 1 / ((m:ℝ)+1)
  let A := tailException f a
  have ha : Antitone A := by
    rintro i j hij x ⟨hx,k,hk,h⟩
    exact ⟨hx,k,hij.trans hk,h⟩
  have hfin : outer (A 0) < ∞ :=
    (lemma_7_2_5_vii (show A 0 ⊆ unitLine from fun _ hx => hx.1)).trans_lt
      (p167_l53.trans_lt ENNReal.one_lt_top)
  have hu : (⋂ k, A k) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun x hx => ?_
    have h := (ht x (mem_iInter.mp hx 0).1).eventually
      (gt_mem_nhds (show (0:ℝ) < a by unfold a; positivity))
    obtain ⟨N,hN⟩ := eventually_atTop.1 h
    obtain ⟨k,hk,hk'⟩ := (mem_iInter.mp hx N).2
    exact hk'.not_ge (le_of_lt (hN k hk))
  have h := exercise_7_2_3_b p175_l42 (tailExceptionMeasurable hm a) ha hfin
  rw [hu,lemma_7_2_5_v] at h
  obtain ⟨N,hN⟩ := (h.eventually (gt_mem_nhds
    (ENNReal.ofReal_pos.mpr (show 0 < ε / 2^(m+1) by positivity)))).exists
  exact ⟨N,le_of_lt hN⟩

abbrev TailExceptionSmall := @p192_l07

theorem exercise_8_2_9 (hm : ∀ k, MeasurableOnDomain unitLine (f k))
    (hn : ∀ k, ∀ x ∈ unitLine, 0 ≤ f k x)
    (ht : ∀ x ∈ unitLine, Tendsto (fun k => f k x) atTop (𝓝 0)) (he : 0 < ε) :
    ∃ E : Set (Coordinates 1), E ⊆ unitLine ∧ Lebesgue E ∧ outer E ≤ ENNReal.ofReal ε ∧
      TendstoUniformlyOn f (fun _ => 0) atTop (unitLine \ E) := by
  choose N hN using p192_l07 hm ht he
  let A (m : ℕ) := tailException f (1 / ((m:ℝ)+1)) (N m)
  have h (m) : Lebesgue (A m) := tailExceptionMeasurable hm _ _
  refine ⟨⋃ m, A m,iUnion_subset fun m _ hx => hx.1,(lemma_7_4_9 h).1,
    geometricUnion he hN,Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro δ hδ
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt hδ
  filter_upwards [eventually_ge_atTop (N m)] with k hk
  intro x hx
  rw [Real.dist_eq,zero_sub,abs_neg,abs_of_nonneg (hn _ _ hx.1)]
  exact lt_of_le_of_lt (le_of_not_gt fun h =>
    hx.2 (mem_iUnion.mpr ⟨m,hx.1,k,hk,h⟩)) hm

abbrev AlmostUniformUnitInterval := @exercise_8_2_9

end

end Tao.Analysis2.Chapter08
