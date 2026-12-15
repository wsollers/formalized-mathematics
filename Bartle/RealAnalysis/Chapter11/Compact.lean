import Bartle.RealAnalysis.Chapter11.Covers
import Bartle.RealAnalysis.Chapter05.FinePartitions
import Bartle.RealAnalysis.Chapter05.IntervalExercises

namespace Bartle.RealAnalysis.Chapter11
noncomputable section
open Set Filter Topology Bornology Chapter03 Chapter04 Chapter05

variable {K : Set ℝ}

theorem theorem_11_2_4 (h : IsCompact K) : IsClosed K ∧ IsBounded K :=
  ⟨h.isClosed,h.isBounded⟩

theorem p333_l03 (h : IsCompact K) : ∃ n, K ⊆ Ioo (-idx n) (idx n) := by
  obtain ⟨M,m⟩ := h.isBounded.exists_norm_le
  obtain ⟨n,p⟩ := exists_nat_gt M
  refine ⟨n,fun x hx => abs_lt.mp ?_⟩
  rw [← Real.norm_eq_abs]
  exact (m x hx).trans_lt (by unfold idx; linarith)

abbrev away (u : ℝ) (n : ℕ) := {y : ℝ | invIdx n < |y-u|}

theorem p333_l25 (u : ℝ) : (∀ n, IsOpen (away u n)) ∧ (⋃ n, away u n) = {u}ᶜ := by
  refine ⟨fun _ => isOpen_lt continuous_const (continuous_id.sub continuous_const).abs,?_⟩
  ext y
  rw [mem_iUnion,mem_compl_iff,mem_singleton_iff]
  exact ⟨fun ⟨n,h⟩ => sub_ne_zero.mp (abs_pos.mp ((invPos n).trans h)),
    fun h => invSmall (abs_pos.mpr (sub_ne_zero.mpr h))⟩

theorem p333_l29 (h : IsCompact K) {u : ℝ} (e : u ∉ K) :
    ∃ m, K ⊆ away u m ∧ Disjoint K (Ioo (u-invIdx m) (u+invIdx m)) := by
  have m : Monotone (away u) := fun _ _ hij _ hx => lt_of_le_of_lt (invAnti hij) hx
  obtain ⟨n,p⟩ := h.elim_directed_cover _ (p333_l25 u).1 (by
    rw [(p333_l25 u).2]; exact fun _ hx he => e ((mem_singleton_iff.mp he) ▸ hx)) m.directed_le
  exact ⟨n,p,disjoint_left.mpr fun _ hx hy => (strip.mp hy).not_ge (p hx).le⟩

theorem theorem_11_2_5 : IsCompact K ↔ IsClosed K ∧ IsBounded K :=
  Metric.isCompact_iff_isClosed_bounded

def fails {ι : Type} (U : ι → Set ℝ) (K : Set ℝ) (a b : ℝ) :=
  ∀ s : Finset ι, ¬ definition_11_2_1_finite (K ∩ Icc a b) U s

theorem p333_l53 {ι : Type} (U : ι → Set ℝ) {a b : ℝ} (h : fails U K a b) :
    fails U K a ((a+b)/2) ∨ fails U K ((a+b)/2) b := by
  classical
  by_contra e
  unfold fails at e
  push_neg at e
  obtain ⟨⟨s,hs⟩,t,ht⟩ := e
  apply h (s ∪ t)
  rintro x ⟨hx,l,r⟩
  rcases le_total x ((a+b)/2) with p|p
  · obtain ⟨i,m⟩ := mem_iUnion.mp (hs ⟨hx,l,p⟩)
    obtain ⟨hi,xi⟩ := mem_iUnion.mp m
    exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨Finset.mem_union_left _ hi,xi⟩⟩
  · obtain ⟨i,m⟩ := mem_iUnion.mp (ht ⟨hx,p,r⟩)
    obtain ⟨hi,xi⟩ := mem_iUnion.mp m
    exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨Finset.mem_union_right _ hi,xi⟩⟩

theorem p333_l68 {ι : Type} {U : ι → Set ℝ} (c : definition_11_2_1 K U)
    {a b : ℝ} (h : fails U K a b) : (K ∩ Icc a b).Infinite := by
  intro f
  obtain ⟨s,p⟩ := f.isCompact.elim_finite_subcover U c.1 (inter_subset_left.trans c.2)
  exact h s p

theorem p334_l08 {r z ε : ℝ} {a b : SeqR} (l : ∀ n, z ∈ Icc (a n) (b n))
    (w : b 0-a 0 = 2*r) (step : ∀ n, b (n+1)-a (n+1) = (b n-a n)/2) (p : 0 < ε) :
    (∀ n, b n-a n = 2*r/2^n) ∧ ∃ n, Icc (a n) (b n) ⊆ Ioo (z-ε) (z+ε) := by
  have E (n : ℕ) : b n-a n = 2*r/2^n := by
    induction n with
    | zero => simpa using w
    | succ n ih => rw [step,ih,pow_succ]; ring
  have t : Lim (fun n => 2*r/2^n) 0 := by
    simpa [div_eq_mul_inv,inv_pow] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num)).const_mul (2*r)
  obtain ⟨n,hn⟩ := (t.eventually (gt_mem_nhds p)).exists
  change 2*r/2^n < ε at hn
  exact ⟨E,n,fun y hy => ⟨by linarith [hy.1,(l n).2,E n],by linarith [hy.2,(l n).1,E n]⟩⟩

theorem p334_l16 :
    (IsClosed (Ici (0:ℝ)) ∧ ¬ IsBounded (Ici (0:ℝ)) ∧ ¬ IsCompact (Ici (0:ℝ))) ∧
    (IsBounded (Ioo (0:ℝ) 1) ∧ ¬ IsClosed (Ioo (0:ℝ) 1) ∧ ¬ IsCompact (Ioo (0:ℝ) 1)) :=
  ⟨⟨isClosed_Ici,fun h => example_11_2_3_b.2 (theorem_11_2_5.mpr ⟨isClosed_Ici,h⟩),
      example_11_2_3_b.2⟩,
    ⟨Metric.isBounded_Ioo _ _,fun h => example_11_2_3_c.2
      (theorem_11_2_5.mpr ⟨h,Metric.isBounded_Ioo _ _⟩),example_11_2_3_c.2⟩⟩

theorem theorem_11_2_6 : IsCompact K ↔ ∀ x : SeqR, (∀ n ≥ 1, x n ∈ K) →
    ∃ a ∈ K, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Lim (x ∘ φ) a := by
  constructor
  · intro h x p
    exact h.isSeqCompact.subseq_of_frequently_in
      (Eventually.frequently (eventually_atTop.mpr ⟨1,p⟩))
  · intro h
    apply isCompact_iff_isSeqCompact.mpr
    intro x p
    exact h x fun n _ => p n

theorem p334_l35 (h : ¬ IsClosed K) : ∃ a ∉ K, ∃ x, PathTo K a x ∧
    ∀ φ : ℕ → ℕ, StrictMono φ → Lim (x ∘ φ) a := by
  rw [theorem_11_1_8] at h
  push_neg at h
  obtain ⟨a,p,q⟩ := h
  obtain ⟨x,m⟩ := theorem_4_1_2.mp p
  exact ⟨a,q,x,m,fun _ e => m.1.comp e.tendsto_atTop⟩

theorem p334_l40 (h : ¬ IsBounded K) : ∃ x : SeqR, (∀ n, x n ∈ K ∧ (n:ℝ) < |x n|) ∧
    ∀ φ : ℕ → ℕ, StrictMono φ → Tendsto (fun n => |x (φ n)|) atTop atTop := by
  rw [isBounded_iff_forall_norm_le] at h
  push_neg at h
  choose x p q using fun n : ℕ => h (n:ℝ)
  simp only [Real.norm_eq_abs] at q
  exact ⟨x,fun n => ⟨p n,q n⟩,fun φ m => tendsto_atTop_mono (fun n => (q (φ n)).le)
    (tendsto_natCast_atTop_atTop.comp m.tendsto_atTop)⟩

theorem exercise_11_2_9 (A : ℕ → Set ℝ) (k : ∀ n, IsCompact (A n))
    (e : ∀ n, (A n).Nonempty) (d : ∀ n, A (n+1) ⊆ A n) : (⋂ n, A n).Nonempty :=
  IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed A d e (k 0)
    (fun n => (k n).isClosed)

theorem p334_l44 {a b : ℝ} (l : a < b) :
    IsCompact (Icc a b) ↔ ∀ δ, Gauge δ a b → Admits δ a b := by
  classical
  constructor
  · intro compact δ h
    by_contra bad
    obtain ⟨u,v,L,R,d,w⟩ := exercise_5_5_8_b l bad
    obtain ⟨z,hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n => Icc (u n) (v n)) (fun n => d (Nat.le_succ n))
      (fun n => nonempty_Icc.mpr (w n).1.le) (by simpa [L,R] using compact)
      (fun _ => isClosed_Icc)
    have m := mem_iInter.mp hz
    have p := h z (by simpa [L,R] using m 0)
    have t : Lim (fun n => (b-a)/2^n) 0 := by
      simpa [div_eq_mul_inv,inv_pow] using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num)).const_mul (b-a)
    obtain ⟨n,q⟩ := (t.eventually (gt_mem_nhds p)).exists
    exact (w n).2.2 ⟨_,(exercise_5_5_8_c n (w n).1 m (w n).2.1 q).2⟩
  · intro fine
    apply definition_11_2_2.mpr
    intro ι U c
    obtain ⟨i,_⟩ := mem_iUnion.mp (c.2 (left_mem_Icc.mpr l.le))
    letI : Nonempty ι := ⟨i⟩
    have E (x : ℝ) (hx : x ∈ Icc a b) : ∃ i, ∃ r > 0, Ioo (x-r) (x+r) ⊆ U i := by
      obtain ⟨j,p⟩ := mem_iUnion.mp (c.2 hx)
      exact ⟨j,p325_l12.mp (c.1 j) _ p⟩
    choose! j r hr s using E
    obtain ⟨P,p,g⟩ := fine (fun x => r x/2) (fun x hx => half_pos (hr x hx))
    refine ⟨(P.map fun I => j I.tag).toFinset,fun x hx => ?_⟩
    obtain ⟨I,m,_,d⟩ := lemma_5_5_3 p g hx
    have t := tagIn p m
    exact mem_iUnion.mpr ⟨j I.tag,mem_iUnion.mpr ⟨List.mem_toFinset.mpr
      (List.mem_map.mpr ⟨I,m,rfl⟩),s _ t (strip.mpr (d.trans_lt (half_lt_self (hr _ t))))⟩⟩

abbrev NecessaryCompactConditions := @theorem_11_2_4
abbrev CompactInsideSymmetricInterval := @p333_l03
abbrev PuncturedLineCover := @p333_l25
abbrev ExteriorReciprocalRadius := @p333_l29
abbrev HeineBorel := @theorem_11_2_5
abbrev UncoveredHalf := @p333_l53
abbrev InfinitelyManyUncovered := @p333_l68
abbrev BisectionFitsNeighborhood := @p334_l08
abbrev NeitherConditionRedundant := @p334_l16
abbrev CompactBySubsequences := @theorem_11_2_6
abbrev ExteriorSubsequenceLimits := @p334_l35
abbrev EscapeAllSubsequences := @p334_l40
abbrev DecreasingCompactIntersection := @exercise_11_2_9
abbrev FinePartitionsAndCompactness := @p334_l44

end
end Bartle.RealAnalysis.Chapter11
