import Kinsey.TopologyOfSurfaces.Chapter04.Triangles

namespace Kinsey.TopologyOfSurfaces.Chapter04
open Set
noncomputable section

variable {I V X : Type*} [DecidableEq V] [TopologicalSpace X] (T : Triangulation I V X)

def bary (i : I) : Face (T.labels i) := by
  refine ⟨fun _ => (1 : ℝ) / 3,fun _ => by norm_num,?_⟩
  simp [Finset.sum_const,nsmul_eq_mul,T.three]
  <;> norm_num

def center (i : I) := T.chart i (bary T i)

lemma center_owner {i j : I} (p : Face (T.labels j)) (h : center T i = T.chart j p) :
    i = j := by
  have he := (T.fibers i j _ _).mp h
  apply T.unique
  apply Finset.eq_of_subset_of_card_le _ (by rw [T.three,T.three])
  intro v hv
  by_contra hn
  have := congrFun he v
  norm_num [weight,hv,hn,bary] at this

/-- A subfamily of the centers has closed preimage in each triangle.
This uses the weak topology, without assuming local finiteness. -/
lemma centers_closed (S : Set I) : IsClosed (center T '' S) := by
  refine T.finalTopology _ (fun i => ?_)
  have one (p : Face (T.labels i)) (hp : p ∈ T.chart i ⁻¹' (center T '' S)) :
      p = bary T i := by
    obtain ⟨j,_,hj⟩ := hp
    obtain rfl := center_owner T p hj
    exact weight_ext ((T.fibers _ _ _ _).mp hj.symm)
  have hs : (T.chart i ⁻¹' (center T '' S)).Subsingleton :=
    fun p hp q hq => (one p hp).trans (one q hq).symm
  exact hs.finite.isClosed

include T in
theorem theorem_4_12 : CompactSpace X ↔ Finite I := by
  classical
  constructor
  · intro h
    letI : CompactSpace X := h
    let U (i : I) := (center T '' {j | j ≠ i})ᶜ
    have cover : range (center T) ⊆ ⋃ i, U i := by
      rintro _ ⟨i,rfl⟩
      refine mem_iUnion.mpr ⟨i,?_⟩
      rintro ⟨j,hj,he⟩
      exact hj (center_owner T (bary T i) he)
    have hk : IsCompact (range (center T)) := by
      rw [← image_univ]
      exact (centers_closed T univ).isCompact
    obtain ⟨s,hs⟩ := hk.elim_finite_subcover U
      (fun i => (centers_closed T _).isOpen_compl) cover
    apply finite_univ_iff.mp
    refine s.finite_toSet.subset fun i _ => ?_
    obtain ⟨j,hj,hu⟩ := mem_iUnion₂.mp (hs (mem_range_self i))
    have : i = j := by
      by_contra hn
      exact hu ⟨i,hn,rfl⟩
    exact this.symm ▸ hj
  · intro h
    letI : Finite I := h
    constructor
    rw [← T.cover]
    exact isCompact_iUnion fun i => isCompact_range (T.continuous i)
abbrev CompactExactlyWhenFinitelyManyTriangles := @theorem_4_12

theorem p083_l06 {X : Type*} [TopologicalSpace X]
    (existsT : TriangulableAllowingInfiniteFamilies X) :
    CompactSpace X ↔ ∀ (I V : Type) [DecidableEq V], Triangulation I V X → Finite I := by
  constructor
  · exact fun h _ _ _ T => (theorem_4_12 T).mp h
  · rintro h
    obtain ⟨I,V,d,_,⟨T⟩⟩ := existsT
    letI := d
    exact (theorem_4_12 T).mpr (h I V T)
abbrev AllTriangulationsGivenExistence := @p083_l06

theorem p084_l02 : ¬ IsClosed (Metric.ball (0 : ℂ) 1 \ {0}) ∧
    ¬ IsCompact (Metric.ball (0 : ℂ) 1 \ {0}) := by
  have h : ¬ IsClosed (Metric.ball (0 : ℂ) 1 \ {0}) := by
    intro hc
    have h₀ : (0 : ℂ) ∈ closure (Metric.ball (0 : ℂ) 1 \ {0}) := by
      refine Metric.mem_closure_iff.mpr fun ε hε => ?_
      let t := min ε 1 / 2
      have ht : 0 < t := by unfold t; positivity
      have ht₁ : t < 1 := by unfold t; linarith [min_le_right ε (1 : ℝ)]
      have htε : t < ε := by unfold t; linarith [min_le_left ε (1 : ℝ)]
      refine ⟨(t : ℂ),⟨?_,?_⟩,?_⟩
      · simpa [Metric.mem_ball,Complex.norm_real,Real.norm_of_nonneg ht.le] using ht₁
      · exact Complex.ofReal_ne_zero.mpr ht.ne'
      · simpa [dist_comm,Complex.norm_real,Real.norm_of_nonneg ht.le] using htε
    rw [hc.closure_eq] at h₀
    exact h₀.2 rfl
  exact ⟨h,fun hk => h hk.isClosed⟩
abbrev PuncturedOpenDiscNoncompact := p084_l02

end
end Kinsey.TopologyOfSurfaces.Chapter04
