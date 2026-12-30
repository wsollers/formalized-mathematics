import Wilansky.TopologyForAnalysis.Chapter07.JointLimits
import Wilansky.TopologyForAnalysis.Chapter07.SequentialProducts
import Wilansky.TopologyForAnalysis.Chapter05.LocalCompactness
import Wilansky.TopologyForAnalysis.Chapter10.Finiteness
import Mathlib.Topology.Homeomorph.Lemmas

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter07
open Set Filter Topology Function Chapter04 Chapter05 Chapter08 JointLimits
universe u

namespace JointLimits
variable {I : Type} (label : I ↪ ℕ) (index : ℕ → I) (c : B → ℕ)

-- Over a finite tag omit just the corresponding colour of the remainder.
-- The full fibre at infinity takes care of sequences of escaping tags.
def Strips := {p : OnePoint ℕ × B |
  p.1 = ↑(label (index (c p.2))) → p.2 ∈ range eta}

private theorem openTag (n : ℕ) : IsOpen ({↑n} : Set (OnePoint ℕ)) := by
  simpa only [image_singleton] using
    (OnePoint.isOpen_image_coe.mpr (isOpen_discrete ({n} : Set ℕ)))

private theorem smallPower (onto : Surjective index) (joint : Joint.{u} c)
    (J : Type u) [Fintype J] (small : ¬ Nonempty (I ↪ J)) :
    CountablyCompactSpace (J → ↥(Strips label index c)) := by
  apply theorem_7_1_2_ii.mpr
  intro u
  haveI : Countable (OnePoint ℕ) := inferInstanceAs (Countable (Option ℕ))
  haveI := problem_5_4_202 (X := OnePoint ℕ)
  haveI : SeqCompactSpace (J → OnePoint ℕ) := theorem_7_4_2 (spaces := fun _ : J => OnePoint ℕ)
  obtain ⟨t,a,grows,limit⟩ := SeqCompactSpace.tendsto_subseq
    (fun n j => (u n j).val.1)
  have unused : ∃ i : I, ∀ j, t j ≠ ↑(label i) := by
    by_contra! all
    choose f hf using all
    exact small ⟨⟨f,fun i j same => label.injective (OnePoint.coe_injective
      ((hf i).symm.trans ((congrArg t same).trans (hf j))))⟩⟩
  obtain ⟨i,missing⟩ := unused
  obtain ⟨k,rfl⟩ := onto i
  obtain ⟨F,v,proper,late,converges,colour⟩ := joint k J (fun n j => (u (a n) j).val.2)
  have tags (j : J) : Tendsto (fun n => (u (a n) j).val.1) F (𝓝 (t j)) :=
    (tendsto_pi_nhds.mp limit j).mono_left late
  have allowed (j : J) : (t j,v j) ∈ Strips label index c := by
    intro same
    change t j = ↑(label (index (c (v j)))) at same
    rcases colour j with fixed | painted
    · have near : {↑(label (index (c (v j))))} ∈ 𝓝 (t j) := (openTag _).mem_nhds same
      obtain ⟨n,value,tag⟩ := (fixed.and ((tags j).eventually (eventually_mem_set.mpr near))).exists
      have equal : (u (a n) j).val.2 = v j := value
      rw [← equal]
      apply (u (a n) j).property
      rw [equal]
      exact tag
    · rw [painted] at same
      exact (missing j same).elim
  let y : J → ↥(Strips label index c) := fun j => ⟨(t j,v j),allowed j⟩
  have tends : Tendsto (u ∘ a) F (𝓝 y) := tendsto_pi_nhds.mpr fun j =>
    tendsto_subtype_rng.mpr ((tags j).prodMk_nhds (tendsto_pi_nhds.mp converges j))
  exact ⟨y,MapClusterPt.of_comp (grows.tendsto_atTop.mono_left late) tends.mapClusterPt⟩

-- The nth cylinder fixes the first n+1 listed tags and gives them all
-- the same isolated natural value. No point meets arbitrarily late cylinders
-- in every neighbourhood: it would have to use one common remainder point.
private theorem fullPower (onto : Surjective index) :
    ¬ Pseudocompact (I → ↥(Strips label index c)) := by
  let X := ↥(Strips label index c)
  let tag (i : I) (x : I → X) := (x i).val.1
  let val (i : I) (x : I → X) := (x i).val.2
  have left (i : I) : Continuous (tag i) :=
    (continuous_subtype_val.comp (continuous_apply i)).fst
  have right (i : I) : Continuous (val i) :=
    (continuous_subtype_val.comp (continuous_apply i)).snd
  let U := fun n : ℕ => ⋂ m ∈ Finset.range (n+1),
    (tag (index m) ⁻¹' {↑(label (index m))}) ∩ (val (index m) ⁻¹' {eta n})
  have opened (n : ℕ) : IsOpen (U n) := isOpen_biInter_finset fun m _ =>
    ((openTag _).preimage (left _)).inter ((problem_8_3_107 n).preimage (right _))
  have inhabited (n : ℕ) : (U n).Nonempty :=
    ⟨fun i => ⟨(↑(label i),eta n),fun _ => mem_range_self n⟩,
      mem_iInter₂.mpr fun _ _ => ⟨rfl,rfl⟩⟩
  have entry {x : I → X} {m n : ℕ} (h : x ∈ U n) (le : m ≤ n) :
      tag (index m) x = ↑(label (index m)) ∧ val (index m) x = eta n :=
    mem_iInter₂.mp h m (Finset.mem_range.mpr (Nat.lt_succ_of_le le))
  intro bounded
  refine Chapter10.finiteOpenSequence bounded (U := U) ?_ opened inhabited
  intro x
  by_contra failure
  have meets (V : Set (I → X)) (near : V ∈ 𝓝 x) (N : ℕ) :
      ∃ n ≥ N, ∃ y ∈ U n, y ∈ V := by
    by_contra! none
    refine failure ⟨V,near,(finite_lt_nat N).subset ?_⟩
    rintro n ⟨y,inside,hit⟩
    exact lt_of_not_ge fun later => none n later y inside hit
  let z := val (index 0) x
  have fixed (i : I) : tag i x = ↑(label i) ∧ val i x = z := by
    obtain ⟨m,rfl⟩ := onto i
    let K := {y | tag (index m) y = ↑(label (index m))} ∩
      {y | val (index m) y = val (index 0) y}
    have closed : IsClosed K := (isClosed_eq (left (index m)) continuous_const).inter
      (isClosed_eq (right (index m)) (right (index 0)))
    change x ∈ K
    apply closed.closure_subset
    apply mem_closure_iff_nhds.mpr
    intro V near
    obtain ⟨n,late,y,inside,hit⟩ := meets V near m
    exact ⟨y,hit,(entry inside late).1,(entry inside late).2.trans
      (entry inside (Nat.zero_le n)).2.symm⟩
  have old : z ∈ range eta := by
    let i := index (c z)
    rw [← (fixed i).2]
    apply (x i).property
    change tag i x = ↑(label (index (c (val i x))))
    rw [(fixed i).2]
    exact (fixed i).1
  obtain ⟨m,equal⟩ := old
  obtain ⟨n,late,y,inside,hit⟩ := meets _
    (((problem_8_3_107 m).preimage (right (index 0))).mem_nhds
      (show val (index 0) x = eta m from equal.symm)) (m+1)
  exact (Nat.ne_of_lt late) (etaEmbedding.injective
    ((show val (index 0) y = eta m from hit).symm.trans (entry inside (Nat.zero_le n)).2))

theorem threshold (I : Type) [Countable I] [Nonempty I] :
    ∃ (X : Type) (_ : TopologicalSpace X), T35Space X ∧ Nonempty X ∧
      (∀ J : Type u, CountablyCompactSpace (J → X) ↔ ¬ Nonempty (I ↪ J)) ∧
      ¬ Pseudocompact (I → X) := by
  classical
  obtain ⟨label⟩ := nonempty_embedding_nat I
  obtain ⟨index,onto⟩ := exists_surjective_nat I
  obtain ⟨c,joint⟩ := colouring.{u}
  let X := ↥(Strips label index c)
  haveI : Nonempty X := ⟨⟨(↑(label (index 0)),eta 0),fun _ => mem_range_self 0⟩⟩
  have fails := fullPower label index c onto
  refine ⟨X,inferInstance,inferInstance,inferInstance,fun J => ⟨?_,?_⟩,fails⟩
  · rintro compact ⟨e⟩
    let restrict : (J → X) → I → X := fun x => x ∘ e
    have regular : Continuous restrict := continuous_pi fun i => continuous_apply (e i)
    exact fails (problem_4_2_104 problem_7_1_114 regular e.injective.surjective_comp_right)
  · intro small
    haveI : Finite J := by
      by_contra! infinite
      exact small ⟨label.trans (Infinite.natEmbedding J)⟩
    letI := Fintype.ofFinite J
    exact smallPower label index c onto joint J small

end JointLimits

theorem p155_l09 (n : ℕ) (positive : 0 < n) :
    ∃ (X : Type) (_ : TopologicalSpace X), T35Space X ∧
      ∀ J : Type u, CountablyCompactSpace (J → X) ↔ ¬ Nonempty (Fin n ↪ J) := by
  haveI : Nonempty (Fin n) := ⟨⟨0,positive⟩⟩
  obtain ⟨X,t,separated,_,powers,_⟩ := threshold.{u} (Fin n)
  exact ⟨X,t,separated,powers⟩
abbrev FinitePowerThreshold := p155_l09

theorem p155_l09_infinite :
    ∃ (X : Type) (_ : TopologicalSpace X), T35Space X ∧
      ∀ J : Type u, CountablyCompactSpace (J → X) ↔ Finite J := by
  obtain ⟨X,t,separated,_,powers,_⟩ := threshold.{u} ℕ
  refine ⟨X,t,separated,fun J => (powers J).trans ⟨?_,?_⟩⟩
  · intro small
    by_contra! infinite
    exact small ⟨Infinite.natEmbedding J⟩
  · rintro finite ⟨f⟩
    exact not_injective_infinite_finite f f.injective
abbrev ExactlyFinitePowersCountablyCompact := p155_l09_infinite

theorem squareWitness :
    ∃ (X : Type) (_ : TopologicalSpace X), T35Space X ∧ CountablyCompactSpace X ∧
      ¬ Pseudocompact (X × X) := by
  obtain ⟨X,t,separated,_,powers,fails⟩ := threshold.{0} (Fin 2)
  have compact := (powers (Fin 1)).mpr (by
    rintro ⟨f⟩; exact (by decide : ¬ Fintype.card (Fin 2) ≤ Fintype.card (Fin 1))
      (Fintype.card_le_of_embedding f))
  let e := Homeomorph.funUnique (Fin 1) X
  have image := (isCountablyCompact_univ_iff.mpr compact).image e.continuous
  rw [image_univ,e.surjective.range_eq] at image
  let pair : (Fin 2 → X) ≃ₜ X × X := Homeomorph.finTwoArrow
  exact ⟨X,t,separated,isCountablyCompact_univ_iff.mp image,fun bounded =>
    fails (problem_4_2_104 bounded pair.symm.continuous pair.symm.surjective)⟩

theorem p154_l12 :
    ∃ (X : Type) (_ : TopologicalSpace X), CountablyCompactSpace X ∧
      ¬ CountablyCompactSpace (X × X) := by
  obtain ⟨X,t,_,compact,fails⟩ := squareWitness
  exact ⟨X,t,compact,fun square => fails (@problem_7_1_114 (X × X) _ square)⟩
abbrev CountableCompactnessFailsForTwoFactors := p154_l12

end Wilansky.TopologyForAnalysis.Chapter07
