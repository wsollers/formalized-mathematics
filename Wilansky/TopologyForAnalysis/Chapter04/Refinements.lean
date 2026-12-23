import Wilansky.TopologyForAnalysis.Chapter04.UniqueSequences
import Mathlib.SetTheory.Cardinal.Order

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter04
open Set Filter Topology TopologicalSpace Chapter02 Chapter03
variable {X : Type*} [topology : TopologicalSpace X]

def splitTopology (A : Set X) : TopologicalSpace X :=
  coinduced (Subtype.val : A → X) inferInstance ⊔
    coinduced (Subtype.val : ↥(Aᶜ) → X) inferInstance

theorem problem_4_1_124_hint (A : Set X) (notOpen : ¬ IsOpen A) :
    splitTopology A < topology ∧
    @RelativeTopology X (splitTopology A) A = RelativeTopology A ∧
    @RelativeTopology X (splitTopology A) Aᶜ = RelativeTopology Aᶜ := by
  have finer : splitTopology A ≤ topology := fun _ opened =>
    ⟨opened.preimage continuous_subtype_val,opened.preimage continuous_subtype_val⟩
  have opened : IsOpen[splitTopology A] A := by
    refine ⟨?_,?_⟩
    · change IsOpen ((Subtype.val : A → X) ⁻¹' A)
      rw [show (Subtype.val : A → X) ⁻¹' A = univ from eq_univ_of_forall fun p => p.property]
      exact isOpen_univ
    · change IsOpen ((Subtype.val : ↥(Aᶜ) → X) ⁻¹' A)
      rw [show (Subtype.val : ↥(Aᶜ) → X) ⁻¹' A = ∅ from
        eq_empty_iff_forall_notMem.2 fun p => p.property]
      exact isOpen_empty
  have same (S : Set X) (pullback : ∀ U, IsOpen[splitTopology A] U →
      IsOpen ((Subtype.val : S → X) ⁻¹' U)) :
      @RelativeTopology X (splitTopology A) S = RelativeTopology S := by
    apply TopologicalSpace.ext_iff.2
    intro V
    constructor
    · intro relative
      obtain ⟨U,openU,rfl⟩ := (@problem_3_2_7 X (splitTopology A) S V).1 relative
      exact pullback U openU
    · intro relative
      obtain ⟨U,openU,rfl⟩ := (problem_3_2_7 V).1 relative
      exact (@problem_3_2_7 X (splitTopology A) S _).2 ⟨U,finer _ openU,rfl⟩
  exact ⟨lt_of_le_not_ge finer fun reverse => notOpen (reverse _ opened),
    same A (fun _ h => h.1),same Aᶜ (fun _ h => h.2)⟩
abbrev SplittingComplementaryPieces := @problem_4_1_124_hint

theorem problem_4_1_124 : ∃ t : TopologicalSpace ℝ, @T2Space ℝ t ∧
    t ≠ NaturalRealTopology ∧
    @RelativeTopology ℝ t {0} = @RelativeTopology ℝ NaturalRealTopology {0} ∧
    @RelativeTopology ℝ t {0}ᶜ = @RelativeTopology ℝ NaturalRealTopology {0}ᶜ := by
  obtain ⟨strict,same⟩ := problem_4_1_124_hint _ (not_isOpen_singleton (0 : ℝ))
  exact ⟨_,t2Space_antitone strict.le inferInstance,strict.ne,same⟩
abbrev TwoHausdorffGluings := problem_4_1_124

def closedTail (sequence : ℕ → X) (x : X) :=
  ∀ N ∈ 𝓝 x, IsClosed N → ∀ᶠ n in atTop, sequence n ∈ N

theorem problem_4_1_201 [T2Space X] {sequence : ℕ → X} {x : X}
    (converges : ∃ y, Tendsto sequence atTop (𝓝 y)) (tail : closedTail sequence x) :
    Tendsto sequence atTop (𝓝 x) := by
  obtain ⟨y,limit⟩ := converges
  by_cases equal : x = y
  · exact equal.symm ▸ limit
  obtain ⟨U,V,left,right,first,second,apart⟩ := t2_separation equal
  have near : Vᶜ ∈ 𝓝 x := mem_of_superset (left.mem_nhds first) fun _ member =>
    disjoint_left.1 apart member
  obtain ⟨n,outside,inside⟩ := ((tail _ near right.isClosed_compl).and
    (limit.eventually (eventually_mem_set.mpr (right.mem_nhds second)))).exists
  exact (outside inside).elim
abbrev ClosedNeighborhoodsIdentifyExistingLimit := @problem_4_1_201

theorem problem_4_1_202_b [RegularSpace X] {sequence : ℕ → X} {x : X}
    (tail : closedTail sequence x) : Tendsto sequence atTop (𝓝 x) := by
  intro N near
  obtain ⟨V,around,closed,inside⟩ := exists_mem_nhds_isClosed_subset near
  exact (tail V around closed).mono fun _ member => inside member
abbrev ClosedNeighborhoodsDetectRegularLimits := @problem_4_1_202_b

def rationals : Set ℝ := range ((↑) : ℚ → ℝ)
theorem zeroRational : (0 : ℝ) ∈ rationals := ⟨0,by simp⟩
open Classical in
def rationalRefinement : TopologicalSpace ℝ where
  IsOpen U := ∀ x ∈ U, U ∈ 𝓝[if x ∈ rationals then rationals else univ] x
  isOpen_univ _ _ := univ_mem
  isOpen_inter _ _ left right x member := inter_mem (left x member.1) (right x member.2)
  isOpen_sUnion _ opened x member := by
    obtain ⟨U,belongs,inside⟩ := member
    exact mem_of_superset (opened _ belongs x inside) (subset_sUnion_of_mem belongs)

theorem rationalFiner : rationalRefinement ≤ (inferInstance : TopologicalSpace ℝ) :=
  fun _ opened _ inside => mem_nhdsWithin_of_mem_nhds (opened.mem_nhds inside)
theorem rationalOpen : IsOpen[rationalRefinement] rationals := by
  classical
  intro x member
  rw [if_pos member]
  exact self_mem_nhdsWithin

theorem oldNearClosed {A : Set ℝ} (closed : IsClosed[rationalRefinement] A)
    (near : A ∈ @nhds ℝ rationalRefinement 0) : A ∈ 𝓝 (0 : ℝ) := by
  classical
  obtain ⟨U,inside,opened,member⟩ := (@mem_nhds_iff ℝ rationalRefinement _ _).1 near
  have traced := opened 0 member
  rw [if_pos zeroRational] at traced
  obtain ⟨V,openV,contains,smaller⟩ := mem_nhdsWithin.1 traced
  apply mem_of_superset (openV.mem_nhds contains)
  intro x belongs
  by_cases rational : x ∈ rationals
  · exact inside (smaller ⟨belongs,rational⟩)
  by_contra outside
  have around := closed.isOpen_compl x outside
  rw [if_neg rational,nhdsWithin_univ] at around
  have dense : Dense rationals := Rat.denseRange_cast
  obtain ⟨z,⟨inV,absent⟩,inQ⟩ := mem_closure_iff_nhds.1 (dense x) _
    (inter_mem (openV.mem_nhds belongs) around)
  exact absent (inside (smaller ⟨inV,inQ⟩))

theorem problem_4_1_202_a : @T2Space ℝ rationalRefinement ∧ ∃ sequence : ℕ → ℝ,
    @closedTail ℝ rationalRefinement sequence 0 ∧
    ¬ Tendsto sequence atTop (@nhds ℝ rationalRefinement 0) := by
  obtain ⟨sequence,inside,limit⟩ := mem_closure_iff_seq_limit.1 (dense_irrational (0 : ℝ))
  refine ⟨t2Space_antitone rationalFiner inferInstance,sequence,
    fun _ near closed => limit.eventually (eventually_mem_set.mpr (oldNearClosed closed near)),?_⟩
  intro refined
  have near : rationals ∈ @nhds ℝ rationalRefinement 0 := by
    letI := rationalRefinement
    exact rationalOpen.mem_nhds zeroRational
  obtain ⟨n,rational⟩ := (refined.eventually (eventually_mem_set.mpr near)).exists
  exact inside n rational
abbrev ClosedTailWithoutLimit := problem_4_1_202_a

theorem problem_4_1_205_a : rationalRefinement < (inferInstance : TopologicalSpace ℝ) ∧
    T3Space ℝ ∧ ¬ @T3Space ℝ rationalRefinement := by
  have failure : ¬ @T3Space ℝ rationalRefinement := by
    letI := rationalRefinement
    intro regular
    obtain ⟨sequence,tail,notLimit⟩ := problem_4_1_202_a.2
    exact notLimit (problem_4_1_202_b tail)
  exact ⟨lt_of_le_of_ne rationalFiner (fun equal => failure (equal.symm ▸ (inferInstanceAs (T3Space ℝ)))),
    inferInstance,failure⟩
abbrev HausdorffRefinementLosesTThree := problem_4_1_205_a
theorem problem_4_1_205_b : T4Space ℝ ∧ ¬ @T4Space ℝ rationalRefinement :=
  ⟨inferInstance,fun normal =>
    problem_4_1_205_a.2.2 (@T4Space.t3Space ℝ rationalRefinement normal)⟩
abbrev SameRefinementLosesTFour := problem_4_1_205_b

open Cardinal in
theorem problem_4_1_204 [T2Space X] {D : Set X} (dense : Dense D) :
    #X ≤ 2 ^ ((2 : Cardinal) ^ #D) := by
  let code (x : X) : Set (Set D) := {A | x ∈ closure (Subtype.val '' A)}
  have injective : Function.Injective code := by
    intro x y equal
    by_contra different
    obtain ⟨U,V,left,right,first,second,apart⟩ := t2_separation different
    let trace := (Subtype.val : D → X) ⁻¹' U
    have contains : trace ∈ code x := by
      apply mem_closure_iff_nhds.2
      intro N near
      obtain ⟨z,⟨inside,member⟩,belongs⟩ := mem_closure_iff_nhds.1 (dense x) _
        (inter_mem near (left.mem_nhds first))
      exact ⟨z,inside,⟨z,belongs⟩,member,rfl⟩
    rw [equal] at contains
    obtain ⟨_,member,point,inside,rfl⟩ := mem_closure_iff_nhds.1 contains V (right.mem_nhds second)
    exact disjoint_left.1 apart inside member
  simpa only [Cardinal.mk_set] using Cardinal.mk_le_of_injective injective
abbrev HausdorffDenseCardinalBound := @problem_4_1_204

end Wilansky.TopologyForAnalysis.Chapter04
