import Wilansky.TopologyForAnalysis.Chapter06.Products
import Mathlib.Topology.Baire.Lemmas

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Filter Topology TopologicalSpace Function Chapter06

variable {I : Type*} {A : I → Type*} [∀ i, TopologicalSpace (A i)]
  [∀ i, SecondCountableTopology (A i)] [∀ i, BaireSpace (A i)]

private def pin (S : Set I) (x y : ∀ i, A i) : ∀ i, A i := by
  classical
  exact fun i => if i ∈ S then x i else y i

private theorem pinEmpty (x : ∀ i, A i) : pin ∅ x = id := by
  funext y i
  simp [pin]

private theorem pinContinuous (S : Set I) (x : ∀ i, A i) : Continuous (pin S x) := by
  classical
  apply continuous_pi
  intro i
  by_cases hit : i ∈ S
  · simp only [pin,if_pos hit]; exact continuous_const
  · simp only [pin,if_neg hit]; exact continuous_apply i

section Countable
variable [Countable I] {G : ℕ → Set (∀ i, A i)}

-- For each basic open and each dense open, the values of a single
-- coordinate allowing the two to meet form a dense open in that factor.
private theorem goodValues [DecidableEq I] (opened : ∀ n, IsOpen (G n))
    (dense : ∀ n, Dense (G n)) (i : I) :
    Dense {t : A i | ∀ n, Dense {y : ∀ j, A j | update y i t ∈ G n}} := by
  let B := countableBasis (∀ j, A j)
  haveI : Countable B := (countable_countableBasis _).to_subtype
  let test := fun p : ℕ × ↥B => {t : A i | ∃ y ∈ p.2.val, update y i t ∈ G p.1}
  have openTest (p) : IsOpen (test p) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro t ⟨y,member,hit⟩
    have cont : Continuous (fun v : A i => update y i v) :=
      continuous_const.update i continuous_id
    exact mem_of_superset (cont.continuousAt (x := t) ((opened p.1).mem_nhds hit))
      fun v h => ⟨y,member,h⟩
  have denseTest (p) : Dense (test p) := by
    apply dense_iff_inter_open.mpr
    rintro V openV ⟨t,hit⟩
    obtain ⟨w,member⟩ := nonempty_of_mem_countableBasis p.2.property
    let reset := fun y : ∀ j, A j => update y i (w i)
    have cont : Continuous reset := continuous_id.update i continuous_const
    have openB := (isBasis_countableBasis _).isOpen p.2.property
    have near : (reset ⁻¹' p.2.val ∩ eval i ⁻¹' V).Nonempty :=
      ⟨update w i t,by simpa [reset] using member,by simpa [eval] using hit⟩
    obtain ⟨z,⟨first,second⟩,inside⟩ := dense_iff_inter_open.mp (dense p.1) _
      ((openB.preimage cont).inter (openV.preimage (continuous_apply i))) near
    exact ⟨z i,second,reset z,first,by simpa [reset] using inside⟩
  apply (dense_iInter_of_isOpen openTest denseTest).mono
  intro t valid n
  apply dense_iff_inter_open.mpr
  rintro U openU ⟨y,member⟩
  obtain ⟨V,basic,_,inside⟩ := (isBasis_countableBasis _).exists_subset_of_mem_open member openU
  obtain ⟨z,hit,good⟩ := mem_iInter.mp valid (n,⟨V,basic⟩)
  exact ⟨z,inside hit,good⟩

private theorem goodAssignments (opened : ∀ n, IsOpen (G n)) (dense : ∀ n, Dense (G n))
    (S : Set I) (finite : S.Finite) :
    Dense {x : ∀ i, A i | ∀ n, Dense (pin S x ⁻¹' G n)} := by
  classical
  induction S,finite using Set.Finite.induction_on with
  | empty =>
    apply dense_iff_inter_open.mpr
    rintro U _ ⟨x,member⟩
    exact ⟨x,member,fun n => by rw [pinEmpty]; exact dense n⟩
  | @insert i S fresh _ previous =>
    apply dense_iff_inter_open.mpr
    intro U openU points
    obtain ⟨x,member,good⟩ := dense_iff_inter_open.mp previous U openU points
    have cont : Continuous (fun t : A i => update x i t) := continuous_const.update i continuous_id
    obtain ⟨t,hit,valid⟩ := dense_iff_inter_open.mp
      (goodValues (fun n => (opened n).preimage (pinContinuous S x)) good i) _
      (openU.preimage cont) ⟨x i,by simpa using member⟩
    refine ⟨update x i t,hit,fun n => (valid n).mono ?_⟩
    intro y hy
    have same : pin (insert i S) (update x i t) y = pin S x (update y i t) := by
      funext j
      by_cases eq : j = i
      · subst j; simp [pin,fresh]
      · simp [pin,eq]
    change pin (insert i S) (update x i t) y ∈ G n
    rw [same]
    exact hy

private theorem countableBaire : BaireSpace (∀ i, A i) := by
  classical
  constructor
  intro G opened dense
  apply dense_iff_inter_open.mpr
  rintro U openU ⟨base,member⟩
  let State := {p : Set I × (∀ i, A i) // ∀ n, Dense (pin p.1 p.2 ⁻¹' G n)}
  let applyState := fun p : State => pin p.val.1 p.val.2
  have force (p : State) (V : Set (∀ i, A i)) (openV : IsOpen V)
      (possible : (applyState p ⁻¹' V).Nonempty) :
      ∃ q : State, p.val.1 ⊆ q.val.1 ∧ (∀ i ∈ p.val.1, q.val.2 i = p.val.2 i) ∧
        ∀ y, applyState q y ∈ V := by
    obtain ⟨x,hit⟩ := possible
    obtain ⟨T,sides,around,inside⟩ := isOpen_pi_iff.mp
      (openV.preimage (pinContinuous p.val.1 p.val.2)) x hit
    have openBox : IsOpen ((T : Set I).pi sides) :=
      isOpen_set_pi T.finite_toSet fun i h => (around i h).1
    obtain ⟨w,inBox,good⟩ := dense_iff_inter_open.mp
      (goodAssignments (fun n => (opened n).preimage (pinContinuous p.val.1 p.val.2))
        p.property _ T.finite_toSet) _ openBox ⟨x,fun i h => (around i h).2⟩
    let S := p.val.1 ∪ (T : Set I)
    have same : pin S (applyState p w) = applyState p ∘ pin (T : Set I) w := by
      funext y i
      by_cases fixed : i ∈ p.val.1 <;> simp [S,applyState,pin,fixed]
    have valid (n) : Dense (pin S (applyState p w) ⁻¹' G n) := by
      rw [same]; exact good n
    refine ⟨⟨(S,applyState p w),valid⟩,subset_union_left,fun i h => if_pos h,?_⟩
    intro y
    change pin S (applyState p w) y ∈ V
    rw [same]
    refine inside (show pin (T : Set I) w y ∈ (T : Set I).pi sides from ?_)
    intro i h
    rw [show pin (T : Set I) w y i = w i from if_pos h]
    exact inBox i h
  let empty : State := ⟨(∅,base),fun n => by
    change Dense (pin ∅ base ⁻¹' G n)
    rw [pinEmpty]; exact dense n⟩
  obtain ⟨start,_,_,initial⟩ := force empty U openU ⟨base,by
    change pin ∅ base base ∈ U
    rw [pinEmpty]; exact member⟩
  haveI : Nonempty (∀ i, A i) := ⟨base⟩
  choose nextState extendsSet agrees meets using fun n (p : State) =>
    force p (G n) (opened n) (p.property n).nonempty
  let chain : ℕ → State := Nat.rec start nextState
  have grows : Monotone (fun n => (chain n).val.1) :=
    monotone_nat_of_le_succ fun n => extendsSet n (chain n)
  have fixed (n m : ℕ) (le : n ≤ m) (i : I) (hit : i ∈ (chain n).val.1) :
      (chain m).val.2 i = (chain n).val.2 i := by
    induction m,le using Nat.le_induction with
    | base => rfl
    | succ k earlier ih => exact (agrees k (chain k) i (grows earlier hit)).trans ih
  have stabilize (i : I) : ∃ a : A i, ∀ n, i ∈ (chain n).val.1 → (chain n).val.2 i = a := by
    by_cases appears : ∃ n, i ∈ (chain n).val.1
    · obtain ⟨m,hit⟩ := appears
      exact ⟨(chain m).val.2 i,fun n h => (fixed n _ (le_max_left n m) i h).symm.trans
        (fixed m _ (le_max_right n m) i hit)⟩
    exact ⟨base i,fun n h => (appears ⟨n,h⟩).elim⟩
  choose z stable using stabilize
  have realizes (n) : applyState (chain n) z = z := by
    funext i
    by_cases hit : i ∈ (chain n).val.1
    · exact (show applyState (chain n) z i = (chain n).val.2 i from if_pos hit).trans (stable i n hit)
    · exact if_neg hit
  refine ⟨z,?_,mem_iInter.mpr fun n => ?_⟩
  · rw [← realizes 0]; exact initial z
  · rw [← realizes (n+1)]; exact meets n (chain n) z

end Countable

private def fillOutside (base : ∀ i, A i) (S : Set I) (x : ∀ i : S, A i.val) : ∀ i, A i := by
  classical
  exact fun i => if h : i ∈ S then x ⟨i,h⟩ else base i

private theorem fillContinuous (base : ∀ i, A i) (S : Set I) : Continuous (fillOutside base S) := by
  classical
  apply continuous_pi
  intro i
  by_cases hit : i ∈ S
  · simp only [fillOutside,dif_pos hit]
    exact continuous_apply (A := fun j : S => A j.val) ⟨i,hit⟩
  · simp only [fillOutside,dif_neg hit]; exact continuous_const

-- Add the finitely many changes needed to hit each dense open over
-- each basic test on S. No countability of the full product is assumed.
private theorem enlargeSupport (base : ∀ i, A i) {G : ℕ → Set (∀ i, A i)}
    (opened : ∀ n, IsOpen (G n)) (dense : ∀ n, Dense (G n)) (S : Set I) (few : S.Countable) :
    ∃ T : Set I, T.Countable ∧ S ⊆ T ∧ ∀ n, Dense
      (S.restrict '' {y ∈ G n | ∀ i ∉ T, y i = base i}) := by
  classical
  haveI := few.to_subtype
  let B := countableBasis (∀ i : S, A i.val)
  haveI : Countable B := (countable_countableBasis _).to_subtype
  have sample (p : ℕ × ↥B) : ∃ y ∈ (S.restrict (π := A)) ⁻¹' p.2.val ∩ G p.1,
      {i | y i ≠ base i}.Finite := by
    have openB := (isBasis_countableBasis _).isOpen p.2.property
    have openU := openB.preimage (Pi.continuous_restrict (A := A) S)
    obtain ⟨x,member⟩ := nonempty_of_mem_countableBasis p.2.property
    have recovers : S.restrict (fillOutside base S x) = x := by
      funext i; simp [Set.restrict,fillOutside,i.property]
    refine problem_6_4_109 base (openU.inter (opened p.1))
      (dense_iff_inter_open.mp (dense p.1) _ openU ⟨fillOutside base S x,?_⟩)
    rw [mem_preimage,recovers]
    exact member
  choose y hit finite using sample
  let T := S ∪ ⋃ p, {i | y p i ≠ base i}
  refine ⟨T,few.union (countable_iUnion fun p => (finite p).countable),subset_union_left,?_⟩
  intro n
  apply dense_iff_inter_open.mpr
  rintro U openU ⟨x,member⟩
  obtain ⟨V,basic,_,inside⟩ := (isBasis_countableBasis _).exists_subset_of_mem_open member openU
  let p : ℕ × ↥B := (n,⟨V,basic⟩)
  refine ⟨_,inside (hit p).1,y p,⟨(hit p).2,?_⟩,rfl⟩
  intro i outside
  exact Classical.byContradiction fun ne => outside (.inr (mem_iUnion.mpr ⟨p,ne⟩))

theorem p353_l42 : BaireSpace (∀ i, A i) := by
  classical
  constructor
  intro G opened dense
  apply dense_iff_inter_open.mpr
  rintro U openU ⟨base,member⟩
  let Small := {S : Set I // S.Countable}
  have step (S : Small) : ∃ T : Small, S.val ⊆ T.val ∧ ∀ n, Dense
      (S.val.restrict '' {y ∈ G n | ∀ i ∉ T.val, y i = base i}) := by
    obtain ⟨T,few,larger,tests⟩ := enlargeSupport base opened dense S.val S.property
    exact ⟨⟨T,few⟩,larger,tests⟩
  choose extend larger tests using step
  let chain : ℕ → Small := Nat.rec ⟨∅,countable_empty⟩ (fun _ => extend)
  have grows : Monotone (fun n => (chain n).val) :=
    monotone_nat_of_le_succ fun n => larger (chain n)
  let S := ⋃ n, (chain n).val
  haveI : Countable S := (countable_iUnion fun n => (chain n).property).to_subtype
  haveI : BaireSpace (∀ i : S, A i.val) := countableBaire (A := fun i : S => A i.val)
  have trace (n) : Dense (fillOutside base S ⁻¹' G n) := by
    apply dense_iff_inter_open.mpr
    rintro V openV ⟨x,hx⟩
    obtain ⟨F,sides,around,inside⟩ := isOpen_pi_iff.mp openV x hx
    have eventually : ∀ᶠ k in atTop, ∀ i ∈ (F : Set S), i.val ∈ (chain k).val := by
      apply (eventually_all_finite F.finite_toSet).mpr
      intro i _
      obtain ⟨j,hj⟩ := mem_iUnion.mp i.property
      exact (eventually_ge_atTop j).mono fun k later => grows later hj
    obtain ⟨k,contains⟩ := eventually.exists
    let R := (chain k).val
    let lift := fun w : ∀ i : R, A i.val => S.restrict (fillOutside base R w)
    have cont : Continuous lift := (Pi.continuous_restrict (A := A) S).comp (fillContinuous base R)
    have same (w : ∀ i, A i) (i : S) (hi : i ∈ F) : lift (R.restrict w) i = w i.val := by
      simp [lift,Set.restrict,fillOutside,show i.val ∈ R from contains i hi]
    have possible : (lift ⁻¹' (F : Set S).pi sides).Nonempty := by
      refine ⟨R.restrict (fillOutside base S x),fun i hi => ?_⟩
      rw [same _ i hi]
      simpa [fillOutside,i.property] using (around i hi).2
    have openBox : IsOpen ((F : Set S).pi sides) :=
      isOpen_set_pi F.finite_toSet fun i hi => (around i hi).1
    obtain ⟨_,inBox,y,⟨memberG,supported⟩,rfl⟩ := dense_iff_inter_open.mp (tests (chain k) n) _
      (openBox.preimage cont) possible
    have recovers : fillOutside base S (S.restrict y) = y := by
      funext i
      by_cases h : i ∈ S
      · simp [fillOutside,h,Set.restrict]
      · exact (show fillOutside base S (S.restrict y) i = base i from dif_neg h).trans
          (supported i (fun hit => h (mem_iUnion.mpr ⟨k+1,hit⟩))).symm
    refine ⟨S.restrict y,inside (fun i hi => ?_),by rw [mem_preimage,recovers]; exact memberG⟩
    have hit : lift (R.restrict y) i ∈ sides i := inBox i hi
    rw [same _ i hi] at hit
    exact hit
  have recover : fillOutside base S (S.restrict base) = base := by
    funext i; simp [fillOutside,Set.restrict]
  obtain ⟨z,hit,all⟩ := dense_iff_inter_open.mp
    (dense_iInter_of_isOpen_nat (fun n => (opened n).preimage (fillContinuous base S)) trace) _
    (openU.preimage (fillContinuous base S))
    ⟨S.restrict base,by rw [mem_preimage,recover]; exact member⟩
  exact ⟨fillOutside base S z,hit,mem_iInter.mpr fun n => mem_iInter.mp all n⟩
abbrev SecondCountableBaireProduct := @p353_l42

end Wilansky.TopologyForAnalysis.Appendix
