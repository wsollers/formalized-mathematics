import Wilansky.TopologyForAnalysis.Chapter06.Products
import Wilansky.TopologyForAnalysis.Chapter10.Summable
import Wilansky.TopologyForAnalysis.Chapter12.VectorSpaces
import Mathlib.Data.Set.Pairwise.Lattice
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Order.Zorn

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter14
open Set Topology TopologicalSpace Chapter06 Chapter12

-- Each other prescription conflicts with a fixed one somewhere on its
-- finite support. Fix the coordinate and its rational value, then erase it.
private theorem incompatiblePrescriptions {A I : Type*} (q : A → I → ℚ)
    (n : ℕ) (S : Set A) (F : A → Finset I) (bound : ∀ a ∈ S, (F a).card ≤ n)
    (unique : ∀ a ∈ S, ∀ b ∈ S, (∀ i ∈ F a, i ∈ F b → q a i = q b i) → a = b) :
    S.Countable := by
  classical
  induction n generalizing S F with
  | zero =>
    apply Set.Subsingleton.countable
    intro a ha b hb
    apply unique a ha b hb
    rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (bound a ha))]
    simp
  | succ n ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨a,ha⟩
    · exact countable_empty
    let part (i : I) (r : ℚ) := {b ∈ S | i ∈ F b ∧ q b i = r}
    have few (i : I) (r : ℚ) : (part i r).Countable := by
      apply ih (part i r) (fun b => (F b).erase i)
      · intro b hb
        exact Nat.le_of_lt_succ ((Finset.card_erase_lt_of_mem hb.2.1).trans_le (bound b hb.1))
      intro b hb c hc agree
      apply unique b hb.1 c hc.1
      intro j bj cj
      by_cases same : j = i
      · subst j
        exact hb.2.2.trans hc.2.2.symm
      exact agree j (Finset.mem_erase.mpr ⟨same,bj⟩) (Finset.mem_erase.mpr ⟨same,cj⟩)
    apply (((F a).finite_toSet.countable.biUnion fun i _ =>
      countable_iUnion (few i)).insert a).mono
    intro b hb
    apply mem_insert_iff.mpr
    apply or_iff_not_imp_right.mpr
    intro outside
    exact (unique a ha b hb fun i ia ib =>
      (outside (mem_iUnion₂.mpr ⟨i,ia,mem_iUnion.mpr ⟨q b i,hb,ib,rfl⟩⟩)).elim).symm

private theorem disjointRealBoxes {A I : Type*} (U : A → Set (I → ℝ))
    (opened : ∀ a, IsOpen (U a)) (inhabited : ∀ a, (U a).Nonempty)
    (apart : Pairwise (fun a b => Disjoint (U a) (U b))) : Countable A := by
  classical
  have rational : DenseRange (fun q : I → ℚ => fun i => (q i : ℝ)) :=
    DenseRange.piMap (X := fun _ : I => ℚ) (Y := fun _ : I => ℝ)
      (f := fun _ => ((↑) : ℚ → ℝ)) (fun _ => Rat.denseRange_cast)
  choose q hit using fun a => rational.exists_mem_open (opened a) (inhabited a)
  choose support finite inside using fun a => p119_l36 ((opened a).mem_nhds (hit a))
  let F := fun a => (finite a).toFinset
  have few (n : ℕ) : {a | (F a).card ≤ n}.Countable := by
    apply incompatiblePrescriptions q n {a | (F a).card ≤ n} F (fun _ h => h)
    intro a _ b _ agree
    by_contra different
    let z := fun i => if i ∈ support a then (q a i : ℝ) else (q b i : ℝ)
    refine disjoint_left.mp (apart different) (inside a z fun i h => if_pos h) (inside b z ?_)
    intro i ib
    by_cases ia : i ∈ support a
    · have eq := agree i ((finite a).mem_toFinset.mpr ia) ((finite b).mem_toFinset.mpr ib)
      simp [z,ia,eq]
    exact if_neg ia
  apply countable_univ_iff.mp
  exact (countable_iUnion few).mono fun a _ => mem_iUnion.mpr ⟨(F a).card,Nat.le_refl _⟩

-- Take a maximal disjoint family of cylinders inside U. Replacing all
-- coordinates outside their combined support preserves each cylinder.
private theorem controllingCoordinates {I : Type*} {U V : Set (I → ℝ)}
    (openU : IsOpen U) (openV : IsOpen V) (apart : Disjoint U V) :
    ∃ S : Set I, S.Countable ∧ ∀ x ∈ U, ∀ y ∈ V, (∀ i ∈ S, x i = y i) → False := by
  classical
  let Box := {p : Finset I × Set (I → ℝ) // IsOpen p.2 ∧ p.2.Nonempty ∧ p.2 ⊆ U ∧
    ∀ x ∈ p.2, ∀ y : I → ℝ, (∀ i ∈ p.1, y i = x i) → y ∈ p.2}
  let patch (p : Box) := p.val.2
  obtain ⟨D,separate,maximal⟩ := zorn_subset {D : Set Box | D.PairwiseDisjoint patch}
    (fun family valid chain => ⟨⋃₀ family,(pairwiseDisjoint_sUnion chain.directedOn).mpr valid,
      fun _ => subset_sUnion_of_mem⟩)
  haveI : Countable D := disjointRealBoxes (fun p : D => patch p)
    (fun p => p.val.property.1) (fun p => p.val.property.2.1)
    (fun a b different => separate a.property b.property (fun h => different (Subtype.ext h)))
  let S := ⋃ p : D, (p.val.val.1 : Set I)
  refine ⟨S,countable_iUnion fun p : D => p.val.val.1.finite_toSet.countable,?_⟩
  intro x hx y hy agree
  let resetOutside := fun z : I → ℝ => fun i => if i ∈ S then z i else y i
  have continuous : Continuous resetOutside := by
    apply continuous_pi
    intro i
    by_cases hi : i ∈ S
    · simpa only [resetOutside,if_pos hi] using (continuous_apply (A := fun _ : I => ℝ) i)
    simpa only [resetOutside,if_neg hi] using (continuous_const (X := I → ℝ) (y := y i))
  have equal : resetOutside x = y := by
    funext i
    by_cases hi : i ∈ S
    · exact (if_pos hi).trans (agree i hi)
    exact if_neg hi
  obtain ⟨F,sides,around,inside⟩ := isOpen_pi_iff.mp (openU.inter (openV.preimage continuous))
    x ⟨hx,show resetOutside x ∈ V by rw [equal]; exact hy⟩
  let W := (F : Set I).pi sides
  have hit : x ∈ W := fun i hi => (around i hi).2
  have stable : ∀ z ∈ W, ∀ w : I → ℝ, (∀ i ∈ F, w i = z i) → w ∈ W := by
    intro z hz w same i hi
    rw [same i hi]
    exact hz i hi
  let p : Box := ⟨(F,W),isOpen_set_pi F.finite_toSet (fun i hi => (around i hi).1),
    ⟨x,hit⟩,fun _ h => (inside h).1,stable⟩
  have avoids (b : Box) (hb : b ∈ D) : Disjoint (patch p) (patch b) := by
    apply disjoint_left.mpr
    intro z hz zb
    have stays : resetOutside z ∈ patch b := b.property.2.2.2 z zb (resetOutside z) fun i hi =>
      if_pos (show i ∈ S from mem_iUnion.mpr ⟨⟨b,hb⟩,hi⟩)
    exact disjoint_left.mp apart (b.property.2.2.1 stays) (inside hz).2
  have larger : (insert p D).PairwiseDisjoint patch :=
    pairwiseDisjoint_insert.mpr ⟨separate,fun b hb _ => avoids b hb⟩
  have chosen : p ∈ D := maximal larger (subset_insert _ _) (mem_insert _ _)
  exact disjoint_left.mp (avoids p chosen) hit hit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

-- On a finite span of tests every algebraic functional is evaluation:
-- the transpose of the inclusion into the algebraic dual is onto.
private theorem denseEvaluations {I : Type*} (basis : Module.Basis I ℝ (ContinuousRealDual E)) :
    DenseRange (fun x : E => fun i => basis i x) := by
  intro u
  apply mem_closure_iff_nhds.mpr
  intro U near
  obtain ⟨F,finite,inside⟩ := p119_l36 near
  let S := Submodule.span ℝ (basis '' F)
  haveI : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (finite.image basis)
  let pairing : S →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
    { toFun := fun g => g.val.toLinearMap
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have faithful : Function.Injective pairing := by
    intro g h equal
    exact Subtype.ext (ContinuousLinearMap.ext fun x => DFunLike.congr_fun equal x)
  let prescription : S →ₗ[ℝ] ℝ := (basis.constr ℝ u).domRestrict S
  have onto : Function.Surjective pairing.flip :=
    (LinearMap.flip_surjective_iff₁ (K := ℝ) (V₁ := ↥S) (V₂ := E) (B := pairing)).mpr faithful
  obtain ⟨x,agrees⟩ := onto prescription
  refine ⟨_,inside (fun i => basis i x) ?_,mem_range_self x⟩
  intro i hi
  let g : S := ⟨basis i,Submodule.subset_span (mem_image_of_mem basis hi)⟩
  exact (show basis i x = basis.constr ℝ u (basis i) from DFunLike.congr_fun agrees g).trans
    (basis.constr_basis ℝ u i)

private theorem liftWeakOpen {I : Type*} (basis : Module.Basis I ℝ (ContinuousRealDual E))
    {U : Set (WeakSpace ℝ E)} (opened : IsOpen U) :
    ∃ V : Set (I → ℝ), IsOpen V ∧ ∀ x : E, (fun i => basis i x) ∈ V ↔ toWeakSpace ℝ E x ∈ U := by
  let tests := fun x : WeakSpace ℝ E => fun g : ContinuousRealDual E =>
    g ((toWeakSpace ℝ E).symm x)
  have induced : IsInducing tests := ⟨rfl⟩
  obtain ⟨W,openW,rfl⟩ := induced.isOpen_iff.mp opened
  let extend := fun u : I → ℝ => fun g : ContinuousRealDual E => basis.constr ℝ u g
  have regular : Continuous extend := by
    apply continuous_pi
    intro g
    simp only [extend,Module.Basis.constr_apply,Finsupp.sum]
    exact continuous_finsetSum _ fun i _ =>
      (continuous_apply (A := fun _ : I => ℝ) i).const_smul (basis.repr g i)
  refine ⟨_,openW.preimage regular,fun x => ?_⟩
  have recovers : extend (fun i => basis i x) = tests (toWeakSpace ℝ E x) := by
    funext g
    exact DFunLike.congr_fun (basis.constr_self ℝ (p288_l50 x)) g
  rw [mem_preimage,recovers,mem_preimage]

theorem weakDisjointOpens {A : Type*} (U : A → Set (WeakSpace ℝ E))
    (opened : ∀ a, IsOpen (U a)) (inhabited : ∀ a, (U a).Nonempty)
    (apart : Pairwise (fun a b => Disjoint (U a) (U b))) : Countable A := by
  let basis := Module.Free.chooseBasis ℝ (ContinuousRealDual E)
  choose V openV member using fun a => liftWeakOpen basis (opened a)
  refine disjointRealBoxes V openV ?_ ?_
  · intro a
    obtain ⟨w,hw⟩ := inhabited a
    obtain ⟨x,rfl⟩ := (toWeakSpace ℝ E).surjective w
    exact ⟨_,(member a x).mpr hw⟩
  intro a b different
  apply disjoint_left.mpr
  intro u ha hb
  obtain ⟨x,xa,xb⟩ := (denseEvaluations basis).exists_mem_open
    ((openV a).inter (openV b)) ⟨u,ha,hb⟩
  exact disjoint_left.mp (apart different) ((member a x).mp xa) ((member b x).mp xb)

private theorem separatingTests {U V : Set (WeakSpace ℝ E)}
    (openU : IsOpen U) (openV : IsOpen V) (apart : Disjoint U V) :
    ∃ f : ℕ → ContinuousRealDual E, ∀ x y : E, toWeakSpace ℝ E x ∈ U →
      toWeakSpace ℝ E y ∈ V → (∀ n, f n x = f n y) → False := by
  let basis := Module.Free.chooseBasis ℝ (ContinuousRealDual E)
  obtain ⟨P,openP,first⟩ := liftWeakOpen basis openU
  obtain ⟨Q,openQ,second⟩ := liftWeakOpen basis openV
  have disjoint : Disjoint P Q := by
    apply disjoint_left.mpr
    intro z p q
    obtain ⟨x,xp,xq⟩ := (denseEvaluations basis).exists_mem_open (openP.inter openQ) ⟨z,p,q⟩
    exact disjoint_left.mp apart ((first x).mp xp) ((second x).mp xq)
  obtain ⟨S,few,control⟩ := controllingCoordinates openP openQ disjoint
  obtain ⟨f,covers⟩ := countable_iff_exists_subset_range.mp (few.image basis)
  refine ⟨f,fun x y hx hy equal =>
    control _ ((first x).mpr hx) _ ((second y).mpr hy) ?_⟩
  intro i hi
  obtain ⟨n,eq⟩ := covers (mem_image_of_mem basis hi)
  exact (show basis i x = basis i y by rw [← eq]; exact equal n)

namespace WeakExample

abbrev Index := Set (ℕ → ℝ)
abbrev Space := Chapter10.SummableSpace Index

private def total : ContinuousRealDual Space := lp.tsumCLM (α := Index) (𝕜 := ℝ) (E := ℝ)

private def level (r : ℝ) : Set (WeakSpace ℝ Space) :=
  {w | total ((toWeakSpace ℝ Space).symm w) = 1 ∧
    ∀ i, (toWeakSpace ℝ Space).symm w i ∈ ({0,r} : Set ℝ)}

private lemma closedLevel (r : ℝ) : IsClosed (level r) := by
  have regular (f : ContinuousRealDual Space) :
      Continuous (fun w => f ((toWeakSpace ℝ Space).symm w)) :=
    WeakBilin.eval_continuous (topDualPairing ℝ Space).flip f
  simp only [level,setOf_and,setOf_forall]
  refine (isClosed_eq (regular total) continuous_const).inter
    (isClosed_iInter fun i => ?_)
  exact (show IsClosed ({0,r} : Set ℝ) from ((finite_singleton r).insert 0).isClosed).preimage
    (regular (lp.evalCLM ℝ (fun _ : Index => ℝ) 1 i))

private lemma disjointLevels : Disjoint (level 1) (level (1/2)) := by
  apply disjoint_left.mpr
  intro w a b
  have zero : (toWeakSpace ℝ Space).symm w = 0 := by
    apply lp.ext
    funext i
    rcases mem_insert_iff.mp (a.2 i) with h | h
    · exact h
    rcases mem_insert_iff.mp (b.2 i) with k | k
    · exact k
    exact False.elim ((show (1 : ℝ) ≠ 1/2 by norm_num)
      ((mem_singleton_iff.mp h).symm.trans (mem_singleton_iff.mp k)))
  have mass := a.1
  rw [zero,map_zero] at mass
  exact zero_ne_one mass

open scoped Classical in
private def unit (i : Index) : Space := lp.single 1 i 1

private lemma unitMass (i : Index) : total (unit i) = 1 := by
  classical
  change (∑' j, unit i j) = 1
  rw [tsum_eq_single i]
  · exact lp.single_apply_self (E := fun _ : Index => ℝ) 1 i 1
  exact fun j different => lp.single_apply_ne (E := fun _ : Index => ℝ) 1 i 1 different

private lemma unitMember (i : Index) : toWeakSpace ℝ Space (unit i) ∈ level 1 := by
  classical
  refine ⟨unitMass i,fun j => ?_⟩
  change unit i j ∈ ({0,1} : Set ℝ)
  by_cases h : j = i <;> simp [unit,Pi.single_apply,h]

private lemma midpointMember {i j : Index} (different : i ≠ j) :
    toWeakSpace ℝ Space ((1/2 : ℝ) • (unit i + unit j)) ∈ level (1/2) := by
  classical
  constructor
  · change total ((1/2 : ℝ) • (unit i + unit j)) = 1
    rw [map_smul,map_add,unitMass,unitMass,smul_eq_mul]
    norm_num
  intro k
  change (1/2 : ℝ) * (unit i k + unit j k) ∈ ({0,1/2} : Set ℝ)
  by_cases left : k = i
  · subst k
    simp [unit,Pi.single_apply,different]
  by_cases right : k = j
  · subst k
    simp [unit,Pi.single_apply,different.symm]
  simp [unit,Pi.single_apply,left,right]

end WeakExample

open WeakExample in
theorem p343_l42 : CompleteSpace Space ∧ ¬ NormalSpace (WeakSpace ℝ Space) := by
  refine ⟨Chapter10.problem_10_3_201 _,fun normal => ?_⟩
  obtain ⟨U,V,openU,openV,first,second,apart⟩ :=
    normal_separation (closedLevel 1) (closedLevel (1/2)) disjointLevels
  obtain ⟨f,separate⟩ := separatingTests openU openV apart
  apply Function.cantor_injective (fun i : Index => fun n => f n (unit i))
  intro i j same
  by_contra different
  refine separate (unit i) ((1/2 : ℝ) • (unit i + unit j))
    (first (unitMember i)) (second (midpointMember different)) ?_
  intro n
  have eq : f n (unit i) = f n (unit j) := congrFun same n
  rw [map_smul,map_add,smul_eq_mul,eq]
  ring
abbrev NonnormalWeakBanachSpace := p343_l42

end Wilansky.TopologyForAnalysis.Chapter14
