import Wilansky.TopologyForAnalysis.Chapter05.ClassifyingSubspaces
import Mathlib.SetTheory.Cardinal.Arithmetic

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter05
open Set Filter Topology TopologicalSpace Chapter02 Chapter04
universe u

def upwardIntegers : TopologicalSpace ℤ where
  IsOpen U := ∀ x ∈ U, ∀ y, x ≤ y → y ∈ U
  isOpen_univ := fun _ _ _ _ => trivial
  isOpen_inter _ _ left right := fun x member y order =>
    ⟨left x member.1 y order,right x member.2 y order⟩
  isOpen_sUnion family opened := by
    rintro x ⟨U,member,inside⟩ y order
    exact ⟨U,member,opened U member x inside y order⟩

theorem problem_5_1_205_c : @Homogeneous ℤ upwardIntegers ∧
    ¬ ∃ symmetry : @Homeomorph ℤ ℤ upwardIntegers upwardIntegers,
      symmetry 0 = 1 ∧ symmetry 1 = 0 := by
  letI := upwardIntegers
  constructor
  · intro x y
    let shift : ℤ ≃ₜ ℤ :=
      { toFun := fun z => z + (y - x)
        invFun := fun z => z - (y - x)
        left_inv := fun _ => add_sub_cancel_right _ _
        right_inv := fun _ => sub_add_cancel _ _
        continuous_toFun := continuous_def.mpr fun _ opened _ hit _ order =>
          opened _ hit _ (add_le_add order le_rfl)
        continuous_invFun := continuous_def.mpr fun _ opened _ hit _ order =>
          opened _ hit _ (sub_le_sub order le_rfl) }
    exact ⟨shift,show x + (y-x) = y by omega⟩
  · rintro ⟨symmetry,forward,backward⟩
    have above : IsOpen (Ici (1:ℤ)) := fun _ hit _ order => le_trans hit order
    have pre := above.preimage symmetry.continuous
    have bound : 1 ≤ symmetry 1 := pre 0 (show 1 ≤ symmetry 0 from forward.ge) 1 zero_le_one
    rw [backward] at bound
    exact one_pos.not_ge bound
abbrev HomogeneousIntegersWithoutPairExchange := problem_5_1_205_c

def p088_l31 (X : Type*) [TopologicalSpace X] :=
  ∀ permutation : X ≃ X, Continuous permutation → Continuous permutation.symm
abbrev Reversible := p088_l31

theorem problem_5_1_207_a (X : Type*) (original : TopologicalSpace X) :
    @Reversible X original ↔
    ¬ ∃ finer : TopologicalSpace X, finer < original ∧ @Homeomorphic X X original finer := by
  constructor
  · rintro reversible ⟨finer,strict,⟨⟨permutation,toFiner,_⟩⟩⟩
    have forward : Continuous[original,original] permutation := continuous_le_rng strict.le toFiner
    have backward := reversible permutation forward
    have comparison := @Continuous.comp X X X original original finer
      permutation.symm permutation toFiner backward
    rw [permutation.self_comp_symm] at comparison
    exact strict.not_ge (continuous_id_iff_le.mp comparison)
  · intro maximal permutation regular
    let pulled := induced permutation.symm original
    have below : pulled ≤ original := by
      calc
        pulled ≤ induced permutation.symm (induced permutation original) :=
          induced_mono (continuous_iff_le_induced.1 regular)
        _ = original := by rw [induced_compose,permutation.self_comp_symm,@induced_id X original]
    let chart : @Homeomorph X X pulled original :=
      @Equiv.toHomeomorphOfIsInducing X X pulled original permutation.symm
        (@IsInducing.induced X X original permutation.symm)
    by_cases equal : pulled = original
    · exact continuous_iff_le_induced.2 equal.ge
    · exact (maximal ⟨pulled,lt_of_le_of_ne below equal,
        ⟨@Homeomorph.symm X X pulled original chart⟩⟩).elim
abbrev ReversibilityByTopologyComparison := problem_5_1_207_a

def mixedLine : TopologicalSpace ℝ where
  IsOpen U := ∀ x ∈ U, 0 < x → U ∈ 𝓝 x
  isOpen_univ _ _ _ := univ_mem
  isOpen_inter _ _ first second x member positive :=
    inter_mem (first x member.1 positive) (second x member.2 positive)
  isOpen_sUnion family opened x member positive := by
    obtain ⟨U,belongs,inside⟩ := member
    exact mem_of_superset (opened U belongs x inside positive) (subset_sUnion_of_mem belongs)

theorem problem_5_1_207_b : ¬ @Reversible ℝ mixedLine := by
  let shift := Equiv.addRight (1 : ℝ)
  have forward : Continuous[mixedLine,mixedLine] shift := by
    apply continuous_def.2
    intro U opened x member positive
    have regular : Continuous (fun y : ℝ => y + 1) := by fun_prop
    exact regular.continuousAt (opened (x + 1) member (by linarith))
  intro reversible
  have isolated : IsOpen[mixedLine] ({0} : Set ℝ) := by
    rintro _ rfl positive; exact (lt_irrefl _ positive).elim
  have shifted := (@continuous_def ℝ ℝ mixedLine mixedLine shift.symm).mp
    (reversible shift forward) {0} isolated
  have single : shift.symm ⁻¹' {0} = ({1} : Set ℝ) := by
    ext x
    change x - 1 = 0 ↔ x = 1
    exact sub_eq_zero
  rw [single] at shifted
  have ordinary : IsOpen ({1} : Set ℝ) :=
    isOpen_iff_mem_nhds.2 (by rintro _ rfl; exact shifted 1 rfl zero_lt_one)
  exact dense_compl_singleton_iff_not_open.1 (dense_compl_singleton (1 : ℝ)) ordinary
abbrev TranslationFailsOnMixedLine := problem_5_1_207_b

theorem problem_5_1_207_c : Reversible ℝ := by
  intro permutation regular
  rcases p087_l47 regular permutation.injective with increasing | decreasing
  · let order : ℝ ≃o ℝ := ⟨permutation,increasing.le_iff_le⟩
    exact order.symm.continuous
  · let order : ℝ ≃o ℝᵒᵈ := ⟨permutation,decreasing.le_iff_ge⟩
    exact order.symm.continuous
abbrev OrdinaryLineReversible := problem_5_1_207_c

private theorem cofiniteMap {A B : Type*} {map : A → B} (distinct : Function.Injective map) :
    Continuous[.cofinite,.cofinite] map := by
  apply continuous_def.2
  rintro U opened ⟨x,inside⟩
  exact (opened ⟨map x,inside⟩).preimage distinct.injOn

theorem problem_5_1_203 :
    ∃ topology : TopologicalSpace ℕ, topology ≠ ⊥ ∧ topology ≠ ⊤ ∧
    (letI := topology
     ∀ S T : Set ℕ, Homeomorphic S T → Homeomorphic (closure S) (closure T)) := by
  refine ⟨.cofinite,fun equal => p067_l26 ℕ (by rw [equal]; infer_instance),?_,?_⟩
  · intro equal
    have closed := (example_2_1_9 ({0} : Set ℕ)).2 (.inr (finite_singleton _))
    rw [equal] at closed
    rcases (isOpen_top_iff _).1 closed.isOpen_compl with empty | full
    · exact (show 1 ∉ ({0} : Set ℕ)ᶜ by rw [empty]; simp) (by simp)
    · exact (show 0 ∈ ({0} : Set ℕ)ᶜ by rw [full]; trivial) rfl
  · letI : TopologicalSpace ℕ := .cofinite
    letI := p067_l08 ℕ
    rintro S T ⟨change⟩
    rcases S.finite_or_infinite with finite | infinite
    · letI := finite.to_subtype
      have small : T.Finite := Set.finite_coe_iff.1 (Finite.of_equiv S change.toEquiv)
      rw [finite.isClosed.closure_eq,small.isClosed.closure_eq]
      exact ⟨change⟩
    · have full (U : Set ℕ) (large : U.Infinite) : closure U = univ :=
        ((example_2_1_9 _).1 isClosed_closure).resolve_right
          (fun small => large (small.subset subset_closure))
      have large : T.Infinite := by
        intro small
        letI := small.to_subtype
        exact infinite (Set.finite_coe_iff.1 (Finite.of_equiv T change.symm.toEquiv))
      rw [full S infinite,full T large]
      exact ⟨.refl _⟩
abbrev CofiniteClosuresRespectHomeomorphisms := problem_5_1_203

variable {X Y : Type u} [TopologicalSpace Y] [T1Space Y] [Infinite X]

theorem p088_l49 {map : X → Y} (regular : Continuous[.cofinite,inferInstance] map)
    (onto : Function.Surjective map) {F : Set Y} (closed : IsClosed F) (large : F.Infinite) :
    F = univ := by
  letI : TopologicalSpace X := .cofinite
  rcases (example_2_1_9 _).1 (closed.preimage regular) with full | small
  · exact eq_univ_of_forall (by
      intro y; obtain ⟨x,rfl⟩ := onto y
      exact show x ∈ map ⁻¹' F by rw [full]; trivial)
  · exact (large (finite_of_finite_preimage small (by rw [onto.range_eq]; exact subset_univ _))).elim
abbrev InfiniteClosedTargetIsWhole := @p088_l49

theorem p088_l53 {map : X → Y} (regular : Continuous[.cofinite,inferInstance] map)
    (different : ∃ x y, map x ≠ map y) (target : Y) :
    (map ⁻¹' {target}).Finite := by
  letI : TopologicalSpace X := .cofinite
  rcases (example_2_1_9 _).1 (isClosed_singleton.preimage regular) with full | small
  · obtain ⟨x,y,ne⟩ := different
    have same (z : X) : map z = target := show z ∈ map ⁻¹' {target} by rw [full]; trivial
    exact (ne ((same x).trans (same y).symm)).elim
  · exact small
abbrev NonconstantCofiniteMapFiniteFibers := @p088_l53

open Cardinal in
-- `Function.Surjective map` added because of Errata Wilansky-023.
theorem problem_5_1_208_corrected {map : X → Y} (regular : Continuous[.cofinite,inferInstance] map)
    (onto : Function.Surjective map) :
    (∀ x y, map x = map y) ∨ @Homeomorphic X Y .cofinite inferInstance := by
  classical
  by_cases constant : ∀ x y, map x = map y
  · exact .inl constant
  push_neg at constant
  have small := p088_l53 regular constant
  let encode (y : Y) : (map ⁻¹' {y}) ↪ ℕ := by
    letI := (small y).to_subtype
    exact (nonempty_embedding_nat _).some
  let number (x : X) := encode (map x) ⟨x,rfl⟩
  have number_eq (x : X) (y : Y) (equal : map x = y) :
      number x = encode y ⟨x,equal⟩ := by subst y; rfl
  let code (x : X) : Y × ℕ := (map x,number x)
  have distinct : Function.Injective code := by
    intro x z equal
    have left : map x = map z := congrArg Prod.fst equal
    have right : number x = number z := congrArg Prod.snd equal
    rw [number_eq x _ left,number_eq z _ rfl] at right
    exact congrArg Subtype.val ((encode _).injective right)
  haveI : Infinite Y := by
    apply not_finite_iff_infinite.mp
    intro finite
    have cover : (univ : Set X) ⊆ ⋃ y, map ⁻¹' {y} := fun x _ => mem_iUnion.2 ⟨map x,rfl⟩
    exact infinite_univ ((finite_iUnion small).subset cover)
  have sameSize : #X = #Y := by
    apply le_antisymm _ (mk_le_of_surjective onto)
    simpa [mk_prod,mk_nat,mk_mul_aleph0_eq] using mk_le_of_injective distinct
  obtain ⟨permutation⟩ := Cardinal.eq.1 sameSize
  have topology : ‹TopologicalSpace Y› = .cofinite := by
    apply TopologicalSpace.ext_iff.2
    intro U
    rw [← isClosed_compl_iff,← @isClosed_compl_iff _ .cofinite,example_2_1_9]
    constructor
    · intro closed
      exact or_iff_not_imp_right.2 (p088_l49 regular onto closed)
    · rintro (full | finite)
      · rw [full]; exact isClosed_univ
      · exact finite.isClosed
  right
  rw [topology]
  exact ⟨@Homeomorph.mk X Y .cofinite .cofinite permutation
    (cofiniteMap permutation.injective) (cofiniteMap permutation.symm.injective)⟩
abbrev CofiniteSurjectionDichotomy := @problem_5_1_208_corrected

theorem problem_5_1_208_counterexample :
    @T1Space ℝ .cofinite ∧ Continuous[.cofinite,.cofinite] ((↑) : ℕ → ℝ) ∧
    ((0 : ℕ) : ℝ) ≠ ((1 : ℕ) : ℝ) ∧ ¬ @Homeomorphic ℕ ℝ .cofinite .cofinite := by
  refine ⟨p067_l08 _, cofiniteMap Nat.cast_injective,by norm_num, ?_⟩
  rintro ⟨⟨permutation,_,_⟩⟩
  exact not_countable permutation.surjective.countable
abbrev NonsurjectiveCofiniteCounterexample := problem_5_1_208_counterexample

theorem problem_5_1_209 {map : X → ℝ} (regular : Continuous[.cofinite,inferInstance] map)
    (x y : X) : map x = map y := by
  letI : TopologicalSpace X := .cofinite
  by_contra different
  obtain ⟨U,V,openU,openV,left,right,apart⟩ := t2_separation different
  obtain ⟨z,first,second⟩ := p067_l26_meet (openU.preimage regular) (openV.preimage regular)
    ⟨x,left⟩ ⟨y,right⟩
  exact disjoint_left.1 apart first second
abbrev CofiniteRealFunctionsConstant := @problem_5_1_209

end Wilansky.TopologyForAnalysis.Chapter05
