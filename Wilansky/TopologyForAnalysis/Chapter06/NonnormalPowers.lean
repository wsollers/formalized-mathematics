import Wilansky.TopologyForAnalysis.Chapter06.Powers
import Mathlib.Topology.Instances.Nat
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Algebra.Order.Floor.Semiring

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter06
open Set Function Topology TopologicalSpace Cardinal Filter
open scoped Cardinal

private theorem denseColorings : ∃ d : ℕ → ℝ → ℕ, DenseRange d := by
  let sequence := denseSeq C(ℝ,ℝ)
  refine ⟨fun n x => ⌊sequence n x⌋₊,fun f => mem_closure_iff_nhds.mpr ?_⟩
  intro U near
  obtain ⟨S,finite,inside⟩ := p119_l36 near
  haveI : Finite S := finite.to_subtype
  let value : C(S,ℝ) := ⟨fun x => (f x.val : ℝ) + 1/2,continuous_of_discreteTopology⟩
  obtain ⟨g,agrees⟩ := value.exists_restrict_eq finite.isClosed
  let W (x : S) : Set C(ℝ,ℝ) := {h | h x.val ∈ Ioo (f x.val : ℝ) (f x.val + 1 : ℝ)}
  have opened : IsOpen (⋂ x, W x) :=
    isOpen_iInter_of_finite fun x => isOpen_Ioo.preimage (continuous_eval_const x.val)
  have member : g ∈ ⋂ x, W x := by
    refine mem_iInter.mpr fun x => ?_
    have equal : g x.val = (f x.val : ℝ) + 1/2 := DFunLike.congr_fun agrees x
    exact ⟨by linarith,by linarith⟩
  obtain ⟨n,selected⟩ := (denseRange_denseSeq C(ℝ,ℝ)).exists_mem_open opened ⟨g,member⟩
  refine ⟨_,inside (fun x => ⌊sequence n x⌋₊) ?_,mem_range_self n⟩
  intro x listed
  have bounds : sequence n x ∈ Ioo (f x : ℝ) (f x + 1 : ℝ) :=
    mem_iInter.mp selected ⟨x,listed⟩
  exact Nat.floor_eq_on_Ico _ _ (Ioo_subset_Ico_self bounds)

variable {I : Type*}

-- A countable family of cylinders dense in U controls its closure.
private theorem countableControl (index : I ↪ ℝ) {U : Set (I → ℕ)} (opened : IsOpen U) :
    ∃ S : Set I, S.Countable ∧ ∀ a ∈ U, ∀ b : I → ℕ, (∀ i ∈ S, a i = b i) → b ∈ closure U := by
  classical
  obtain ⟨colorings,full⟩ := denseColorings
  let restrict := fun f : ℝ → ℕ => f ∘ index
  have onto : Surjective restrict := index.injective.surjective_comp_right
  let d := restrict ∘ colorings
  have dense : DenseRange d := onto.denseRange.comp full (continuous_pi fun i => continuous_apply (index i))
  let J := {n : ℕ // d n ∈ U}
  choose K finite forces using fun n : J => p119_l36 (opened.mem_nhds n.property)
  refine ⟨⋃ n, K n,countable_iUnion fun n => (finite n).countable,
    fun a member b agree => mem_closure_iff_nhds.mpr ?_⟩
  intro V near
  obtain ⟨T,finiteT,sufficesForV⟩ := p119_l36 near
  haveI : Finite T := finiteT.to_subtype
  let W (i : T) : Set (I → ℕ) := {f | f i.val = a i.val}
  have cylinder : IsOpen (⋂ i, W i) := isOpen_iInter_of_finite fun i =>
    (isOpen_discrete {a i.val}).preimage (continuous_apply (A := fun _ : I => ℕ) i.val)
  obtain ⟨n,inU,matchT⟩ := dense.exists_mem_open (opened.inter cylinder)
    ⟨a,member,mem_iInter.mpr fun _ => rfl⟩
  let z (i : I) := if i ∈ T then b i else d n i
  refine ⟨z,sufficesForV z (fun i belongs => if_pos belongs),forces ⟨n,inU⟩ z ?_⟩
  intro i controlled
  by_cases belongs : i ∈ T
  · have equal : d n i = a i := mem_iInter.mp matchT ⟨i,belongs⟩
    exact (if_pos belongs).trans (equal.trans
      (agree i (mem_iUnion.mpr ⟨⟨n,inU⟩,controlled⟩))).symm
  exact if_neg belongs

private abbrev Labels (I : Type*) := I ⊕ (I × I)

-- The first block colors the vertices. Every monochromatic edge has a prescribed mark.
private def marked (e : Labels I ≃ I) (c : ℕ) : Set (I → ℕ) :=
  {f | ∀ i j : I, i ≠ j → f (e (.inl i)) = f (e (.inl j)) → f (e (.inr (i,j))) = c}

private theorem markedClosed (e : Labels I ≃ I) (c : ℕ) : IsClosed (marked e c) := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro f absent
  change ¬ ∀ i j : I, i ≠ j → f (e (.inl i)) = f (e (.inl j)) → f (e (.inr (i,j))) = c at absent
  push Not at absent
  obtain ⟨i,j,distinct,equal,different⟩ := absent
  have fixed (x : I) : ∀ᶠ g : I → ℕ in 𝓝 f, g x = f x :=
    ((isOpen_discrete {f x}).preimage
      (continuous_apply (A := fun _ : I => ℕ) x)).mem_nhds (x := f) rfl
  filter_upwards [fixed (e (.inl i)),fixed (e (.inl j)),fixed (e (.inr (i,j)))]
    with g left right edge
  intro satisfies
  exact different (edge.symm.trans (satisfies i j distinct (left.trans (equal.trans right.symm))))

private theorem simultaneousMarks (e : Labels I ≃ I) {S : Set I} (small : S.Countable) :
    ∃ a ∈ marked e 0, ∃ b ∈ marked e 1, ∀ i ∈ S, a i = b i := by
  classical
  let first := fun r : I => Sum.elim id Prod.fst (e.symm r)
  let second := fun r : I => Sum.elim id Prod.snd (e.symm r)
  obtain ⟨color,injective⟩ := countable_iff_exists_injOn.mp
    ((small.image first).union (small.image second))
  let label (c : ℕ) : Labels I → ℕ
    | .inl i => color i
    | .inr (i,j) => if i ≠ j ∧ color i = color j then c else 0
  have valid (c : ℕ) : label c ∘ e.symm ∈ marked e c := by
    intro i j distinct same
    have equal : color i = color j := by simpa [label] using same
    simp [label,distinct,equal]
  refine ⟨_,valid 0,_,valid 1,fun r listed => ?_⟩
  cases index : e.symm r with
  | inl i => simp [index,label]
  | inr pair =>
    obtain ⟨i,j⟩ := pair
    have impossible : ¬ (i ≠ j ∧ color i = color j) := by
      rintro ⟨distinct,same⟩
      exact distinct (injective (Or.inl ⟨r,listed,by simp [first,index]⟩)
        (Or.inr ⟨r,listed,by simp [second,index]⟩) same)
    simp [index,label,impossible]

private theorem markedPowerNotNormal [Uncountable I] (index : I ↪ ℝ) :
    ¬ NormalSpace (I → ℕ) := by
  intro normal
  obtain ⟨e⟩ := Cardinal.eq.mp (show #(Labels I) = #I by
    simp [Labels,mk_sum,mk_prod,Cardinal.mul_eq_self (aleph0_le_mk I),add_mk_eq_self])
  have apart : Disjoint (marked e 0) (marked e 1) := by
    refine disjoint_left.mpr fun f zero one => ?_
    apply not_countable (α := I)
    apply Function.Injective.countable (f := fun i : I => f (e (.inl i)))
    intro i j same
    by_contra distinct
    exact zero_ne_one ((zero i j distinct same).symm.trans (one i j distinct same))
  obtain ⟨U,V,opened,other,left,right,separate⟩ :=
    normal_separation (markedClosed e 0) (markedClosed e 1) apart
  obtain ⟨S,small,control⟩ := countableControl index opened
  obtain ⟨a,zero,b,one,agree⟩ := simultaneousMarks e small
  have outside : U ⊆ Vᶜ := fun _ member => disjoint_left.mp separate member
  exact closure_minimal outside other.isClosed_compl (control a (left zero) b agree) (right one)

theorem problem_6_7_202 : ¬ NormalSpace (ℝ → ℕ) := markedPowerNotNormal (Function.Embedding.refl ℝ)
abbrev ContinuumPowerOfNaturalsNotNormal := problem_6_7_202

theorem uncountablePowerNotNormal (I : Type*) [Uncountable I] : ¬ NormalSpace (I → ℕ) := by
  rcases Function.Embedding.total I ℝ with forward | backward
  · exact markedPowerNotNormal forward.some
  -- Above the continuum, restriction to the real coordinates has a continuous section.
  intro normal
  let index : ℝ ↪ I := backward.some
  let restrict := fun f : I → ℕ => f ∘ index
  let extend := fun f : ℝ → ℕ => f ∘ invFun index
  have retract : LeftInverse restrict extend := fun f => funext fun x =>
    congrArg f (leftInverse_invFun index.injective x)
  have closed : IsClosedEmbedding extend := retract.isClosedEmbedding
    (continuous_pi fun i => continuous_apply (index i))
    (continuous_pi fun i => continuous_apply (invFun index i))
  exact problem_6_7_202 closed.normalSpace

theorem problem_6_7_203_a {X : Type*} [TopologicalSpace X] {S : Set X}
    (large : S.Infinite) (discrete : IsDiscrete S) (closed : IsClosed S) :
    ¬ NormalSpace (ℝ → X) := by
  intro normal
  letI : DiscreteTopology S := isDiscrete_iff_discreteTopology.mp discrete
  let sequence := Set.Infinite.natEmbedding _ large
  have embeds : IsClosedEmbedding (sequence : ℕ → S) :=
    .of_continuous_injective_isClosedMap continuous_of_discreteTopology sequence.injective
      (fun _ _ => isClosed_discrete _)
  have product := IsClosedEmbedding.piMap fun _ : ℝ => closed.isClosedEmbedding_subtypeVal.comp embeds
  exact problem_6_7_202 product.normalSpace
abbrev ClosedDiscreteSetForcesNonnormalPower := @problem_6_7_203_a

theorem problem_6_7_203_b : ¬ NormalSpace (ℝ → ℝ) := by
  intro normal
  exact problem_6_7_202 (IsClosedEmbedding.piMap fun _ : ℝ =>
    Nat.isClosedEmbedding_coe_real).normalSpace
abbrev ContinuumPowerOfRealsNotNormal := problem_6_7_203_b

end Wilansky.TopologyForAnalysis.Chapter06
