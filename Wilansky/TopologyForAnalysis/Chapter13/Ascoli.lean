import Wilansky.TopologyForAnalysis.Chapter13.Equicontinuity
import Wilansky.TopologyForAnalysis.Chapter08.CompactTests
import Mathlib.Topology.ContinuousMap.Compact

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter13
open Set Filter Topology TopologicalSpace UniformSpace
open scoped Uniformity
variable {X Y F : Type*} [TopologicalSpace X] [UniformSpace Y]

theorem problem_13_3_3 [TopologicalSpace F] {read : F → X → Y}
    (joint : Continuous (fun pair : F × X => read pair.1 pair.2))
    {S : Set F} (compact : IsCompact S) :
    Equicontinuous (fun f : S => read f.val) := by
  letI := isCompact_iff_compactSpace.mp compact
  let flipped (x : X) : C(S,Y) :=
    ⟨fun f => read f.val x,joint.comp (continuous_subtype_val.prodMk continuous_const)⟩
  apply equicontinuous_iff_continuous.mpr
  apply (ContinuousMap.continuous_iff_continuous_uniformFun flipped).mp
  exact ContinuousMap.continuous_of_continuous_uncurry flipped
    (joint.comp ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst))
abbrev CompactJointFamiliesEquicontinuous := @problem_13_3_3 -- 311:30-32 | Currying in the compact parameter gives continuous dependence in the uniform topology, hence equicontinuity. | ContinuousMap.continuous_of_continuous_uncurry

variable {S : Set C(X,Y)}
abbrev valuesAt (S : Set C(X,Y)) (x : X) := (fun f : C(X,Y) => f x) '' S
theorem p310_l45 (compact : IsCompact S) (x : X) : IsCompact (valuesAt S x) :=
  compact.image (continuous_eval_const x)
abbrev CompactFamilyHasCompactValues := @p310_l45 -- 310:45-50 | Compact families have compact coordinate images. | continuous_eval_const

theorem p311_l15 (closed : IsClosed S) (common : Equicontinuous (fun f : S => ⇑f.val))
    (pointwise : ∀ x, ∃ K : Set Y, IsCompact K ∧ valuesAt S x ⊆ K) :
    IsCompact S := by
  let A := (fun f : C(X,Y) => ⇑f) '' S
  choose K compact bound using pointwise
  have compactClosure : IsCompact (closure A) := by
    apply (isCompact_pi_infinite compact).closure_of_subset
    rintro _ ⟨f,member,rfl⟩ x
    exact bound x (mem_image_of_mem _ member)
  have commonA : A.Equicontinuous := by
    intro x U entourage
    filter_upwards [common x U entourage] with y near
    rintro ⟨_,f,member,rfl⟩
    exact near ⟨f,member⟩
  have extended := theorem_13_3_3 commonA
  let lift (g : closure A) : C(X,Y) := ⟨g.val,extended.continuous g⟩
  have continuous : Continuous lift := by
    apply continuous_iff_le_induced.mpr
    rw [← compactInduced lift,← (theorem_13_3_2 extended).1]
    exact le_rfl
  haveI := isCompact_iff_compactSpace.mp compactClosure
  refine (isCompact_range continuous).of_isClosed_subset closed (fun f member => ?_)
  exact ⟨⟨f,subset_closure (mem_image_of_mem _ member)⟩,rfl⟩
abbrev ClosedEquicontinuousPointwisePrecompact := @p311_l15 -- 311:12-21 | Pointwise compact containment and equicontinuity suffice for compactness of a closed family on any domain. | isCompact_pi_infinite,IsCompact.closure_of_subset

theorem theorem_13_3_4 [LocallyCompactSpace X] (closed : IsClosed S) :
    IsCompact S ↔ Equicontinuous (fun f : S => ⇑f.val) ∧ ∀ x, IsCompact (valuesAt S x) :=
  ⟨fun compact => ⟨problem_13_3_3 (read := fun f : C(X,Y) => ⇑f) continuous_eval compact,
      p310_l45 compact⟩,
    fun conditions => p311_l15 closed conditions.1 fun x =>
      ⟨_,conditions.2 x,Subset.rfl⟩⟩
abbrev CompactOpenAscoliCriterion := @theorem_13_3_4 -- 310:37-311:21 | Closed families on locally compact domains are compact precisely with equicontinuity and compact values.

theorem problem_13_3_202 [CompactlyCoherentSpace X] [T2Space X] [T2Space Y] (closed : IsClosed S) :
    IsCompact S ↔ Equicontinuous (fun f : S => ⇑f.val) ∧ ∀ x, IsCompact (valuesAt S x) := by
  refine ⟨fun compact => ⟨?_,p310_l45 compact⟩,fun conditions =>
    p311_l15 closed conditions.1 fun x => ⟨_,conditions.2 x,Subset.rfl⟩⟩
  apply equicontinuous_iff_continuous.mpr
  apply Chapter08.problem_8_1_120
  intro K compactK
  haveI := isCompact_iff_compactSpace.mp compactK
  let inclusion : C(K,X) := ⟨Subtype.val,continuous_subtype_val⟩
  have restricted : Continuous (fun p : C(X,Y) × K => p.1 p.2) :=
    continuous_eval.comp (((ContinuousMap.continuous_precomp inclusion).comp
      continuous_fst).prodMk continuous_snd)
  apply continuousOn_iff_continuous_restrict.mpr
  exact equicontinuous_iff_continuous.mp
    (problem_13_3_3 (read := fun f : C(X,Y) => fun x : K => f x) restricted compact)
abbrev HausdorffKSpaceAscoli := @problem_13_3_202 -- 311:49-50 | On Hausdorff k-spaces control of the transposed uniform map on compact pieces gives the same criterion.

theorem problem_13_3_103 [CompactSpace X] (regular : T2Space X ∨ RegularSpace X)
    {A : Set C(X,ℝ)} (closed : IsClosed A) :
    IsCompact A ↔ Equicontinuous (fun f : A => ⇑f.val) ∧
      ∀ x, Bornology.IsBounded (valuesAt A x) := by
  haveI : LocallyCompactSpace X := by rcases regular with hausdorff | regular <;> infer_instance
  refine ⟨fun compact => ⟨((theorem_13_3_4 closed).mp compact).1,
    fun x => (p310_l45 compact x).isBounded⟩,fun conditions => ?_⟩
  exact p311_l15 closed conditions.1 fun x =>
    ⟨_,(conditions.2 x).isCompact_closure,subset_closure⟩
abbrev RealAscoliWithBoundedValues := @problem_13_3_103 -- 311:42-46 | For closed real families on compact Hausdorff or regular domains pointwise boundedness replaces compact fibers.

theorem problem_13_3_102 :
    let A := (univ : Set C(Unit,ℝ))
    IsClosed A ∧ Equicontinuous (fun f : A => ⇑f.val) ∧ ¬ IsCompact A := by
  refine ⟨isClosed_univ,fun x U near => Eventually.of_forall fun y f => ?_,fun compact => ?_⟩
  · rw [Subsingleton.elim x y]
    exact refl_mem_uniformity near
  obtain ⟨bound,upper⟩ := (p310_l45 compact ()).bddAbove
  exact (lt_add_one bound).not_ge (upper ⟨ContinuousMap.const _ (bound+1),trivial,rfl⟩)
abbrev ClosedEquicontinuityAloneInsufficient := problem_13_3_102 -- 311:38-41 | All real functions on one point form a closed equicontinuous family with unbounded evaluation.

theorem problem_13_3_4 {family : ℕ → X → Y} {f : X → Y}
    (members : ∀ n, Continuous (family n)) (uniform : TendstoUniformly family f atTop) :
    Equicontinuous family := by
  let maps (n : ℕ) : C(X,Y) := ⟨family n,members n⟩
  let target : C(X,Y) := ⟨f,uniform.continuous (Eventually.of_forall members).frequently⟩
  let read := fun g : C(X,Y) => ⇑g
  letI := TestTopology read {univ}
  have limit : Tendsto maps atTop (𝓝 target) := wholeLimit.mpr uniform
  have joint := globalJoint.mp (theorem_13_2_2 (read := read) (tests := {univ})
    (fun g => g.continuous) (mem_singleton _))
  exact (problem_13_3_3 (read := read) joint limit.isCompact_insert_range).comp
    fun n => ⟨maps n,Or.inr (mem_range_self n)⟩
abbrev UniformSequenceIsEquicontinuous := @problem_13_3_4 -- 311:33-34 | The sequence with its uniform limit is compact in a joint topology.

theorem p310_l27 {family : ℕ → X → Y} {f : X → Y}
    (members : ∀ n, Continuous (family n)) (uniform : TendstoUniformly family f atTop) :
    Continuous f := corollary_13_3_3 (problem_13_3_4 members uniform) uniform.tendsto_at
abbrev UniformLimitByEquicontinuity := @p310_l27 -- 310:27-28 | For sequences uniform convergence supplies both common control and every pointwise limit.

theorem problem_13_3_101 {family : ℕ → X → Y} {f : X → Y}
    (members : ∀ n, Continuous (family n)) (uniform : TendstoUniformly family f atTop) :
    Equicontinuous family := by
  intro x U near
  obtain ⟨V,entourage,small⟩ := comp3_mem_uniformity near
  obtain ⟨N,tail⟩ := eventually_atTop.mp (uniform (V ∩ Prod.swap ⁻¹' V)
    (inter_mem entourage (symm_le_uniformity entourage)))
  have initial : ∀ᶠ y in 𝓝 x, ∀ n : Fin N, (family n x,family n y) ∈ U :=
    eventually_all.mpr fun n => (members n).continuousAt (ball_mem_nhds _ near)
  have continuous := uniform.continuous (Eventually.of_forall members).frequently
  filter_upwards [initial,continuous.continuousAt (x := x) (ball_mem_nhds _ entourage)]
    with y first center n
  rcases lt_or_ge n N with early | late
  · exact first ⟨n,early⟩
  · exact small ⟨f x,(tail n late x).2,f y,center,(tail n late y).1⟩
abbrev DirectUniformSequenceControl := @problem_13_3_101 -- 311:37 | Separate a finite initial segment from the tail and compose three entourage estimates through the limit.

end Wilansky.TopologyForAnalysis.Chapter13
