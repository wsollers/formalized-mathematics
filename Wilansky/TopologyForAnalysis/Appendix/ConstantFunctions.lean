import Wilansky.TopologyForAnalysis.Appendix.PlankChainMinimal
import Mathlib.Topology.CompactOpen

/-! A noncompact T3 space on which every continuous real function is constant.
Start with a T3 space having two points that no continuous real function
separates. Join every pair of points, including all points added later, by a
copy of that space attached at those two points. -/

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Filter Topology

namespace Joined
universe u
variable {Y : Type u}

inductive Join (a b : Y) : Type u
  | base
  | new (p q : Join a b) (y : {y : Y // y ≠ a ∧ y ≠ b})
open Join

variable {a b : Y}

open Classical in
def glue (p q : Join a b) (y : Y) : Join a b :=
  if h : y ≠ a ∧ y ≠ b then new p q ⟨y, h⟩ else if y = a then p else q

theorem glue_left (p q : Join a b) : glue p q a = p := by simp [glue]
theorem glue_right (apart : a ≠ b) (p q : Join a b) : glue p q b = q := by
  simp [glue, apart.symm]
theorem glue_new (p q : Join a b) (y : {y : Y // y ≠ a ∧ y ≠ b}) : glue p q y = new p q y := by
  simp [glue, y.property]

variable [TopologicalSpace Y]

instance : TopologicalSpace (Join a b) := ⨆ r : Join a b × Join a b, .coinduced (glue r.1 r.2) ‹_›

theorem isOpen_iff {U : Set (Join a b)} : IsOpen U ↔ ∀ p q, IsOpen (glue p q ⁻¹' U) := by
  simp only [isOpen_iSup_iff, isOpen_coinduced, Prod.forall]
theorem isClosed_iff {C : Set (Join a b)} : IsClosed C ↔ ∀ p q, IsClosed (glue p q ⁻¹' C) := by
  simp only [← isOpen_compl_iff, isOpen_iff, preimage_compl]
theorem glueContinuous (p q : Join a b) : Continuous (glue p q) :=
  continuous_def.mpr fun _ o => isOpen_iff.mp o p q

instance [T1Space Y] : T1Space (Join a b) := ⟨fun x => isClosed_iff.mpr fun p q => by
  refine Set.Finite.isClosed (Set.Finite.subset
    (((finite_singleton a).insert b).union (Set.Subsingleton.finite
      (s := {y | ∃ h, new p q ⟨y, h⟩ = x}) ?_)) ?_)
  · rintro y ⟨h, rfl⟩ z ⟨k, same⟩
    cases same
    rfl
  · intro y hit
    by_cases h : y ≠ a ∧ y ≠ b
    · exact .inr ⟨h, (glue_new p q ⟨y, h⟩).symm.trans hit⟩
    · left
      simp only [mem_insert_iff, mem_singleton_iff]
      tauto⟩

/-- Points reached from a seed through neighborhoods of the two attaching points. -/
inductive Grow (A B : Join a b → Join a b → Set Y) (S : Set (Join a b)) : Join a b → Prop
  | seed {x} : x ∈ S → Grow A B S x
  | left {p q y} : Grow A B S p → y.val ∈ A p q → Grow A B S (new p q y)
  | right {p q y} : Grow A B S q → y.val ∈ B p q → Grow A B S (new p q y)

def trace (S : Set (Join a b)) (p q : Join a b) : Set Y := {y | ∃ h, new p q ⟨y, h⟩ ∈ S}

omit [TopologicalSpace Y] in
theorem growPreimage (apart : a ≠ b) {A B : Join a b → Join a b → Set Y} {S : Set (Join a b)}
    (good : ∀ p q, (Grow A B S p → a ∈ A p q ∧ b ∉ A p q) ∧ (Grow A B S q → b ∈ B p q ∧ a ∉ B p q))
    (p q : Join a b) : glue p q ⁻¹' {x | Grow A B S x} =
      {y | Grow A B S p ∧ y ∈ A p q} ∪ {y | Grow A B S q ∧ y ∈ B p q} ∪ trace S p q := by
  ext y
  by_cases h : y ≠ a ∧ y ≠ b
  · simp only [mem_preimage, glue_new p q ⟨y, h⟩, mem_union, mem_setOf_eq, trace]
    constructor
    · intro grown
      cases grown with
      | seed s => exact .inr ⟨h, s⟩
      | left g i => exact .inl (.inl ⟨g, i⟩)
      | right g i => exact .inl (.inr ⟨g, i⟩)
    · rintro ((⟨g, i⟩ | ⟨g, i⟩) | ⟨_, s⟩)
      · exact .left g i
      · exact .right g i
      · exact .seed s
  · have outside : y ∉ trace S p q := fun ⟨k, _⟩ => h k
    by_cases l : y = a
    · subst y
      simp only [mem_preimage, glue_left, mem_union, mem_setOf_eq, outside, or_false]
      exact ⟨fun g => .inl ⟨g, ((good p q).1 g).1⟩, fun w =>
        w.elim And.left fun ⟨g, i⟩ => (((good p q).2 g).2 i).elim⟩
    · have r : y = b := by tauto
      subst y
      simp only [mem_preimage, glue_right apart, mem_union, mem_setOf_eq, outside, or_false]
      exact ⟨fun g => .inr ⟨g, ((good p q).2 g).1⟩, fun w =>
        w.elim (fun ⟨g, i⟩ => (((good p q).1 g).2 i).elim) And.left⟩

theorem conditionalOpen {P : Prop} {S : Set Y} (o : IsOpen S) : IsOpen {y | P ∧ y ∈ S} := by
  by_cases h : P <;> simp [h, o]
theorem conditionalClosed {P : Prop} {S : Set Y} (c : P → IsClosed S) : IsClosed {y | P ∧ y ∈ S} := by
  by_cases h : P <;> simp [h, c]

theorem regularAt [T3Space Y] (apart : a ≠ b) {U SV SW : Set (Join a b)} (o : IsOpen U)
    (small : SV ⊆ SW) (inside : SW ⊆ U) (openTrace : ∀ p q, IsOpen (trace SV p q))
    (closedTrace : ∀ p q, IsClosed (trace SW p q)) :
    ∃ V C : Set (Join a b), IsOpen V ∧ IsClosed C ∧ SV ⊆ V ∧ V ⊆ C ∧ C ⊆ U := by
  have left (p q : Join a b) : ∃ A : Set Y, p ∈ U →
      A ∈ 𝓝 a ∧ IsClosed A ∧ A ⊆ glue p q ⁻¹' U ∧ b ∉ A := by
    by_cases h : p ∈ U
    · obtain ⟨A, near, c, sub⟩ := exists_mem_nhds_isClosed_subset (inter_mem
        ((isOpen_iff.mp o p q).mem_nhds (by simpa [glue_left] using h))
        (isOpen_compl_singleton.mem_nhds apart))
      exact ⟨A, fun _ => ⟨near, c, sub.trans inter_subset_left, fun hit => (sub hit).2 rfl⟩⟩
    · exact ⟨∅, fun w => (h w).elim⟩
  have right (p q : Join a b) : ∃ B : Set Y, q ∈ U →
      B ∈ 𝓝 b ∧ IsClosed B ∧ B ⊆ glue p q ⁻¹' U ∧ a ∉ B := by
    by_cases h : q ∈ U
    · obtain ⟨B, near, c, sub⟩ := exists_mem_nhds_isClosed_subset (inter_mem
        ((isOpen_iff.mp o p q).mem_nhds (by simpa [glue_right apart] using h))
        (isOpen_compl_singleton.mem_nhds apart.symm))
      exact ⟨B, fun _ => ⟨near, c, sub.trans inter_subset_left, fun hit => (sub hit).2 rfl⟩⟩
    · exact ⟨∅, fun w => (h w).elim⟩
  choose A hA using left
  choose B hB using right
  have up {x} (g : Grow (fun p q => interior (A p q)) (fun p q => interior (B p q)) SV x) :
      Grow A B SW x := by
    induction g with
    | seed s => exact .seed (small s)
    | left _ i g => exact .left g (interior_subset i)
    | right _ i g => exact .right g (interior_subset i)
  have within {x} (g : Grow A B SW x) : x ∈ U := by
    induction g with
    | seed s => exact inside s
    | @left p q y _ i g => rw [← glue_new]; exact (hA p q g).2.2.1 i
    | @right p q y _ i g => rw [← glue_new]; exact (hB p q g).2.2.1 i
  refine ⟨{x | Grow (fun p q => interior (A p q)) (fun p q => interior (B p q)) SV x},
    {x | Grow A B SW x}, isOpen_iff.mpr fun p q => ?_, isClosed_iff.mpr fun p q => ?_,
    fun _ => .seed, fun _ => up, fun _ => within⟩
  · rw [growPreimage apart fun p q => ⟨fun g => ?_, fun g => ?_⟩]
    · exact ((conditionalOpen isOpen_interior).union (conditionalOpen isOpen_interior)).union
        (openTrace p q)
    · have h := hA p q (within (up g))
      exact ⟨mem_interior_iff_mem_nhds.mpr h.1, fun i => h.2.2.2 (interior_subset i)⟩
    · have h := hB p q (within (up g))
      exact ⟨mem_interior_iff_mem_nhds.mpr h.1, fun i => h.2.2.2 (interior_subset i)⟩
  · rw [growPreimage apart fun p q => ⟨fun g => ?_, fun g => ?_⟩]
    · exact ((conditionalClosed fun g => (hA p q (within g)).2.1).union
        (conditionalClosed fun g => (hB p q (within g)).2.1)).union (closedTrace p q)
    · have h := hA p q (within g)
      exact ⟨mem_of_mem_nhds h.1, h.2.2.2⟩
    · have h := hB p q (within g)
      exact ⟨mem_of_mem_nhds h.1, h.2.2.2⟩

theorem regular [T3Space Y] (apart : a ≠ b) : RegularSpace (Join a b) :=
  .of_exists_mem_nhds_isClosed_subset fun x S near => by
    obtain ⟨U, inside, o, hit⟩ := mem_nhds_iff.mp near
    suffices ∃ SV SW : Set (Join a b), x ∈ SV ∧ SV ⊆ SW ∧ SW ⊆ U ∧
        (∀ p q, IsOpen (trace SV p q)) ∧ ∀ p q, IsClosed (trace SW p q) by
      obtain ⟨SV, SW, own, small, sub, oT, cT⟩ := this
      obtain ⟨V, C, oV, cC, a1, a2, a3⟩ := regularAt apart o small sub oT cT
      exact ⟨C, mem_of_superset (oV.mem_nhds (a1 own)) a2, cC, a3.trans inside⟩
    cases x with
    | base =>
      have none (p q : Join a b) : trace {base} p q = ∅ :=
        eq_empty_of_forall_notMem fun y ⟨_, same⟩ => by cases same
      exact ⟨{base}, {base}, rfl, Subset.rfl, singleton_subset_iff.mpr hit,
        fun p q => by rw [none]; exact isOpen_empty, fun p q => by rw [none]; exact isClosed_empty⟩
    | new p q y =>
      obtain ⟨C, around, c, sub⟩ := exists_mem_nhds_isClosed_subset (inter_mem
        ((isOpen_iff.mp o p q).mem_nhds (by simpa [glue_new] using hit))
        (inter_mem (isOpen_compl_singleton.mem_nhds y.property.1)
          (isOpen_compl_singleton.mem_nhds y.property.2)))
      have away {z : Y} (h : z ∈ C) : z ≠ a ∧ z ≠ b := (sub h).2
      let seed (D : Set Y) : Set (Join a b) := {x | ∃ z : {y : Y // y ≠ a ∧ y ≠ b}, z.val ∈ D ∧ x = new p q z}
      have traced (D : Set Y) (h : D ⊆ C) (p' q' : Join a b) :
          trace (seed D) p' q' = {z | (p' = p ∧ q' = q) ∧ z ∈ D} := by
        ext z
        constructor
        · rintro ⟨_, w, i, same⟩
          cases same
          exact ⟨⟨rfl, rfl⟩, i⟩
        · rintro ⟨⟨rfl, rfl⟩, i⟩
          exact ⟨away (h i), ⟨z, away (h i)⟩, i, rfl⟩
      refine ⟨seed (interior C), seed C, ⟨y, mem_interior_iff_mem_nhds.mpr around, rfl⟩,
        fun _ ⟨z, i, same⟩ => ⟨z, interior_subset i, same⟩, ?_, fun p' q' => ?_, fun p' q' => ?_⟩
      · rintro _ ⟨z, i, rfl⟩
        rw [← glue_new]
        exact (sub i).1
      · rw [traced _ interior_subset]
        exact conditionalOpen isOpen_interior
      · rw [traced _ Subset.rfl]
        exact conditionalClosed fun _ => c

theorem constant (apart : a ≠ b) (same : ∀ f : Y → ℝ, Continuous f → f a = f b)
    (f : Join a b → ℝ) (continuous : Continuous f) (p q : Join a b) : f p = f q := by
  simpa [glue_left, glue_right apart] using same (f ∘ glue p q) (continuous.comp (glueContinuous p q))

end Joined

-- Supplied witness for Note 36 (printed p. 367, PDF 387:66).
theorem p387_l66 : ∃ (X : Type 1) (_ : TopologicalSpace X), T3Space X ∧ ¬ CompactSpace X ∧
    (∀ f : C(X, ℝ), ∃ c, f = ContinuousMap.const X c) ∧
    ∃ e : C(X, ℝ) ≃ₜ ℝ, ∀ c, e.symm c = ContinuousMap.const X c := by
  have apart : PlankChain.Chain.hi ≠ PlankChain.Chain.lo := by rintro ⟨⟩
  let X := Joined.Join PlankChain.Chain.hi PlankChain.Chain.lo
  have constant (f : X → ℝ) (continuous : Continuous f) := Joined.constant apart
    PlankChain.unseparated f continuous
  haveI : RegularSpace X := Joined.regular apart
  haveI : T3Space X := {}
  have same (f : C(X, ℝ)) : ContinuousMap.const X (f .base) = f :=
    ContinuousMap.ext fun x => constant f f.continuous .base x
  refine ⟨X, inferInstance, inferInstance, fun compact => ?_, fun f => ⟨_, (same f).symm⟩,
    { toFun := fun f => f .base
      invFun := ContinuousMap.const X
      left_inv := same
      right_inv := fun _ => rfl
      continuous_toFun := continuous_eval_const _
      continuous_invFun := ContinuousMap.continuous_const' }, fun _ => rfl⟩
  have different (y) : (.base : X) ≠ .new .base .base y := by rintro ⟨⟩
  let other : X := .new .base .base ⟨PlankChain.leaf 0 (Chapter14.rim 0), by rintro ⟨⟩, by rintro ⟨⟩⟩
  obtain ⟨f, continuous, zero, one⟩ := CompletelyRegularSpace.completely_regular
    (.base : X) {other} isClosed_singleton (different _)
  have equal := constant (fun x => (f x : ℝ)) (continuous_subtype_val.comp continuous) .base other
  have := one (mem_singleton other)
  simp [zero, this] at equal
abbrev NoncompactConstantFunctions := p387_l66

end Wilansky.TopologyForAnalysis.Appendix
