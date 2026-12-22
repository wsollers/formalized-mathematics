import Laures.ABasicCourseInTopology.Chapter02.Projective
import Laures.ABasicCourseInTopology.Chapter02.Pushout
import Laures.ABasicCourseInTopology.Chapter03.Separation

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter03
open Set Topology Chapter02 Projectivization
variable {X : Type*} [TopologicalSpace X]

private theorem separateCollapse [T2Space X] [RegularSpace X] {A : Set X}
    (ha : IsClosed A) (hn : A.Nonempty) (x y : X) (hx : x ∉ A)
    (hne : x ≠ y) : Disjoint (𝓝 (collapseMap A x)) (𝓝 (collapseMap A y)) := by
  let q := collapseMap A
  have descend (U : Set X) (ho : IsOpen U) (sat : Disjoint U A ∨ A ⊆ U) : IsOpen (q '' U) := by
    apply (example_2_4_16_quotient A hn).isCoinducing.isOpen_preimage.mp
    have h : q ⁻¹' (q '' U) = U := by
      refine Subset.antisymm ?_ (subset_preimage_image _ _)
      rintro z ⟨w,hw,he⟩
      rcases (example_2_4_16_kernel A w z).mp he with rfl|⟨wa,za⟩
      · exact hw
      · exact sat.elim (fun d => (Set.disjoint_left.mp d hw wa).elim) (fun s => s za)
    rwa [h]
  have step (U V : Set X) (hu : IsOpen U) (hv : IsOpen V) (xu : x ∈ U) (yv : y ∈ V)
      (du : Disjoint U A) (sv : Disjoint V A ∨ A ⊆ V) (d : Disjoint U V) :
      Disjoint (𝓝 (q x)) (𝓝 (q y)) := by
    apply Filter.disjoint_iff.mpr
    refine ⟨_,(descend U hu (.inl du)).mem_nhds (mem_image_of_mem q xu),
      _,(descend V hv sv).mem_nhds (mem_image_of_mem q yv),Set.disjoint_left.mpr ?_⟩
    rintro _ ⟨a,hu',rfl⟩ ⟨b,hv',e⟩
    rcases (example_2_4_16_kernel A b a).mp e with rfl|⟨_,aa⟩
    · exact Set.disjoint_left.mp d hu' hv'
    · exact Set.disjoint_left.mp du hu' aa
  by_cases hy : y ∈ A
  · have ds : SeparatedNhds A {x} := separatedNhds_iff_disjoint.mpr (by
      rw [nhdsSet_singleton]
      exact RegularSpace.regular ha hx)
    obtain ⟨V,U,hv,hu,av,xu,d⟩ := ds
    exact step U V hu hv (xu rfl) (av hy) (d.symm.mono_right av) (.inr av) d.symm
  · obtain ⟨U,V,hu,hv,xu,yv,d⟩ := t2_separation hne
    exact step (U ∩ Aᶜ) (V ∩ Aᶜ) (hu.inter ha.isOpen_compl) (hv.inter ha.isOpen_compl)
      ⟨xu,hx⟩ ⟨yv,hy⟩ (disjoint_compl_left.mono_left inter_subset_right)
      (.inl (disjoint_compl_left.mono_left inter_subset_right)) (d.mono inter_subset_left inter_subset_left)

theorem exercise_3_2_60 [T2Space X] [RegularSpace X] {A : Set X} (ha : IsClosed A) :
    T2Space (Collapse A) := by
  rcases A.eq_empty_or_nonempty with rfl|hn
  · exact (example_2_4_16_empty_collapse (X := X)).symm.t2Space
  have hq := example_2_4_16_quotient A hn
  apply t2Space_iff_disjoint_nhds.mpr
  intro p q h
  obtain ⟨x,rfl⟩ := hq.surjective p
  obtain ⟨y,rfl⟩ := hq.surjective q
  have hne : x ≠ y := fun e => h (congrArg (collapseMap A) e)
  by_cases hx : x ∈ A
  · exact (separateCollapse ha hn y x (fun hy => h (collapseSame A hx hy)) hne.symm).symm
  · exact separateCollapse ha hn x y hx hne
abbrev CollapsingClosedSets := @exercise_3_2_60

private theorem lineSpaceT2 (K : Type*) [RCLike K] (n : ℕ) :
    letI := lineTopology K (EuclideanSpace K (Fin n))
    T2Space (Projectivization K (EuclideanSpace K (Fin n))) := by
  let E := EuclideanSpace K (Fin n)
  let P := {x : E // x ≠ 0}
  letI := lineTopology K E
  let q : P → Projectivization K E := mk' K
  have hq : IsQuotientMap q := lineProjection K E
  have ho : IsOpenMap q := by
    intro U hu
    apply hq.isCoinducing.isOpen_preimage.mp
    let shift (a : Kˣ) (p : P) : P :=
      ⟨(a : K) • p.val,smul_ne_zero a.ne_zero p.property⟩
    have hc (a : Kˣ) : Continuous (shift a) := by
      unfold shift
      apply Continuous.subtype_mk
      exact continuous_subtype_val.const_smul (a : K)
    have he : q ⁻¹' (q '' U) = ⋃ a : Kˣ, shift a ⁻¹' U := by
      ext p
      constructor
      · rintro ⟨z,hz,h⟩
        obtain ⟨a,ha⟩ := (mk_eq_mk_iff K _ _ _ _).mp h
        have e : shift a p = z := Subtype.ext ha
        exact mem_iUnion.mpr ⟨a,show shift a p ∈ U from e.symm ▸ hz⟩
      · intro h
        obtain ⟨a,ha⟩ := mem_iUnion.mp h
        exact ⟨shift a p,ha,(mk_eq_mk_iff K _ _ _ _).mpr ⟨a,rfl⟩⟩
    rw [he]
    exact isOpen_iUnion fun a => hu.preimage (hc a)
  apply (t2Space_iff_of_isOpenQuotientMap
    (show IsOpenQuotientMap q from ⟨hq.surjective,hq.continuous,ho⟩)).mpr
  have he : {p : P × P | q p.1 = q p.2} =
      ⋂ i : Fin n, ⋂ j : Fin n, {p : P × P |
        p.1.val i * p.2.val j = p.1.val j * p.2.val i} := by
    ext p
    simp only [mem_setOf_eq,mem_iInter]
    constructor
    · intro h i j
      obtain ⟨a,ha⟩ := (mk_eq_mk_iff' K _ _ _ _).mp h
      rw [← ha]
      change (a * p.2.val i) * p.2.val j = (a * p.2.val j) * p.2.val i
      ring
    · intro h
      have hn : ∃ j, p.2.val j ≠ 0 := by
        by_contra! e
        exact p.2.property (by ext i; exact e i)
      obtain ⟨j,hj⟩ := hn
      apply (mk_eq_mk_iff' K _ _ _ _).mpr
      refine ⟨p.1.val j / p.2.val j,?_⟩
      ext i
      change p.1.val j / p.2.val j * p.2.val i = p.1.val i
      rw [div_mul_eq_mul_div,div_eq_iff hj]
      exact (h i j).symm
  rw [he]
  have hc (i : Fin n) : Continuous (fun p : P => p.val i) :=
    (PiLp.continuous_apply _ _ i).comp continuous_subtype_val
  exact isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_eq (((hc i).comp continuous_fst).mul ((hc j).comp continuous_snd))
      (((hc j).comp continuous_fst).mul ((hc i).comp continuous_snd))

theorem exercise_3_2_62_real (n : ℕ) : T2Space (RealProjective n) := lineSpaceT2 ℝ (n+1)
abbrev RealLinesHausdorff := exercise_3_2_62_real

theorem exercise_3_2_62_complex (n : ℕ) : T2Space (ComplexProjective n) := lineSpaceT2 ℂ (n+1)
abbrev ComplexLinesHausdorff := exercise_3_2_62_complex

end Laures.ABasicCourseInTopology.Chapter03
