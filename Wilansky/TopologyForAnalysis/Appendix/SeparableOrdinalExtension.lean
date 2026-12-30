import Wilansky.TopologyForAnalysis.Appendix.CountableBases
import Wilansky.TopologyForAnalysis.Appendix.OrdinalExamples
import Wilansky.TopologyForAnalysis.Appendix.Separability
import Mathlib.Topology.Algebra.Indicator

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Topology TopologicalSpace Ordinal Cardinal Chapter14
open scoped Cardinal OnePoint
local notation "W" => CountableOrdinals
local notation "W₊" => ClosedOrdinalInterval

namespace OrdinalExtension

private abbrev Index := (ω₁ : Ordinal.{0}).ToType
private abbrev Cube := Index → ℕ
private abbrev Tag := OnePoint (ℕ × ℕ)
private def bound : Index ≃o W := Ordinal.ToType.mk.symm
private def segment (i : Index) : Set W₊ :=
  Subtype.val ⁻¹' Iic (bound i).val
private def code (x : W₊) (i : Index) : ℕ := (segment i).indicator (fun _ => 1) x

private theorem embedded : IsEmbedding code := by
  haveI : CompactSpace W₊ := p339_l36.1
  have clopen (i : Index) : IsClopen (segment i) :=
    (p387_l70 (bound i).val).preimage continuous_subtype_val
  have regular : Continuous code := continuous_pi fun i =>
    (clopen i).continuous_indicator continuous_const
  have separates {x y : W₊} (less : x < y) : code x ≠ code y := by
    have small : x.val < ω₁ := (show x.val < y.val from less).trans_le (mem_Iic.mp y.property)
    obtain ⟨i,eq⟩ := bound.surjective ⟨x.val,small⟩
    have same : (bound i).val = x.val := congrArg Subtype.val eq
    have left : x ∈ segment i := mem_Iic.mpr same.ge
    have right : y ∉ segment i := by
      intro hit
      change y.val ≤ (bound i).val at hit
      exact (show x.val < y.val from less).not_ge (hit.trans same.le)
    intro equal
    have h := congrFun equal i
    simp [code,left,right] at h
  refine (regular.isClosedEmbedding ?_).isEmbedding
  intro x y same
  exact le_antisymm (le_of_not_gt fun h => separates h same.symm)
    (le_of_not_gt fun h => separates h same)

-- Repeat each member of a dense sequence at infinitely many isolated tags.
private def sample (d : ℕ → Cube) (p : ℕ × ℕ) : Tag × Cube := (↑p,d p.1)
private def rim (x : W) : Tag × Cube := (∞,code (includeOrdinal x))
private def carrier (d : ℕ → Cube) := range (sample d) ∪ range rim
private def point (d : ℕ → Cube) (p : ℕ × ℕ) : ↥(carrier d) :=
  ⟨sample d p,Or.inl (mem_range_self p)⟩
private def edge (d : ℕ → Cube) (x : W) : ↥(carrier d) :=
  ⟨rim x,Or.inr (mem_range_self x)⟩

private theorem densePoints {d : ℕ → Cube} (dense : DenseRange d) :
    DenseRange (point d) := by
  rintro ⟨z,hz⟩
  rcases hz with ⟨p,rfl⟩ | ⟨x,rfl⟩
  · exact subset_closure (mem_range_self (f := point d) p)
  apply mem_closure_iff.mpr
  intro U opened hit
  obtain ⟨V,openV,rfl⟩ := IsEmbedding.subtypeVal.isInducing.isOpen_iff.mp opened
  have slice : IsOpen {y : Cube | ((∞ : Tag),y) ∈ V} :=
    openV.preimage (continuous_const.prodMk continuous_id)
  obtain ⟨n,inside⟩ := dense.exists_mem_open slice ⟨code (includeOrdinal x),hit⟩
  have vertical : IsOpen {t : Tag | (t,d n) ∈ V} :=
    openV.preimage (continuous_id.prodMk continuous_const)
  have finite : {p : ℕ × ℕ | ((↑p : Tag),d n) ∉ V}.Finite :=
    isCompact_iff_finite.mp ((OnePoint.isOpen_def.mp vertical).1 inside)
  obtain ⟨m,missing⟩ := (finite.image Prod.snd).exists_notMem
  refine ⟨point d (n,m),?_,mem_range_self _⟩
  by_contra outside
  exact missing ⟨(n,m),outside,rfl⟩

private theorem isolated {d : ℕ → Cube} (p : ℕ × ℕ) :
    IsOpen ({point d p} : Set (carrier d)) := by
  have tagOpen : IsOpen ({↑p} : Set Tag) := by
    simpa only [image_singleton] using (OnePoint.isOpen_image_coe.mpr (isOpen_discrete {p}))
  let tag := fun x : ↥(carrier d) => x.val.1
  have eq : tag ⁻¹' {↑p} = {point d p} := by
    ext ⟨z,hz⟩
    rcases hz with ⟨q,rfl⟩ | ⟨x,rfl⟩
    · exact ⟨fun h => congrArg (point d) (OnePoint.coe_injective h),
        fun h => congrArg tag (show point d q = point d p from h)⟩
    · constructor
      · intro h
        exact (OnePoint.coe_ne_infty p (Eq.symm h)).elim
      intro h
      exact congrArg tag (show edge d x = point d p from h)
  rw [← eq]
  exact tagOpen.preimage continuous_subtype_val.fst

private theorem awayOpen {d : ℕ → Cube} {S : Set (carrier d)}
    (away : ∀ x, edge d x ∉ S) : IsOpen S := by
  apply isOpen_iff_mem_nhds.mpr
  rintro ⟨z,hz⟩ hit
  rcases hz with ⟨p,rfl⟩ | ⟨x,rfl⟩
  · exact Filter.mem_of_superset ((isolated (d := d) p).mem_nhds rfl) (singleton_subset_iff.mpr hit)
  exact (away x hit).elim

private theorem edgeClosed (d : ℕ → Cube) : IsClosedEmbedding (edge d) := by
  have e : IsEmbedding rim :=
    (isEmbedding_prodMkRight (∞ : Tag)).comp (embedded.comp includeOrdinalEmbedding)
  exact ⟨e.codRestrict (carrier d) (fun x => Or.inr (mem_range_self x)),
    isOpen_compl_iff.mp (awayOpen fun x miss => miss (mem_range_self x))⟩

-- If one closed trace is bounded, it is compact. The rest of that
-- closed set outside a shrinking consists only of isolated points.
private theorem separate {d : ℕ → Cube} {A B : Set (carrier d)}
    (left : IsClosed A) (right : IsClosed B) (apart : Disjoint A B)
    (a : W) (bounded : edge d ⁻¹' A ⊆ Iic a) : SeparatedNhds A B := by
  have compact := ((compactInitial a).of_isClosed_subset
    (left.preimage (edgeClosed d).continuous) bounded).image (edgeClosed d).continuous
  obtain ⟨U,opened,contains,avoids⟩ := compact.exists_isOpen_closure_subset
    (right.isOpen_compl.mem_nhdsSet.mpr ((image_preimage_subset _ _).trans apart.subset_compl_right))
  have rest : IsOpen (A \ U) :=
    awayOpen fun x h => h.2 (contains (mem_image_of_mem (edge d) h.1))
  refine ⟨U ∪ (A \ U),(closure U)ᶜ ∩ Aᶜ,opened.union rest,
    isClosed_closure.isOpen_compl.inter left.isOpen_compl,?_,?_,disjoint_left.mpr ?_⟩
  · exact fun x h => or_iff_not_imp_left.mpr fun miss => ⟨h,miss⟩
  · exact fun _ h => ⟨fun hit => avoids hit h,apart.symm.subset_compl_right h⟩
  rintro x (inside | outside) h
  · exact h.1 (subset_closure inside)
  exact h.2 outside.1

private theorem normal (d : ℕ → Cube) : NormalSpace (carrier d) := by
  constructor
  intro A B left right apart
  have regular := (edgeClosed d).continuous
  let P := (edge d ⁻¹' A) ×ˢ (edge d ⁻¹' B)
  have closed : IsClosed P := (left.preimage regular).prod (right.preimage regular)
  obtain ⟨a,tail⟩ := tailSquare (U := Pᶜ) (closed.isOpen_compl.mem_nhdsSet.mpr (by
    rintro ⟨x,y⟩ (eq : x = y) h
    subst y
    exact disjoint_left.mp apart h.1 h.2))
  by_cases bounded : edge d ⁻¹' A ⊆ Iic a
  · exact separate left right apart a bounded
  obtain ⟨x,hit,after⟩ := not_subset.mp bounded
  apply SeparatedNhds.symm
  apply separate right left apart.symm a
  intro y member
  have later : a < x := lt_of_not_ge after
  exact mem_Iic.mpr (le_of_not_gt fun late => tail (show (x,y) ∈ Ici a ×ˢ Ici a from
    ⟨mem_Ici.mpr later.le,mem_Ici.mpr late.le⟩) ⟨hit,member⟩)

theorem exampleSpace : ∃ (X : Type) (_ : TopologicalSpace X),
    T4Space X ∧ SeparableSpace X ∧ ¬ LindelofSpace X := by
  haveI : SeparableSpace Cube := p379_l43 (A := fun _ : Index => ℕ) (by
    unfold Index
    rw [mk_toType,Ordinal.card_omega]
    exact aleph_one_le_continuum)
  obtain ⟨d,dense⟩ := exists_dense_seq Cube
  haveI := normal d
  refine ⟨↥(carrier d),inferInstance,inferInstance,SeparableSpace.of_denseRange _ (densePoints dense),?_⟩
  intro small
  exact problem_14_5_107 (edgeClosed d).LindelofSpace

end OrdinalExtension

theorem p366_l89 : ∃ (X : Type) (_ : TopologicalSpace X),
    T4Space X ∧ SeparableSpace X ∧ ¬ LindelofSpace X :=
  OrdinalExtension.exampleSpace
abbrev SeparableNormalHausdorffNotLindelof := p366_l89

theorem p366_l24 : ∃ (X : Type) (_ : TopologicalSpace X), T4Space X ∧
    ∃ S : Set X, S.Countable ∧ Dense S ∧ LindelofSpace S ∧ ¬ IsLindelof (closure S) := by
  obtain ⟨X,t,normal,small,large⟩ := p366_l89
  exact ⟨X,t,normal,p387_l50 large⟩
abbrev LindelofClosureCanFailInNormalHausdorffSpaces := p366_l24

theorem p371_l74 : ∃ (X : Type) (_ : TopologicalSpace X),
    T4Space X ∧ SeparableSpace X ∧ ¬ Chapter10.RegularParacompact X := by
  obtain ⟨X,t,normal,small,large⟩ := p366_l89
  exact ⟨X,t,normal,small,fun para => large (p366_l42 para)⟩
abbrev SeparableNormalHausdorffNotParacompact := p371_l74

end Wilansky.TopologyForAnalysis.Appendix
