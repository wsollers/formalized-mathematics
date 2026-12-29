import Wilansky.TopologyForAnalysis.Chapter06.CofinitePoints
import Mathlib.Analysis.Real.Cardinality
import Mathlib.SetTheory.Cardinal.Arithmetic

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter06
open Set Topology Filter TopologicalSpace Chapter02 Chapter03 Cardinal
open scoped Cardinal

private theorem ordinaryPatch {x : ℝ} {U : Set ℝ} (near : U ∈ @nhds ℝ refinedReal x) :
    ∃ V : Set ℝ, IsOpen V ∧ x ∈ V ∧ (V \ U).Countable := by
  have neighborhoods : @nhds ℝ refinedReal x =
      @nhds ℝ (CocountableTopology ℝ) x ⊓ 𝓝 x :=
    @nhds_inf ℝ (CocountableTopology ℝ) inferInstance x
  rw [neighborhoods,mem_inf_iff] at near
  obtain ⟨A,first,B,second,rfl⟩ := near
  obtain ⟨W,small,opened,member⟩ := (@mem_nhds_iff ℝ (CocountableTopology ℝ) _ _).mp first
  obtain ⟨V,inside,ordinary,contains⟩ := mem_nhds_iff.mp second
  refine ⟨V,ordinary,contains,(opened ⟨x,member⟩).mono ?_⟩
  exact fun _ missed present => missed.2 ⟨small present,inside missed.1⟩

private theorem ordinaryLarge {V : Set ℝ} {x : ℝ} (opened : IsOpen V) (member : x ∈ V) :
    ¬ V.Countable := by
  obtain ⟨a,b,⟨left,right⟩,inside⟩ := mem_nhds_iff_exists_Ioo_subset.mp (opened.mem_nhds member)
  exact fun small => (left.trans right).not_ge (Real.Ioo_countable_iff.mp (small.mono inside))

private theorem coSmall {E : Set ℝ} (small : E.Countable) : IsOpen[refinedReal] Eᶜ :=
  (inf_le_left : refinedReal ≤ CocountableTopology ℝ) _ (fun _ => by rw [compl_compl]; exact small)

theorem problem_6_2_110_d (x : ℝ) : ¬ @FirstCountableAt ℝ refinedReal x := by
  intro countable
  letI : (@nhds ℝ refinedReal x).IsCountablyGenerated := countable
  obtain ⟨U,basis⟩ := (@nhds ℝ refinedReal x).exists_antitone_basis
  have choice (n : ℕ) : ∃ y ∈ U n, y ≠ x := by
    obtain ⟨V,opened,member,small⟩ := ordinaryPatch (basis.mem n)
    by_contra! unique
    apply ordinaryLarge opened member
    exact (small.union (countable_singleton x)).mono fun y inside =>
      (em (y ∈ U n)).elim (fun hy => Or.inr (unique y hy)) (fun hy => Or.inl ⟨inside,hy⟩)
  choose select belongs different using choice
  have outside : x ∈ (range select)ᶜ := by rintro ⟨n,equal⟩; exact different n equal
  obtain ⟨n,inside⟩ := basis.mem_iff.mp
    (@IsOpen.mem_nhds ℝ refinedReal _ _ (coSmall (countable_range select)) outside)
  exact inside (belongs n) (mem_range_self n)
abbrev NoCountableBasisAfterCocountableRefinement := problem_6_2_110_d

theorem problem_6_2_205_a : ¬ @RegularSpace ℝ refinedReal := by
  intro regular
  obtain ⟨x,irrational⟩ := dense_irrational.nonempty
  let Q := range ((↑) : ℚ → ℝ)
  obtain ⟨F,near,closed,inside⟩ := @exists_mem_nhds_isClosed_subset ℝ refinedReal regular x Qᶜ
    (@IsOpen.mem_nhds ℝ refinedReal _ _ (coSmall (countable_range _)) irrational)
  obtain ⟨V,opened,member,small⟩ := ordinaryPatch near
  obtain ⟨y,contains,rational⟩ := (show Dense Q from Rat.denseRange_cast).inter_open_nonempty
    V opened ⟨x,member⟩
  have excluded : y ∈ Fᶜ := fun present => inside present rational
  obtain ⟨W,other,center,few⟩ := ordinaryPatch
    (@IsOpen.mem_nhds ℝ refinedReal _ _ (@IsClosed.isOpen_compl ℝ refinedReal F closed) excluded)
  apply ordinaryLarge (opened.inter other) (show y ∈ V ∩ W from ⟨contains,center⟩)
  exact (small.union few).mono fun z both => (em (z ∈ F)).elim
    (fun present => Or.inr ⟨both.2,not_not.mpr present⟩) (fun absent => Or.inl ⟨both.1,absent⟩)
abbrev CocountableRefinementNotRegular := problem_6_2_205_a

theorem problem_6_2_205_b : ¬ @NormalSpace ℝ refinedReal := by
  have separated : @T2Space ℝ refinedReal := t2Space_antitone inf_le_right (inferInstance : T2Space ℝ)
  letI := refinedReal
  intro normal
  exact problem_6_2_205_a inferInstance
abbrev CocountableRefinementNotNormal := problem_6_2_205_b

theorem refinedRealLindelof (S : Set ℝ) : @IsLindelof ℝ refinedReal S := by
  refine @isLindelof_of_countable_subcover ℝ refinedReal S ?_
  intro ι U opened cover
  choose index member using fun x : S => mem_iUnion.mp (cover x.property)
  choose V ordinary contains few using fun x =>
    ordinaryPatch (@IsOpen.mem_nhds ℝ refinedReal _ _ (opened (index x)) (member x))
  obtain ⟨J,small,reduced⟩ := (HereditarilyLindelofSpace.isLindelof S).elim_countable_subcover
    V ordinary (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,contains ⟨x,hx⟩⟩)
  let missed := ⋃ x ∈ J, V x \ U (index x)
  have sparse : missed.Countable := small.biUnion fun x _ => few x
  let residual := (Subtype.val : S → ℝ) ⁻¹' missed
  have fewLeft : residual.Countable := sparse.preimage Subtype.val_injective.injOn
  refine ⟨index '' (J ∪ residual),(small.union fewLeft).image index,fun y hy => ?_⟩
  obtain ⟨x,chosen,inPatch⟩ := mem_iUnion₂.mp (reduced hy)
  by_cases belongs : y ∈ U (index x)
  · exact mem_iUnion₂.mpr ⟨_,mem_image_of_mem index (Or.inl chosen),belongs⟩
  have skipped : (⟨y,hy⟩ : S) ∈ residual := mem_iUnion₂.mpr ⟨x,chosen,inPatch,belongs⟩
  exact mem_iUnion₂.mpr ⟨_,mem_image_of_mem index (Or.inr skipped),member ⟨y,hy⟩⟩

theorem problem_6_2_205_c : @LindelofSpace ℝ refinedReal :=
  @LindelofSpace.mk ℝ refinedReal (refinedRealLindelof univ)
abbrev CocountableRefinementLindelof := problem_6_2_205_c

variable {X : Type*} [t : TopologicalSpace X]
def problem_6_2_203_def (X : Type*) [TopologicalSpace X] :=
  sInf {κ : Cardinal | ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧ #U = κ}
abbrev DispersionCharacter := problem_6_2_203_def

theorem problem_6_2_203 [T0Space X] [Nonempty X] :
    @DispersionCharacter X (t ⊓ .cofinite) = DispersionCharacter X := by
  have existsOpen (u : TopologicalSpace X) :
      {κ : Cardinal | ∃ U : Set X, IsOpen[u] U ∧ U.Nonempty ∧ #U = κ}.Nonempty :=
    ⟨_,univ,@isOpen_univ _ u,univ_nonempty,rfl⟩
  apply le_antisymm
  · apply le_csInf (existsOpen t)
    rintro _ ⟨U,opened,inhabited,rfl⟩
    exact csInf_le (OrderBot.bddBelow _) ⟨U,(inf_le_left : t ⊓ .cofinite ≤ t) _ opened,inhabited,rfl⟩
  apply le_csInf (existsOpen (t ⊓ .cofinite))
  rintro _ ⟨U,opened,⟨x,member⟩,rfl⟩
  have near := @IsOpen.mem_nhds X (t ⊓ .cofinite) x U opened member
  rw [@nhds_inf X t .cofinite x,mem_inf_iff] at near
  obtain ⟨A,first,B,second,rfl⟩ := near
  obtain ⟨V,inside,ordinary,contains⟩ := mem_nhds_iff.mp first
  obtain ⟨W,within,cofinite,atPoint⟩ := (@mem_nhds_iff X .cofinite _ _).mp second
  have finite : Wᶜ.Finite :=
    ((example_2_1_3 _).mp cofinite).resolve_left (show W.Nonempty from ⟨x,atPoint⟩).ne_empty
  rcases V.finite_or_infinite with small | large
  · obtain ⟨y,_,isolated⟩ := exists_isOpen_singleton_of_isOpen_finite small ⟨x,contains⟩ ordinary
    have bound : DispersionCharacter X ≤ #({y} : Set X) :=
      csInf_le (OrderBot.bddBelow _) ⟨_,isolated,singleton_nonempty _,rfl⟩
    rw [mk_singleton,← mk_singleton x] at bound
    exact bound.trans (mk_le_mk_of_subset (singleton_subset_iff.mpr member))
  have lower : DispersionCharacter X ≤ #V :=
    csInf_le (OrderBot.bddBelow _) ⟨V,ordinary,⟨x,contains⟩,rfl⟩
  let removed := V \ W
  have size : ℵ₀ ≤ #V := le_of_not_gt fun h => large (lt_aleph0_iff_set_finite.mp h)
  have tiny : #removed < #V := (finite.subset (show removed ⊆ Wᶜ from fun _ h => h.2)).lt_aleph0.trans_le size
  have same : #(V \ removed : Set X) = #V :=
    eq_of_add_eq_of_aleph0_le (by rw [add_comm,mk_sdiff_add_mk (show removed ⊆ V from sdiff_subset)]) tiny size
  refine lower.trans (same.ge.trans (mk_le_mk_of_subset ?_))
  exact fun _ h => ⟨inside h.1,within (Classical.byContradiction fun absent => h.2 ⟨h.1,absent⟩)⟩
abbrev CofiniteJoinPreservesDispersion := @problem_6_2_203

end Wilansky.TopologyForAnalysis.Chapter06
