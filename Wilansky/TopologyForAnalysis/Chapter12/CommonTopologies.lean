import Wilansky.TopologyForAnalysis.Chapter12.CompleteQuotients
import Wilansky.TopologyForAnalysis.Chapter12.RealEndomorphisms

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter12
open Set Filter Topology TopologicalSpace

section Multiplication
variable {G H K : Type*} [Group G] [Group H] [Group K]
  [TopologicalSpace G] [TopologicalSpace H] [target : TopologicalSpace K]
  [IsTopologicalGroup G] [IsTopologicalGroup H]
  (first : G ≃* K) (second : H ≃* K)

theorem problem_12_3_201_universal
    (quotient : IsQuotientMap (fun p : G × H => first p.1 * second p.2)) :
    Continuous first ∧ Continuous second ∧
    ∀ t : TopologicalSpace K, @IsTopologicalGroup K t _ →
      @Continuous G K _ t first → @Continuous H K _ t second →
      target ≤ t := by
  refine ⟨?_, ?_, fun t law regularFirst regularSecond => ?_⟩
  · simpa [Function.comp_def] using quotient.continuous.comp
      (continuous_id.prodMk (continuous_const (y := (1 : H))))
  · simpa [Function.comp_def] using quotient.continuous.comp
      ((continuous_const (y := (1 : G))).prodMk continuous_id)
  obtain ⟨⟨coinduced_eq⟩,_⟩ := quotient
  refine coinduced_eq.le.trans ?_
  apply continuous_iff_coinduced_le.mp
  letI := t
  exact (regularFirst.comp continuous_fst).mul (regularSecond.comp continuous_snd)
abbrev MultiplicationQuotientHasCommonTopologyUniversalProperty := @problem_12_3_201_universal -- 286:60-66

theorem problem_12_3_202_necessary [T2Space K]
    (left : Continuous first) (right : Continuous second) :
    IsClosed {p : G × H | first p.1 = second p.2} :=
  isClosed_eq (left.comp continuous_fst) (right.comp continuous_snd)
abbrev SeparatedCommonTopologyForcesClosedGraph := @problem_12_3_202_necessary -- 286:67-287:4

theorem problem_12_3_202 [IsTopologicalGroup K]
    (quotient : IsQuotientMap (fun p : G × H => first p.1 * second p.2)) :
    T2Space K ↔ IsClosed {p : G × H | first p.1 = second p.2} := by
  let reverse : G × H ≃ₜ G × H := (Homeomorph.refl G).prodCongr (Homeomorph.inv H)
  have same : reverse ⁻¹' ((fun p : G × H => first p.1 * second p.2) ⁻¹' {1}) =
      {p : G × H | first p.1 = second p.2} := by
    ext ⟨x,y⟩
    change first x * second y⁻¹ = 1 ↔ first x = second y
    rw [map_inv, mul_inv_eq_one]
  rw [← same, reverse.isClosed_preimage, quotient.isClosed_preimage,
    IsTopologicalGroup.t2Space_iff_one_closed]
abbrev CommonGroupQuotientSeparatedExactlyForClosedIdentificationGraph := @problem_12_3_202 -- 286:67-287:4
end Multiplication

-- `[CommGroup K]` in place of any group because of Errata Wilansky-077.
theorem problem_12_3_201_commutative {G H K : Type*} [Group G] [Group H] [CommGroup K]
    [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace K]
    [IsTopologicalGroup G] [IsTopologicalGroup H] (first : G ≃* K) (second : H ≃* K)
    (quotient : IsQuotientMap (fun p : G × H => first p.1 * second p.2)) :
    IsTopologicalGroup K := by
  let product : G × H →* K :=
    { toFun := fun p => first p.1 * second p.2
      map_one' := by simp
      map_mul' := by intro a b; simp [mul_mul_mul_comm] }
  exact theorem_12_3_1_a (f := product) quotient
abbrev CommutativeMultiplicationQuotientIsGroupTopology := @problem_12_3_201_commutative -- 286:60-66

-- `[CommGroup K]` in place of any group because of Errata Wilansky-077.
theorem problem_12_3_202_commutative {G H K : Type*} [Group G] [Group H] [CommGroup K]
    [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace K]
    [IsTopologicalGroup G] [IsTopologicalGroup H] (first : G ≃* K) (second : H ≃* K)
    (quotient : IsQuotientMap (fun p : G × H => first p.1 * second p.2)) :
    T2Space K ↔ IsClosed {p : G × H | first p.1 = second p.2} := by
  haveI := problem_12_3_201_commutative first second quotient
  exact problem_12_3_202 first second quotient
abbrev AbelianCommonGroupTopologyClosedGraphCriterion := @problem_12_3_202_commutative -- 286:67-287:4

private def DiscreteLine := ℝ
private instance : TopologicalSpace DiscreteLine := ⊥
private instance : DiscreteTopology DiscreteLine := ⟨rfl⟩
private instance : AddCommGroup DiscreteLine := inferInstanceAs (AddCommGroup ℝ)
private def ordinary (x : DiscreteLine) : ℝ := x

private theorem openSlices {D : Type*} [TopologicalSpace D] [DiscreteTopology D] (f : D → ℝ) :
    IsOpen {p : D × ℝ | f p.1 ≠ p.2 ∨ f p.1 = 0} ∧
    IsOpen {p : ℝ × D | p.1 ≠ f p.2 ∨ p.1 = 0} := by
  have left : IsOpen {p : D × ℝ | f p.1 ≠ p.2 ∨ f p.1 = 0} := by
    apply isOpen_prod_iff.mpr
    intro a b member
    change f a ≠ b ∨ f a = 0 at member
    by_cases zero : f a = 0
    · exact ⟨{a},univ,isOpen_discrete _,isOpen_univ,rfl,mem_univ _,
        by rintro ⟨x,y⟩ ⟨rfl,_⟩; exact Or.inr zero⟩
    exact ⟨{a},{f a}ᶜ,isOpen_discrete _,isOpen_compl_singleton,rfl,
      (member.resolve_right zero).symm,by rintro ⟨x,y⟩ ⟨rfl,hy⟩; exact Or.inl (Ne.symm hy)⟩
  refine ⟨left,?_⟩
  have same : {p : ℝ × D | p.1 ≠ f p.2 ∨ p.1 = 0} =
      Prod.swap ⁻¹' {p : D × ℝ | f p.1 ≠ p.2 ∨ f p.1 = 0} := by
    ext ⟨x,y⟩
    by_cases h : x = f y
    · simp [h]
    · simp [h,Ne.symm h]
  rw [same]
  exact left.preimage continuous_swap

theorem problem_12_3_203 :
    ∃ s t : TopologicalSpace (ℝ × ℝ),
      @IsTopologicalAddGroup (ℝ × ℝ) s _ ∧ @IsTopologicalAddGroup (ℝ × ℝ) t _ ∧
      s ≤ @instTopologicalSpaceProd ℝ ℝ inferInstance inferInstance ∧
      t ≤ @instTopologicalSpaceProd ℝ ℝ inferInstance inferInstance ∧
      ¬ @IsTopologicalAddGroup (ℝ × ℝ) (s ⊔ t) _ := by
  let s : TopologicalSpace (ℝ × ℝ) := inferInstanceAs (TopologicalSpace (DiscreteLine × ℝ))
  let t : TopologicalSpace (ℝ × ℝ) := inferInstanceAs (TopologicalSpace (ℝ × DiscreteLine))
  have discrete : ⊥ ≤ (inferInstance : TopologicalSpace ℝ) := bot_le
  have usual := le_refl (inferInstance : TopologicalSpace ℝ)
  have firstLe := TopologicalSpace.prod_mono discrete usual
  have secondLe := TopologicalSpace.prod_mono usual discrete
  refine ⟨s,t,inferInstanceAs (IsTopologicalAddGroup (DiscreteLine × ℝ)),
    inferInstanceAs (IsTopologicalAddGroup (ℝ × DiscreteLine)),
    firstLe,secondLe,fun law => ?_⟩
  let U := {p : ℝ × ℝ | p.1 ≠ p.2 ∨ p.1 = 0}
  have separate : @IsOpen (ℝ × ℝ) (s ⊔ t) U := isOpen_sup.mpr (openSlices ordinary)
  have zero : Continuous (fun _ : ℝ => (0 : DiscreteLine)) := continuous_const
  have v := zero.prodMk (continuous_id (X := ℝ))
  have h := (continuous_id (X := ℝ)).prodMk zero
  have vertical : @Continuous ℝ (ℝ × ℝ) _ s (fun x => (0,x)) := v
  have horizontal : @Continuous ℝ (ℝ × ℝ) _ t (fun x => (x,0)) := h
  letI : TopologicalSpace (ℝ × ℝ) := s ⊔ t
  haveI : IsTopologicalAddGroup (ℝ × ℝ) := law
  have diagonal : @Continuous ℝ (ℝ × ℝ) _ (s ⊔ t) (fun x => (x,x)) := by
    have up := continuous_le_rng (show s ≤ s ⊔ t from le_sup_left) vertical
    have across := continuous_le_rng (show t ≤ s ⊔ t from le_sup_right) horizontal
    have sum := up.add across
    change @Continuous ℝ (ℝ × ℝ) _ (s ⊔ t) (fun x => (0,x) + (x,0)) at sum
    simpa [Prod.mk_add_mk] using sum
  have singleton : IsOpen ({0} : Set ℝ) := by
    simpa [U,Set.preimage] using separate.preimage diagonal
  exact not_isOpen_singleton 0 singleton
abbrev SeparatelyOpenIntersectionCanFailJointAdditionDespiteHausdorffLowerBound := problem_12_3_203 -- 287:5-8

end Wilansky.TopologyForAnalysis.Chapter12
