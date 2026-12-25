import Wilansky.TopologyForAnalysis.Chapter06.Separation
import Wilansky.TopologyForAnalysis.Chapter05.TangentDisks

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter06
open Set Topology TopologicalSpace Chapter02 Chapter05 Cardinal

abbrev squareTopology (t : TopologicalSpace ℝ) := @instTopologicalSpaceProd ℝ ℝ t t
def fallingLine := {p : ℝ × ℝ | p.2 = -p.1}
abbrev lowerPlane := squareTopology RightHalfOpenTopology
abbrev upperPlane := squareTopology leftHalfOpen

theorem example_6_7_3_a : @T4Space ℝ RightHalfOpenTopology ∧
    @LindelofSpace ℝ RightHalfOpenTopology ∧ @SeparableSpace (ℝ × ℝ) lowerPlane := by
  letI : TopologicalSpace ℝ := RightHalfOpenTopology
  letI := example_5_3_1_b
  exact ⟨example_5_3_2.1,example_5_3_2.2,inferInstance⟩
abbrev SorgenfreySquareSeparable := example_6_7_3_a

private theorem closedLine : IsClosed fallingLine :=
  isClosed_eq continuous_snd continuous_fst.neg

theorem example_6_7_3_b : IsClosed[lowerPlane] fallingLine ∧
    @IsDiscrete _ lowerPlane fallingLine := by
  refine ⟨closedLine.mono (problem_6_4_2 p044_l13.le p044_l13.le),?_⟩
  letI : TopologicalSpace ℝ := RightHalfOpenTopology
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro p member
  refine ⟨_,(p044_l09 p.1 (p.1+1)).2.prod (p044_l09 p.2 (p.2+1)).2,
    Subset.antisymm ?_ (singleton_subset_iff.mpr
      ⟨⟨⟨le_rfl,lt_add_one _⟩,le_rfl,lt_add_one _⟩,member⟩)⟩
  rintro q ⟨⟨first,second⟩,same⟩
  change p.2 = -p.1 at member
  change q.2 = -q.1 at same
  exact Prod.ext (by linarith [first.1,second.1]) (by linarith [first.1,second.1])
abbrev SorgenfreyAntidiagonalClosedDiscrete := example_6_7_3_b

theorem example_6_7_3_c : ¬ @NormalSpace (ℝ × ℝ) lowerPlane := by
  letI : TopologicalSpace (ℝ × ℝ) := lowerPlane
  letI := example_6_7_3_a.2.2
  intro normal
  have bound := example_5_3_3_bound example_6_7_3_b.1 example_6_7_3_b.2
  let inject (x : ℝ) : fallingLine := ⟨(x,-x),rfl⟩
  have unique : Function.Injective inject := fun _ _ same =>
    congrArg (fun point : fallingLine => point.val.1) same
  exact bound.not_ge (mk_real ▸ mk_le_of_injective unique)
abbrev SorgenfreySquareNotNormal := example_6_7_3_c
theorem example_6_7_3_d : ¬ @LindelofSpace (ℝ × ℝ) lowerPlane := by
  letI : TopologicalSpace ℝ := RightHalfOpenTopology
  letI := example_5_3_2.1
  intro lindelof
  exact example_6_7_3_c theorem_5_3_5.1
abbrev SorgenfreySquareNotLindelof := example_6_7_3_d

theorem problem_6_7_106 :
    lowerPlane ⊔ upperPlane < (inferInstance : TopologicalSpace (ℝ × ℝ)) := by
  have comparison : leftHalfOpen ≤ (inferInstance : TopologicalSpace ℝ) :=
    le_sup_right.trans problem_6_2_103_b.le
  refine lt_of_le_not_ge (sup_le (problem_6_4_2 p044_l13.le p044_l13.le)
    (problem_6_4_2 comparison comparison)) ?_
  let punctured := fallingLine \ {(0,0)}
  have first : IsClosed[lowerPlane] punctured := by
    letI : TopologicalSpace (ℝ × ℝ) := lowerPlane
    exact isClosed_of_subset_discrete_closed diff_subset example_6_7_3_b.2 example_6_7_3_b.1
  have second : IsClosed[upperPlane] punctured := by
    have mirror : Continuous[leftHalfOpen,RightHalfOpenTopology] (fun x : ℝ => -x) :=
      continuous_induced_dom
    have reflect : Continuous[upperPlane,lowerPlane] (fun p : ℝ × ℝ => (-p.1,-p.2)) :=
      @Continuous.prodMap ℝ ℝ ℝ ℝ RightHalfOpenTopology RightHalfOpenTopology
        leftHalfOpen leftHalfOpen _ _ mirror mirror
    convert @IsClosed.preimage _ _ upperPlane lowerPlane _ reflect punctured first using 1
    ext p
    simp [punctured,fallingLine,Prod.ext_iff]
    intro _
    constructor <;> intro h <;> linarith
  intro reverse
  have ordinary : IsClosed punctured := isOpen_compl_iff.mp
    (reverse _ (isOpen_sup.mpr ⟨first.isOpen_compl,second.isOpen_compl⟩))
  have pulled := ordinary.preimage (continuous_id.prodMk continuous_id.neg)
  have singleton : IsOpen ({0} : Set ℝ) := by
    convert pulled.isOpen_compl using 1
    ext x
    simp [punctured,fallingLine,Prod.ext_iff]
  exact not_isOpen_singleton (0:ℝ) singleton
abbrev CommonOppositePlaneOpensStrictlyFiner := problem_6_7_106
theorem problem_6_7_105 : ∃ a b c d : TopologicalSpace ℝ,
    @instTopologicalSpaceProd ℝ ℝ (a ⊔ b) (c ⊔ d) ≠
    @instTopologicalSpaceProd ℝ ℝ a c ⊔ @instTopologicalSpaceProd ℝ ℝ b d := by
  refine ⟨RightHalfOpenTopology,leftHalfOpen,RightHalfOpenTopology,leftHalfOpen,?_⟩
  rw [problem_6_2_103_b]
  exact problem_6_7_106.ne'
abbrev ProductDoesNotPreserveCommonOpens := problem_6_7_105

theorem problem_6_7_122_a : RightHalfOpenTopology ⊓ leftHalfOpen = ⊥ :=
  problem_6_2_103_a
abbrev OppositeHalfOpenDiagonalDiscrete := problem_6_7_122_a
theorem problem_6_7_122_b : ¬ @SeparableSpace ℝ (RightHalfOpenTopology ⊓ leftHalfOpen) := by
  rw [problem_6_7_122_a]
  letI : TopologicalSpace ℝ := ⊥
  haveI : DiscreteTopology ℝ := ⟨rfl⟩
  exact fun small => not_countable (separableSpace_iff_countable.mp small)
abbrev OppositeHalfOpenSupNotSeparable := problem_6_7_122_b
theorem problem_6_7_210 : @LindelofSpace ℝ RightHalfOpenTopology ∧
    @T2Space ℝ RightHalfOpenTopology ∧ @IsGδ _ lowerPlane (diagonal ℝ) ∧
    ¬ @SecondCountableTopology ℝ RightHalfOpenTopology :=
  ⟨example_5_3_2.2,t2Space_antitone p044_l13.le inferInstance,
    @IsGδ.preimage (ℝ × ℝ) (ℝ × ℝ) lowerPlane inferInstance id (diagonal ℝ)
      (continuous_id_of_le (problem_6_4_2 p044_l13.le p044_l13.le)) isClosed_diagonal.isGδ,
    example_5_3_1_c⟩
abbrev LindelofGDeltaDiagonalWithoutCountableBasis := problem_6_7_210

end Wilansky.TopologyForAnalysis.Chapter06
