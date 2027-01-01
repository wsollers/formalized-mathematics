import Wilansky.TopologyForAnalysis.Chapter06.Products
import Wilansky.TopologyForAnalysis.Chapter05.ConvexDomains
import Mathlib.Topology.Instances.CantorSet
import Mathlib.Topology.Perfect
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Real.OfDigits

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter06
open Set Function Topology TopologicalSpace Filter
variable {I D : Type*} {A : I → Type*} [∀ i, TopologicalSpace (A i)]

theorem problem_6_4_6_a
    (observable : ∀ i, ∃ U : Set (A i), IsOpen U ∧ U.Nonempty ∧ U ≠ univ)
    [FirstCountableTopology (∀ i, A i)] : Countable I := by
  choose U opened inhabited proper using observable
  choose point member using inhabited
  obtain ⟨V,basis⟩ := (𝓝 point).exists_antitone_basis
  let exceptional (n : ℕ) := {i | eval i '' interior (V n) ≠ univ}
  have finite (n : ℕ) : (exceptional n).Finite :=
    theorem_6_4_4 isOpen_interior ⟨point,mem_interior_iff_mem_nhds.mpr (basis.mem n)⟩
  apply countable_univ_iff.mp
  apply (countable_iUnion fun n => (finite n).countable).mono
  intro i _
  obtain ⟨n,inside⟩ := basis.mem_iff.mp
    (((opened i).preimage (continuous_apply i)).mem_nhds (member i))
  refine mem_iUnion.mpr ⟨n,fun full => proper i (eq_univ_of_univ_subset ?_)⟩
  rw [← full]
  exact image_subset_iff.mpr (interior_subset.trans inside)
abbrev FirstCountabilityBoundsObservableFactors := @problem_6_4_6_a

theorem problem_6_4_6_b [∀ i, PseudoMetrizableSpace (A i)]
    [FirstCountableTopology (∀ i, A i)] : PseudoMetrizableSpace (∀ i, A i) := by
  classical
  by_cases inhabited : Nonempty (∀ i, A i)
  · let J := {i // ∃ U : Set (A i), IsOpen U ∧ U.Nonempty ∧ U ≠ univ}
    let base := Classical.choice inhabited
    let restrict : (∀ i, A i) → ∀ j : J, A j.val := fun x j => x j.val
    let extend : (∀ j : J, A j.val) → ∀ i, A i :=
      fun x i => if h : ∃ U : Set (A i), IsOpen U ∧ U.Nonempty ∧ U ≠ univ
        then x ⟨i,h⟩ else base i
    have retract : LeftInverse restrict extend := by
      intro x
      funext j
      obtain ⟨i,active⟩ := j
      simp [restrict,extend,active]
    have restrictionContinuous : Continuous restrict := continuous_pi fun j => continuous_apply j.val
    have continuous : Continuous extend := by
      apply continuous_pi
      intro i
      unfold extend
      split <;> first | exact continuous_const | exact continuous_apply _
    have embedding := retract.isEmbedding restrictionContinuous continuous
    haveI := embedding.isInducing.firstCountableTopology
    haveI : Countable J := problem_6_4_6_a (A := fun j : J => A j.val)
      (fun j => j.property)
    haveI : PseudoMetrizableSpace (∀ j : J, A j.val) :=
      theorem_6_4_2_a (A := fun j : J => A j.val)
    apply IsInducing.pseudoMetrizableSpace (f := restrict)
    refine ⟨le_antisymm restrictionContinuous.le_induced ?_⟩
    apply le_iInf
    intro i
    letI : TopologicalSpace (∀ i, A i) := induced restrict Pi.topologicalSpace
    apply continuous_iff_le_induced.mp
    by_cases active : ∃ U : Set (A i), IsOpen U ∧ U.Nonempty ∧ U ≠ univ
    · have coordinate : Continuous (fun x : ∀ j : J, A j.val => x ⟨i,active⟩) :=
        continuous_apply _
      exact coordinate.comp (show Continuous restrict from continuous_induced_dom)
    apply continuous_def.mpr
    intro U opened
    rcases U.eq_empty_or_nonempty with rfl | nonempty
    · simp
    rw [show U = univ from Classical.byContradiction fun proper => active ⟨U,opened,nonempty,proper⟩]
    simp
  haveI : IsEmpty (∀ i, A i) := not_nonempty_iff.mp inhabited
  infer_instance
abbrev FirstCountableProductPseudometrizable := @problem_6_4_6_b

theorem p111_l16 : (∀ i : ℝ, @PseudoMetrizableSpace (ℝ → ℝ)
    (WeakBy (eval i : (ℝ → ℝ) → ℝ))) ∧ ¬ PseudoMetrizableSpace (ℝ → ℝ) := by
  refine ⟨fun i => ?_, fun compatible => ?_⟩
  · letI := WeakBy (eval i : (ℝ → ℝ) → ℝ)
    exact (IsInducing.induced (eval i : (ℝ → ℝ) → ℝ)).pseudoMetrizableSpace
  exact not_countable (problem_6_4_6_a (A := fun _ : ℝ => ℝ)
    (fun _ => ⟨Ioi 0,isOpen_Ioi,⟨1,mem_Ioi.mpr zero_lt_one⟩,fun full =>
      lt_irrefl (0:ℝ) (show (0:ℝ) ∈ Ioi 0 by rw [full]; trivial)⟩))
abbrev UncountableSupNeedNotBePseudometrizable := p111_l16

theorem singletonNotOpen [Infinite I] [∀ i, Nontrivial (A i)] (x : ∀ i, A i) :
    ¬ IsOpen {x} := by
  intro opened
  have finite := theorem_6_4_4 opened (singleton_nonempty x)
  apply Set.infinite_univ (α := I)
  apply finite.subset
  intro i _ full
  obtain ⟨y,different⟩ := exists_ne (x i)
  have : y ∈ eval i '' ({x} : Set (∀ i, A i)) := by rw [full]; trivial
  exact different (by simpa [eval] using this)

theorem problem_6_4_101_a [Infinite I] [∀ i, Nontrivial (A i)] :
    ¬ DiscreteTopology (∀ i, A i) := by
  intro discrete
  let x := fun i => Classical.choice (inferInstance : Nonempty (A i))
  exact singletonNotOpen x (isOpen_discrete _)
abbrev InfiniteNontrivialProductNotDiscrete := @problem_6_4_101_a
theorem problem_6_4_101_b [∀ i, DiscreteTopology (A i)] (F : Filter D)
    (u : D → ∀ i, A i) (x : ∀ i, A i) :
    Tendsto u F (𝓝 x) ↔ ∀ i, ∀ᶠ d in F, u d i = x i := by
  simp only [tendsto_pi_nhds,nhds_discrete,tendsto_pure]
abbrev EachDiscreteCoordinateEventuallyFixed := @problem_6_4_101_b

theorem p121_l30_counterexample :
    ∃ u : ℕ → ℝ, (∀ n, u n ∈ Ico (0:ℝ) 1) ∧ Tendsto u atTop (𝓝 (1/10)) ∧
      ∀ n, Real.digits (u n) 10 0 ≠ Real.digits (1/10) 10 0 := by
  let u (n : ℕ) := (1 - 1 / ((n : ℝ) + 1)) / 10
  have below (n : ℕ) : u n * 10 < 1 := by
    have positive : 0 < 1 / ((n : ℝ) + 1) := by positivity
    unfold u; linarith
  refine ⟨u,fun n => ⟨?_,by linarith [below n]⟩,?_,fun n => ?_⟩
  · have bound : 1 / ((n : ℝ) + 1) ≤ 1 := (div_le_iff₀ (by positivity)).mpr
      (by linarith [Nat.cast_nonneg (α := ℝ) n])
    unfold u; linarith
  · simpa [u] using ((tendsto_const_nhds (x := (1:ℝ))).sub
      tendsto_one_div_add_atTop_nhds_zero_nat).div_const 10
  have first : ⌊u n * 10⌋₊ = 0 := Nat.floor_eq_zero.mpr (below n)
  norm_num [Real.digits,first] <;> decide
abbrev DecimalBreakAtOneTenth := p121_l30_counterexample

-- The limit is not a breakpoint of the digit because of Errata Wilansky-028.
theorem p121_l30_corrected {u : ℕ → ℝ} {x : ℝ} (limit : Tendsto u atTop (𝓝 x))
    (k : ℕ) (interior : ∃ a : ℕ, x * 10^(k+1) ∈ Ioo (a : ℝ) (a+1 : ℝ)) :
    ∀ᶠ n in atTop, Real.digits (u n) 10 k = Real.digits x 10 k := by
  obtain ⟨a,inside⟩ := interior
  filter_upwards [(limit.mul_const (10^(k+1))).eventually (isOpen_Ioo.mem_nhds inside)]
    with n bounds
  have atLimit := Nat.floor_eq_on_Ico a _ (Ioo_subset_Ico_self inside)
  have atTerm := Nat.floor_eq_on_Ico a _ (Ioo_subset_Ico_self bounds)
  simp only [Real.digits,Nat.cast_ofNat,atTerm,atLimit]
abbrev StableDecimalAwayFromBreaks := @p121_l30_corrected
theorem problem_6_4_102 [∀ i, DiscreteTopology (A i)] :
    @DiscreteTopology (∀ i, A i) (BoxTopology A) := by
  letI := BoxTopology A
  apply discreteTopology_iff_isOpen_singleton.mpr
  intro x
  exact isOpen_generateFrom_of_mem ⟨fun i => {x i},fun i => isOpen_discrete _,
    (univ_pi_singleton x).symm⟩
abbrev DiscreteFactorsGiveDiscreteBox := @problem_6_4_102

abbrev problem_6_4_103 := cantorSetHomeomorphNatToBool.symm
abbrev BinaryTernaryHomeomorphism := problem_6_4_103
theorem p121_l36 (digits : ℕ → Bool) :
    (problem_6_4_103 digits).val = @Real.ofDigits 3 (fun n => if digits n then 2 else 0) := by
  change @Real.ofDigits 3 (fun n => cond (digits n) 2 0) = _
  congr 1
  funext n
  cases digits n <;> rfl
abbrev TernaryZeroTwoFormula := p121_l36

theorem problem_6_4_201_b : Perfect cantorSet := by
  refine ⟨isClosed_cantorSet,preperfect_iff_nhds.mpr ?_⟩
  intro x member N near
  let code := cantorSetHomeomorphNatToBool ⟨x,member⟩
  let decode := (Subtype.val : cantorSet → ℝ) ∘ problem_6_4_103
  have decoded : decode code = x := by simp [code,decode,problem_6_4_103]
  have regular : Continuous decode := continuous_subtype_val.comp problem_6_4_103.continuous
  have pulled : decode ⁻¹' N ∈ 𝓝 code := regular.continuousAt (x := code) (by rwa [decoded])
  obtain ⟨indices,finite,inside⟩ := p119_l36 pulled
  obtain ⟨i,absent⟩ := finite.exists_notMem
  let other := update code i (!(code i))
  have diff : other ≠ code := fun same => by
    have test := congrFun same i
    simp [other] at test
  have inN : decode other ∈ N := inside other fun j hj =>
    update_of_ne (show j ≠ i by rintro rfl; exact absent hj) _ _
  have different : decode other ≠ x := fun same =>
    diff (problem_6_4_103.injective (Subtype.ext (same.trans decoded.symm)))
  exact ⟨decode other,⟨inN,(problem_6_4_103 other).property⟩,different⟩
abbrev CantorSetPerfect := problem_6_4_201_b

theorem problem_6_4_205 : Chapter05.Homogeneous cantorSet := by
  intro x y
  let code := cantorSetHomeomorphNatToBool
  let flip (i : ℕ) : Bool ≃ₜ Bool :=
    { toEquiv := Equiv.swap (code x i) (code y i)
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
  refine ⟨code.trans ((Homeomorph.piCongrRight flip).trans code.symm),?_⟩
  have same : Homeomorph.piCongrRight flip (code x) = code y := by
    funext i
    exact Equiv.swap_apply_left _ _
  simp [same]
abbrev CantorHomogeneous := problem_6_4_205

end Wilansky.TopologyForAnalysis.Chapter06
