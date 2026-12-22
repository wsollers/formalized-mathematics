import Wilansky.TopologyForAnalysis.Chapter03.Sequences

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter03
open Set Filter Topology Chapter02
variable {X : Type*}

section
variable [TopologicalSpace X]

abbrev p050_l12 (X : Type*) [TopologicalSpace X] := FrechetUrysohnSpace X
abbrev ClosureSequential := p050_l12

theorem p050_l13 [FirstCountableTopology X] : FrechetUrysohnSpace X := inferInstance
abbrev FirstCountableClosureSequential := @p050_l13

def p050_l17 (x : X) (N : Set X) :=
  ∀ u : Sequence X, Tendsto u atTop (𝓝 x) → ∀ᶠ n in atTop, u n ∈ N
abbrev SequentialNeighborhood := @p050_l17

theorem problem_3_1_109 : FrechetUrysohnSpace X ↔
    ∀ (x : X) (N : Set X), SequentialNeighborhood x N → N ∈ 𝓝 x := by
  constructor
  · intro frechet x N sequential
    by_contra missing
    have adherent : x ∈ closure Nᶜ := by
      rw [closure_compl,mem_compl_iff,mem_interior_iff_mem_nhds]
      exact missing
    obtain ⟨u,avoids,limit⟩ := frechet.closure_subset_seqClosure _ adherent
    obtain ⟨n,inside⟩ := (sequential u limit).exists
    exact avoids n inside
  · intro test
    constructor
    intro S x adherent
    by_contra missing
    have near : Sᶜ ∈ 𝓝 x := by
      apply test
      intro u limit
      by_contra often
      obtain ⟨φ,increasing,inside⟩ := extraction_of_frequently_atTop
        (show ∃ᶠ n in atTop, u n ∈ S from often)
      exact missing ⟨u ∘ φ,inside,limit.comp increasing.tendsto_atTop⟩
    obtain ⟨_,outside,inside⟩ := mem_closure_iff_nhds.1 adherent _ near
    exact outside inside
abbrev SequentialNeighborhoodTest := @problem_3_1_109

abbrev p050_l19 (S : Set X) := IsSeqClosed S
abbrev SequentiallyClosed := @p050_l19

def p050_l20 (U : Set X) := ∀ x ∈ U, SequentialNeighborhood x U
abbrev SequentiallyOpen := @p050_l20

abbrev p050_l21 (X : Type*) [TopologicalSpace X] := SequentialSpace X
abbrev Sequential := p050_l21

theorem sequentialComplement (S : Set X) : SequentiallyOpen Sᶜ ↔ IsSeqClosed S := by
  constructor
  · intro opened u x inside limit
    by_contra outside
    obtain ⟨n,avoids⟩ := (opened x outside u limit).exists
    exact avoids (inside n)
  · intro closed x outside u limit
    by_contra often
    obtain ⟨φ,increasing,inside⟩ := extraction_of_frequently_atTop
      (show ∃ᶠ n in atTop, u n ∈ S from often)
    exact outside (closed (x := u ∘ φ) inside (limit.comp increasing.tendsto_atTop))

theorem problem_3_1_110 : SequentialSpace X ↔ ∀ U : Set X, SequentiallyOpen U → IsOpen U := by
  constructor
  · intro sequential U opened
    apply isClosed_compl_iff.mp
    apply sequential.isClosed_of_seq
    exact (sequentialComplement Uᶜ).1 (by simpa using opened)
  · exact fun test => ⟨fun S closed => isOpen_compl_iff.mp (test _ ((sequentialComplement S).2 closed))⟩
abbrev SequentialOpenTest := @problem_3_1_110

theorem problem_3_1_204_a [FrechetUrysohnSpace X] : SequentialSpace X := inferInstance
abbrev ClosureSequentialImpliesSequential := @problem_3_1_204_a
end

abbrev ConvergenceRule (X : Type*) := Sequence X → X → Prop

def p050_l39 (rule : ConvergenceRule X) := ∀ x, rule (fun _ => x) x
abbrev ConstantLaw := @p050_l39

def p050_l40 (rule : ConvergenceRule X) := ∀ u x, rule u x →
  ∀ φ : ℕ → ℕ, StrictMono φ → rule (u ∘ φ) x
abbrev SubsequenceLaw := @p050_l40

def p050_l41 (rule : ConvergenceRule X) :=
  ∀ (rows : ℕ → Sequence X) centers x, (∀ i, rule (rows i) (centers i)) → rule centers x →
    ∃ k m : ℕ → ℕ, StrictMono k ∧ StrictMono m ∧ rule (fun i => rows (k i) (m i)) x
abbrev DiagonalLaw := @p050_l41

def p050_l46 (rule : ConvergenceRule X) := ∀ u x, ¬ rule u x →
  ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ ψ : ℕ → ℕ, StrictMono ψ → ¬ rule ((u ∘ φ) ∘ ψ) x
abbrev HereditaryFailure := @p050_l46

def p050_l48 (rule : ConvergenceRule X) (S : Set X) :=
  ∀ (u : Sequence X) x, (∀ n, u n ∈ S) → rule u x → x ∈ S
abbrev RuleClosed := @p050_l48

def problem_3_1_206_topology (rule : ConvergenceRule X) (subseq : SubsequenceLaw rule) :
    TopologicalSpace X where
  IsOpen U := RuleClosed rule Uᶜ
  isOpen_univ u _ inside _ := inside 0 trivial
  isOpen_inter U V left right u x avoids limit member := by
    by_cases often : ∃ᶠ n in atTop, u n ∉ U
    · obtain ⟨φ,increasing,outside⟩ := extraction_of_frequently_atTop often
      exact left (u ∘ φ) x outside (subseq u x limit φ increasing) member.1
    · have tail : ∀ᶠ n in atTop, u n ∈ U := by simpa [Frequently] using often
      obtain ⟨φ,increasing,inside⟩ := extraction_of_frequently_atTop tail.frequently
      exact right (u ∘ φ) x (fun n h => avoids _ ⟨inside n,h⟩)
        (subseq u x limit φ increasing) member.2
  isOpen_sUnion _ family u x avoids limit member := by
    obtain ⟨U,belongs,inside⟩ := member
    exact family U belongs u x (fun n h => avoids n ⟨U,belongs,h⟩) limit inside
abbrev RuleTopology := @problem_3_1_206_topology

theorem problem_3_1_206_closed {rule : ConvergenceRule X} (subseq : SubsequenceLaw rule)
    (S : Set X) : IsClosed[RuleTopology rule subseq] S ↔ RuleClosed rule S := by
  letI := RuleTopology rule subseq
  rw [← isOpen_compl_iff]
  change RuleClosed rule Sᶜᶜ ↔ _
  rw [compl_compl]
abbrev ClosedSetsOfRuleTopology := @problem_3_1_206_closed

theorem ruleLimit {rule : ConvergenceRule X} (subseq : SubsequenceLaw rule)
    {u : Sequence X} {x : X} (limit : rule u x) :
    Tendsto u atTop (@nhds X (RuleTopology rule subseq) x) := by
  letI := RuleTopology rule subseq
  intro N near
  obtain ⟨U,inside,opened,member⟩ := mem_nhds_iff.mp near
  apply mem_of_superset (x := u ⁻¹' U) _ (preimage_mono inside)
  change ∀ᶠ n in atTop, u n ∈ U
  by_contra missing
  obtain ⟨φ,increasing,outside⟩ := extraction_of_frequently_atTop
    (show ∃ᶠ n in atTop, u n ∉ U by simpa [Frequently] using missing)
  exact opened (u ∘ φ) x outside (subseq u x limit φ increasing) member

theorem problem_3_1_206 {rule : ConvergenceRule X} (constant : ConstantLaw rule)
    (subseq : SubsequenceLaw rule) (diagonal : DiagonalLaw rule) (failure : HereditaryFailure rule)
    (u : Sequence X) (x : X) : Tendsto u atTop (@nhds X (RuleTopology rule subseq) x) ↔ rule u x := by
  letI := RuleTopology rule subseq
  refine ⟨fun limit => ?_,ruleLimit subseq⟩
  by_contra fails
  obtain ⟨φ,increasing,excluded⟩ := failure u x fails
  let v := u ∘ φ
  let hull := fun i : ℕ => {a | ∃ row : Sequence X, (∀ n, ∃ k ≥ i, v k = row n) ∧ rule row a}
  have closed (i : ℕ) : IsClosed (hull i) := by
    apply (problem_3_1_206_closed subseq _).2
    intro centers a inside converges
    choose rows selected limits using inside
    obtain ⟨k,m,_,_,diag⟩ := diagonal rows centers a limits converges
    exact ⟨_,fun n => selected (k n) (m n),diag⟩
  have inAll (i : ℕ) : x ∈ hull i := by
    apply (closed i).mem_of_tendsto (show Tendsto v atTop (𝓝 x) from limit.comp increasing.tendsto_atTop)
    exact (eventually_ge_atTop i).mono fun n late =>
      ⟨fun _ => v n,fun _ => ⟨n,late,rfl⟩,constant _⟩
  choose rows selected limits using inAll
  obtain ⟨k,m,kInc,_,diag⟩ := diagonal rows (fun _ => x) x limits (constant x)
  choose indices bound agrees using fun n => selected (k n) (m n)
  obtain ⟨ψ,ψInc,indicesInc⟩ := strictMono_subseq_of_id_le fun n => (kInc.id_le n).trans (bound n)
  apply excluded _ indicesInc
  have same : v ∘ indices = fun n => rows (k n) (m n) := funext agrees
  exact subseq (v ∘ indices) x (same.symm ▸ diag) ψ ψInc
abbrev RecoverSequentialConvergence := @problem_3_1_206

def p049_l43 (u : Sequence ℝ) (x : ℝ) := ∀ᶠ n in atTop, |u n - x| < reciprocal n
abbrev RapidConvergence := p049_l43

theorem problem_3_1_106_a : ConstantLaw RapidConvergence := by
  intro x
  exact Eventually.of_forall fun n => by simpa using reciprocalPositive n
abbrev RapidConstants := problem_3_1_106_a

theorem problem_3_1_106_b : SubsequenceLaw RapidConvergence := by
  intro u x limit φ increasing
  exact (increasing.tendsto_atTop.eventually limit).mono fun n close =>
    close.trans_le (reciprocalDecreases.antitone (increasing.id_le n))
abbrev RapidSubsequences := problem_3_1_106_b

theorem extractRapid {u : Sequence ℝ} {x : ℝ} (ordinary : Tendsto u atTop (𝓝 x)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n, |u (φ n) - x| < reciprocal n := by
  simp only [Metric.tendsto_nhds,Real.dist_eq] at ordinary
  exact extraction_forall_of_eventually fun n => ordinary _ (reciprocalPositive n)

theorem rapidOrdinary {u : Sequence ℝ} {x : ℝ} (rapid : RapidConvergence u x) :
    Tendsto u atTop (𝓝 x) := by
  apply Metric.tendsto_nhds.2
  intro ε positive
  obtain ⟨start,small⟩ := smallReciprocal positive
  filter_upwards [rapid,eventually_ge_atTop start] with n close late
  rw [Real.dist_eq]
  exact close.trans_le ((reciprocalDecreases.antitone late).trans small.le)

theorem problem_3_1_106_c : DiagonalLaw RapidConvergence := by
  intro rows centers x each outer
  obtain ⟨k,kInc,near⟩ := extraction_forall_of_eventually
    (fun n => Metric.tendsto_nhds.1 (rapidOrdinary outer) _ (half_pos (reciprocalPositive n)))
  obtain ⟨m,mInc,close⟩ := extraction_forall_of_eventually
    (fun n => Metric.tendsto_nhds.1 (rapidOrdinary (each (k n))) _ (half_pos (reciprocalPositive n)))
  refine ⟨k,m,kInc,mInc,Eventually.of_forall fun n => ?_⟩
  rw [← Real.dist_eq]
  exact (dist_triangle _ (centers (k n)) _).trans_lt (by linarith [near n,close n])
abbrev RapidDiagonal := problem_3_1_106_c

theorem slowReciprocal : Tendsto reciprocal atTop (𝓝 0) ∧ ¬ RapidConvergence reciprocal 0 := by
  refine ⟨tendsto_one_div_add_atTop_nhds_zero_nat,fun rapid => ?_⟩
  obtain ⟨n,small⟩ := rapid.exists
  simpa [abs_of_pos (reciprocalPositive n)] using small

theorem problem_3_1_106_d : ¬ HereditaryFailure RapidConvergence := by
  intro failure
  obtain ⟨φ,increasing,excluded⟩ := failure _ _ slowReciprocal.2
  obtain ⟨ψ,later,fast⟩ := extractRapid (slowReciprocal.1.comp increasing.tendsto_atTop)
  exact excluded ψ later (Eventually.of_forall fast)
abbrev RapidFailureNotHereditary := problem_3_1_106_d

theorem problem_3_1_105 : ¬ ∃ t : TopologicalSpace ℝ, ∀ u : Sequence ℝ, ∀ x,
    Tendsto u atTop (@nhds ℝ t x) ↔ RapidConvergence u x := by
  rintro ⟨t,characterization⟩
  have finer : NaturalRealTopology ≤ t := by
    apply problem_3_1_104 (first := NaturalRealTopology) inferInstance
    intro u x ordinary
    obtain ⟨φ,increasing,fast⟩ := extractRapid ordinary
    exact ⟨φ,increasing,(characterization _ _).2 (Eventually.of_forall fast)⟩
  exact slowReciprocal.2 ((characterization _ _).1 (problem_3_1_9 finer _ _ slowReciprocal.1))
abbrev RapidRuleNotTopological := problem_3_1_105

end Wilansky.TopologyForAnalysis.Chapter03
