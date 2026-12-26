import Wilansky.TopologyForAnalysis.Chapter14.Plank

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter14
open Set Filter Topology TopologicalSpace OnePoint Chapter04 Chapter07 Chapter08
local notation "W" => CountableOrdinals
local instance : LocallyCompactSpace W := p339_l50.1
local instance : NoncompactSpace W := not_compactSpace_iff.mp p339_l50.2.2
local instance : LocallyCompactSpace Plank := p342_l34.2.2

def longEdge := {p : Plank | p.val.1 = ∞}
def shortEdge := {p : Plank | p.val.2 = ∞}
theorem shortEdgeRange : shortEdge = range rim := by
  ext p
  constructor
  · intro hit
    have away : p.val.1 ≠ ∞ := fun first => p.property (Prod.ext first hit)
    obtain ⟨n,eq⟩ := ne_infty_iff_exists.mp away
    exact ⟨n,Subtype.ext (Prod.ext eq (Eq.symm hit))⟩
  rintro ⟨n,rfl⟩
  rfl
theorem problem_14_6_2 : IsClosed shortEdge ∧ IsDiscrete shortEdge := by
  refine ⟨isClosed_singleton.preimage (continuous_snd.comp continuous_subtype_val),?_⟩
  rw [shortEdgeRange]
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  rintro _ ⟨n,rfl⟩
  have opened : IsOpen ({(n : OnePoint ℕ)} : Set (OnePoint ℕ)) := by
    simpa using OnePoint.isOpenMap_coe _ (isOpen_discrete ({n} : Set ℕ))
  refine ⟨_,opened.preimage (continuous_fst.comp continuous_subtype_val),
    Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨rfl,mem_range_self n⟩)⟩
  rintro _ ⟨equal,⟨m,rfl⟩⟩
  exact congrArg rim (OnePoint.coe_injective equal)
abbrev ShortEdgeClosedDiscrete := problem_14_6_2 -- 343:8-9 | The top row is closed and isolated one column at a time.

theorem problem_14_6_201 : IsClosed longEdge ∧ IsClosed shortEdge ∧ Disjoint longEdge shortEdge ∧
    ¬ SeparatedNhds longEdge shortEdge := by
  refine ⟨isClosed_singleton.preimage (continuous_fst.comp continuous_subtype_val),
    problem_14_6_2.1,disjoint_left.mpr (fun p left right => p.property (Prod.ext left right)),?_⟩
  rintro ⟨U,V,openU,openV,left,right,apart⟩
  have far (n : ℕ) : ∃ a : W, ∀ x > a, atHeight x n ∈ V := by
    have inside := (columnContinuous n).continuousAt.preimage_mem_nhds
      (openV.mem_nhds (right (show column n ∞ ∈ shortEdge from rfl)))
    obtain ⟨K,⟨_,compact⟩,outside⟩ :=
      hasBasis_coclosedCompact.mem_iff.mp (OnePoint.tendsto_coe_infty inside)
    obtain ⟨a,upper⟩ := problem_14_5_105 compact
    exact ⟨a,fun _ above => outside fun hit => above.not_ge (upper hit)⟩
  choose bound large using far
  obtain ⟨a,upper,_⟩ := lemma_14_5_1 bound
  have limit := ((heightContinuous (nextOrdinal a)).tendsto ∞).comp naturalEndpoint
  obtain ⟨n,hit⟩ := (limit.eventually (openU.mem_nhds
    (left (show atHeight (nextOrdinal a) ∞ ∈ longEdge from rfl)))).exists
  exact disjoint_left.mp apart hit (large n _ ((upper (mem_range_self n)).trans_lt (belowNext a)))
abbrev PlankEdgesInseparable := problem_14_6_201 -- 343:23-25 | Bound the countably many column cutoffs, then approach the other edge along one higher level.
theorem problem_14_6_4 : ¬ NormalSpace Plank :=
  fun normal => problem_14_6_201.2.2.2 (normal.normal _ _
    problem_14_6_201.1 problem_14_6_201.2.1 problem_14_6_201.2.2.1)
abbrev PlankNonnormal := problem_14_6_4 -- 343:13-15 | The closed edges obstruct normality.
theorem p343_l03 : NormalSpace ClosedPlank ∧ IsOpen Plank ∧
    LocallyCompactSpace Plank ∧ T2Space Plank ∧ ¬ NormalSpace Plank :=
  ⟨inferInstance,p342_l34.1,p342_l34.2.2,inferInstance,problem_14_6_4⟩
abbrev NonnormalOpenSubspaceOfNormalCompactSpace := p343_l03 -- 342:59-343:5 | A locally compact Hausdorff open subspace of a compact normal space need not be normal.

def parityReal (n : ℕ) : ℝ := if n % 2 = 0 then 0 else 1
theorem alternatingHasNoLimit (a : ℝ) : ¬ Tendsto parityReal atTop (𝓝 a) := by
  intro limit
  have even := limit.comp (show StrictMono (fun n : ℕ => 2*n) by intro i j lt; dsimp; omega).tendsto_atTop
  have odd := limit.comp (show StrictMono (fun n : ℕ => 2*n+1) by intro i j lt; dsimp; omega).tendsto_atTop
  have zero : (0 : ℝ) = a := tendsto_nhds_unique tendsto_const_nhds (by
    simpa [Function.comp_def,parityReal,Nat.mul_mod] using even :
      Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 a))
  have one : (1 : ℝ) = a := tendsto_nhds_unique tendsto_const_nhds (by
    simpa [Function.comp_def,parityReal,Nat.add_mod,Nat.mul_mod] using odd :
      Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 a))
  exact zero_ne_one (zero.trans one.symm)

theorem problem_14_6_3 : ¬ CStarEmbedded (Subtype.val : shortEdge → Plank) := by
  intro extend
  letI : DiscreteTopology shortEdge := isDiscrete_iff_discreteTopology.mp problem_14_6_2.2
  let test : C(shortEdge,ℝ) :=
    ⟨fun p => p.val.val.1.elim 0 parityReal,continuous_of_discreteTopology⟩
  have bounded : test ∈ BoundedContinuousFunctions shortEdge := by
    have inside : range test ⊆ Icc (0:ℝ) 1 := by
      rintro _ ⟨p,rfl⟩
      change p.val.val.1.elim (0:ℝ) parityReal ∈ _
      generalize p.val.val.1 = first
      induction first using OnePoint.rec with
      | infty => simp
      | coe n =>
        change parityReal n ∈ Icc (0:ℝ) 1
        unfold parityReal
        split <;> simp
    exact ⟨bddAbove_Icc.mono inside,bddBelow_Icc.mono inside⟩
  obtain ⟨f,agrees⟩ := extend test bounded
  obtain ⟨g,agreesAgain⟩ := p342_l38 f
  apply alternatingHasNoLimit (g MissingCorner)
  refine ((g.continuous.tendsto MissingCorner).comp problem_14_6_1.2).congr fun n => ?_
  exact (congrFun agreesAgain (rim n)).trans (congrFun agrees ⟨rim n,rfl⟩)
abbrev ShortEdgeNotBoundedRealEmbedded := problem_14_6_3 -- 343:10-12 | Parity on the discrete edge would have to converge at the missing corner.

theorem problem_14_6_5_b : ¬ FrechetUrysohnSpace Plank := by
  intro frechet
  have embedded := ((columnContinuous 0).isClosedEmbedding
    (show Function.Injective (column 0) from fun x y eq => congrArg
      (fun p : Plank => p.val.2) eq)).isEmbedding
  letI := embedded.isInducing.frechetUrysohnSpace
  obtain ⟨terms,hits,limit⟩ := mem_closure_iff_seq_limit.mp
    (OnePoint.denseRange_coe (X := W) ∞)
  choose values agrees using hits
  obtain ⟨a,upper,_⟩ := lemma_14_5_1 values
  have closed := ((compactInitial a).image OnePoint.continuous_coe).isClosed
  apply OnePoint.infty_notMem_image_coe (s := Iic a)
  exact closed.mem_of_tendsto limit (Eventually.of_forall fun n =>
    ⟨values n,upper (mem_range_self n),agrees n⟩)
abbrev PlankNotClosureSequential := problem_14_6_5_b -- 343:16-19 | An embedded column cannot sequentially reach its endpoint from below.
theorem problem_14_6_5_a : ¬ FirstCountableTopology Plank :=
  fun first => problem_14_6_5_b inferInstance
abbrev PlankNotFirstCountable := problem_14_6_5_a -- 343:16-19 | First countability would give the missing sequences.
theorem problem_14_6_101_a : ¬ Realcompact Plank := by
  intro real
  letI := problem_8_6_1_pseudo real p342_l57
  exact p342_l36 inferInstance
abbrev PlankNotRealcompact := problem_14_6_101_a -- 343:20 | Pseudocompactness would imply compactness.
theorem problem_14_6_101_b : ¬ Chapter10.RegularParacompact Plank :=
  fun para => problem_14_6_4 (corollary_14_4_1 para).1
abbrev PlankNotParacompact := problem_14_6_101_b -- 343:20-21 | Paracompactness would imply normality.
theorem problem_14_6_102 : ∃! u : UniformSpace Plank,
    u.toTopologicalSpace = (inferInstance : TopologicalSpace Plank) := by
  obtain ⟨h,agrees⟩ := p342_l58
  obtain ⟨restore,_,fixed⟩ := p342_l35
  refine Chapter11.uniqueAtOnePoint p342_l57 ⟨h.trans restore.symm,funext fun p => ?_⟩
  exact restore.symm_apply_eq.mpr ((congrFun agrees p).trans (fixed p).symm)
abbrev PlankUniqueUniformity := problem_14_6_102 -- 343:22 | The pseudocompact form of the one-point criterion applies without countable compactness.

end Wilansky.TopologyForAnalysis.Chapter14
