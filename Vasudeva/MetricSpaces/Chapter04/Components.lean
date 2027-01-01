import Vasudeva.MetricSpaces.Chapter04.Separations

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter04
open Set Filter Topology Chapter02
variable {X : Type*} [MetricSpace X] {S T : Set X}

theorem theorem_4_1_13 (together : IsConnected S) (extendsSet : S ⊆ T)
    (dense : T ⊆ closure S) : IsConnected T :=
  together.subset_closure extendsSet dense
abbrev ConnectedBetweenSetAndClosure := @theorem_4_1_13

theorem remark_4_1_14 (together : IsConnected S) : IsConnected (closure S) := together.closure
abbrev ConnectedClosure := @remark_4_1_14

theorem theorem_4_1_16_counterexample :
    ∃ family : Empty → Set ℝ, (∀ i, IsConnected (family i)) ∧
      (⋂ i, family i).Nonempty ∧ ¬IsConnected (⋃ i, family i) := by
  refine ⟨fun _ => univ, fun _ => isConnected_univ, ⟨0, mem_iInter.mpr (fun _ => trivial)⟩, ?_⟩
  rintro ⟨⟨x, member⟩, _⟩
  obtain ⟨i, _⟩ := mem_iUnion.mp member
  exact i.elim
abbrev EmptyFamilyObstruction := theorem_4_1_16_counterexample

-- `[Nonempty ι]` added because of Errata Vasudeva-036.
theorem theorem_4_1_16_corrected {ι : Type*} [Nonempty ι] {family : ι → Set X}
    (together : ∀ i, IsConnected (family i)) (common : (⋂ i, family i).Nonempty) :
    IsConnected (⋃ i, family i) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact ⟨(together i).nonempty.mono (subset_iUnion family i),
    isPreconnected_iUnion common (fun j => (together j).isPreconnected)⟩
abbrev ConnectedUnionWithCommonPoint := @theorem_4_1_16_corrected

theorem corollary_4_1_17 {n : ℕ} (positive : 1 ≤ n) {chain : ℕ → Set X}
    (pieces : ∀ i ∈ Icc 1 n, IsConnected (chain i))
    (touch : ∀ i, 1 ≤ i → i < n → (chain i ∩ chain (i+1)).Nonempty) :
    IsConnected (⋃ i ∈ Icc 1 n, chain i) :=
  IsConnected.biUnion_of_chain (nonempty_Icc.mpr positive) ordConnected_Icc pieces
    (fun i member next => touch i member.1 next.2)
abbrev ConnectedFiniteChain := @corollary_4_1_17

theorem definition_4_1_18 (x : X) :
    connectedComponent x = ⋃₀ {S : Set X | IsConnected S ∧ x ∈ S} := by
  apply Subset.antisymm
  · exact subset_sUnion_of_mem ⟨isConnected_connectedComponent, mem_connectedComponent⟩
  · rintro _ ⟨S, ⟨together, inside⟩, member⟩
    exact together.subset_connectedComponent inside member
abbrev UnionThroughPoint := @definition_4_1_18

theorem p169_l05 (x : X) :
    IsConnected (connectedComponent x) ∧
      ∀ S : Set X, IsConnected S → x ∈ S → S ⊆ connectedComponent x :=
  ⟨isConnected_connectedComponent, fun _ together inside =>
    together.subset_connectedComponent inside⟩
abbrev LargestConnectedSetThroughPoint := @p169_l05

theorem example_4_1_19_i :
    (∀ q : ℚ, connectedComponent q = {q}) ∧
      ∀ S : Set ℚ, S.Nontrivial → ¬IsPreconnected S :=
  ⟨connectedComponent_eq_singleton, fun _ ⟨_, first, _, second, distinct⟩ together =>
    distinct (together.subsingleton first second)⟩
abbrev SingletonRationalComponents := example_4_1_19_i

theorem p169_l18 {S : Set ℚ} {x y : ℚ} {c : ℝ} (first : x ∈ S) (second : y ∈ S)
    (irrational : Irrational c) (below : (x : ℝ) < c) (above : c < (y : ℝ)) :
    Separation {p : S | (p.val : ℝ) < c} {p : S | c < (p.val : ℝ)} :=
  (rationalCut irrational below above).restrict ⟨x, first, below⟩ ⟨y, second, above⟩
abbrev IrrationalCutOfRationalSubset := @p169_l18

theorem theorem_4_1_20_i (together : IsConnected S) :
    ∃! C, C ∈ range (connectedComponent : X → Set X) ∧ S ⊆ C := by
  obtain ⟨x, inside⟩ := together.nonempty
  refine ⟨_, ⟨⟨x, rfl⟩, together.subset_connectedComponent inside⟩, ?_⟩
  rintro _ ⟨⟨y, rfl⟩, covers⟩
  exact connectedComponent_eq (covers inside)
abbrev UniqueContainingComponent := @theorem_4_1_20_i

theorem p170_l03 {x y : X} (different : connectedComponent x ≠ connectedComponent y) :
    Disjoint (connectedComponent x) (connectedComponent y) :=
  connectedComponent_disjoint different
abbrev DistinctComponentsDisjoint := @p170_l03

theorem theorem_4_1_20_ii (together : IsConnected S) (clopen : IsClopen S) :
    ∃ x ∈ S, S = connectedComponent x := by
  obtain ⟨x, inside⟩ := together.nonempty
  exact ⟨x, inside, (together.subset_connectedComponent inside).antisymm
    (clopen.connectedComponent_subset inside)⟩
abbrev ConnectedClopenIsComponent := @theorem_4_1_20_ii

theorem theorem_4_1_20_iii (x : X) : IsClosed (connectedComponent x) :=
  isClosed_connectedComponent
abbrev ClosedComponent := @theorem_4_1_20_iii

theorem p168_l39 (X : Type*) [MetricSpace X] :
    ∃! pieces : Set (Set X), ∀ S, S ∈ pieces ↔ IsConnected S ∧
      ∀ T, IsConnected T → S ⊆ T → T ⊆ S := by
  have maximal (S : Set X) :
      S ∈ range (connectedComponent : X → Set X) ↔ IsConnected S ∧
        ∀ T, IsConnected T → S ⊆ T → T ⊆ S := by
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨isConnected_connectedComponent, fun _ connected contains =>
        connected.subset_connectedComponent (contains mem_connectedComponent)⟩
    rintro ⟨together, largest⟩
    obtain ⟨x, inside⟩ := together.nonempty
    have covered := together.subset_connectedComponent inside
    exact ⟨x, (largest _ isConnected_connectedComponent covered).antisymm covered⟩
  exact ⟨_, maximal, fun _ other => Set.ext fun S => (other S).trans (maximal S).symm⟩
abbrev UniqueMaximalConnectedFamily := @p168_l39

def reciprocalSet : Set ℝ := insert 0 (range stepRadius)
def limitPoint : reciprocalSet := ⟨0, Or.inl rfl⟩
def reciprocalPoint (n : ℕ) : reciprocalSet := ⟨stepRadius n, Or.inr ⟨n, rfl⟩⟩

lemma reciprocalCountable : reciprocalSet.Countable := (countable_range stepRadius).insert 0

theorem p170_l21 {S : Set ℝ} (within : S ⊆ reciprocalSet)
    (atZero : 0 ∈ S) {n : ℕ} (other : stepRadius n ∈ S) :
    ∃ c : ℝ, Irrational c ∧ 0 < c ∧ c < stepRadius n ∧
      Separation {p : S | p.val < c} {p : S | c < p.val} := by
  obtain ⟨c, irrational, lower, upper⟩ := exists_irrational_btwn (radiusPositive n)
  refine ⟨c, irrational, lower, upper, p165_l17 atZero other lower upper ?_⟩
  intro inside
  rcases within inside with atOrigin | ⟨i, rfl⟩
  · exact lower.ne' atOrigin
  apply irrational
  exact ⟨1 / ((i : ℚ) + 1), by norm_num [stepRadius]⟩
abbrev IrrationalCutOfReciprocals := @p170_l21

theorem remark_4_1_21 :
    connectedComponent limitPoint = {limitPoint} ∧ ¬IsOpen ({limitPoint} : Set reciprocalSet) := by
  letI : TotallySeparatedSpace reciprocalSet := reciprocalCountable.totallySeparatedSpace
  refine ⟨connectedComponent_eq_singleton _, fun opened => ?_⟩
  have tends : Tendsto reciprocalPoint atTop (𝓝 limitPoint) := tendsto_subtype_rng.mpr radiusLimit
  obtain ⟨n, equal⟩ := (tends.eventually (opened.mem_nhds (mem_singleton limitPoint))).exists
  exact (radiusPositive n).ne' (congrArg Subtype.val (mem_singleton_iff.mp equal))
abbrev NonopenLimitComponent := remark_4_1_21

end Vasudeva.MetricSpaces.Chapter04
