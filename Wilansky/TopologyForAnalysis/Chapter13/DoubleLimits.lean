import Wilansky.TopologyForAnalysis.Chapter13.PointClosure

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter13
open Set Filter Topology TopologicalSpace
variable {X Y : Type*}

def weakBy [TopologicalSpace Y] (A : Set (X → Y)) :=
  induced (fun x => fun g : A => g.val x) inferInstance
lemma weakBy_le [TopologicalSpace X] [TopologicalSpace Y] {A : Set (X → Y)}
    (members : A ⊆ PointwiseMaps X Y) : ‹TopologicalSpace X› ≤ weakBy A :=
  (continuous_pi fun g : A => (show Continuous g.val from members g.property)).le_induced

def problem_13_4_111_def [TopologicalSpace Y] (A : Set (X → Y)) :=
  ∀ (f : ℕ → X → Y), (∀ m, f m ∈ A) → ∀ (x : ℕ → X) (columns rows : ℕ → Y) (a b : Y),
    (∀ n, Tendsto (fun m => f m (x n)) atTop (𝓝 (columns n))) →
    (∀ m, Tendsto (fun n => f m (x n)) atTop (𝓝 (rows m))) →
    Tendsto columns atTop (𝓝 a) → Tendsto rows atTop (𝓝 b) → a = b
abbrev Commutes := @problem_13_4_111_def -- 318:36-38 | When both iterated sequential limits of an evaluation array exist, they agree.

lemma uniqueCluster {Z : Type*} [TopologicalSpace Z] [T2Space Z]
    {u : ℕ → Z} {x y : Z} (cluster : MapClusterPt x atTop u)
    (limit : Tendsto u atTop (𝓝 y)) : x = y :=
  eq_of_nhds_neBot (ClusterPt.mono cluster limit)

section
variable [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
  {A S : Set (X → Y)}

theorem p315_l25 {family : ℕ → X → Y} {g : X → Y} {x : X} {b : Y}
    (cluster : MapClusterPt g atTop family)
    (limit : Tendsto (fun n => family n x) atTop (𝓝 b)) : g x = b :=
  uniqueCluster (cluster.tendsto_comp ((continuous_apply x).tendsto g)) limit
abbrev ColumnLimitAtFunctionCluster := @p315_l25 -- 315:19-30 | A cluster function has the prescribed column values wherever the column limits exist.
theorem p315_l34 {x : ℕ → X} {z : X} {f : X → Y} {b : Y}
    (cluster : MapClusterPt z atTop x) (regular : Continuous f)
    (limit : Tendsto (fun n => f (x n)) atTop (𝓝 b)) : f z = b :=
  uniqueCluster (cluster.tendsto_comp regular.continuousAt) limit
abbrev RowLimitAtArgumentCluster := @p315_l34 -- 315:31-44 | Continuous functions take the row limit at any cluster argument.

theorem p315_l55 [CountablyCompactSpace X] (compact : IsCountablyCompact S)
    (regular : S ⊆ PointwiseMaps X Y) (sub : A ⊆ S) : Commutes A := by
  intro family member points columns rows a b column row first second
  obtain ⟨g,chosen,cluster⟩ := compact.seq_clusterPt family
    (Eventually.of_forall fun n => sub (member n))
  obtain ⟨z,_,argumentCluster⟩ := (isCountablyCompact_univ_iff.mpr
    (inferInstance : CountablyCompactSpace X)).seq_clusterPt points (by simp)
  have values : (fun n => g (points n)) = columns :=
    funext fun n => p315_l25 cluster (column n)
  have other : (fun m => family m z) = rows :=
    funext fun m => p315_l34 argumentCluster (regular (sub (member m))) (row m)
  exact (p315_l34 argumentCluster (regular chosen) (values.symm ▸ first)).symm.trans
    (p315_l25 cluster (other.symm ▸ second))
abbrev ClusterPairInterchangesLimits := @p315_l55 -- 315:45-58 | The two iterated limits equal evaluation at a pair of cluster points in countably compact spaces.
end

section
variable [MetricSpace Y] {A : Set (X → Y)} {h : X → Y}
local notation "δ" => (fun n : ℕ => 1 / (n+1 : ℝ))

private lemma diagonalChoice (adherent : h ∈ closure A) {x : X} {U : Set Y}
    (failure : h ⁻¹' U ∉ @nhds _ (weakBy A) x) :
    ∃ (f : ℕ → A) (points : ℕ → X),
      (∀ n, h (points n) ∉ U) ∧
      (∀ n, dist ((f n).val x) (h x) < δ n) ∧
      (∀ n m, n < m → dist ((f m).val (points n)) (h (points n)) < δ m) ∧
      (∀ m n, m < n → dist ((f m).val (points n)) ((f m).val x) < δ n) := by
  classical
  letI := weakBy A
  let State := Finset X × Finset A
  have step (n : ℕ) (history : State) :
      ∃ pair : A × X, h pair.2 ∉ U ∧ dist (pair.1.val x) (h x) < δ n ∧
        (∀ z ∈ history.1, dist (pair.1.val z) (h z) < δ n) ∧
        (∀ g ∈ history.2, dist (g.val pair.2) (g.val x) < δ n) := by
    have positive : 0 < δ n := by positivity
    obtain ⟨f,member,close⟩ := finiteApproximation adherent
      (history.1.finite_toSet.insert x) positive
    have common : ∀ᶠ z in 𝓝 x, ∀ g ∈ (history.2 : Set A), dist (g.val z) (g.val x) < δ n := by
      apply (eventually_all_finite history.2.finite_toSet).mpr
      intro g _
      have regular : Continuous g.val := (continuous_apply g).comp
        (show Continuous (fun z => fun k : A => k.val z) from continuous_induced_dom)
      exact regular.continuousAt (Metric.ball_mem_nhds _ positive)
    have often : ∃ᶠ z in 𝓝 x, h z ∉ U := not_eventually.mp failure
    obtain ⟨y,outside,controlled⟩ := (often.and_eventually common).exists
    exact ⟨(⟨f,member⟩,y),outside,close x (Or.inl rfl),
      fun z hz => close z (Or.inr hz),controlled⟩
  choose pair facts using step
  let advance (n : ℕ) (s : State) : State :=
    (insert (pair n s).2 s.1,insert (pair n s).1 s.2)
  let history : ℕ → State := Nat.rec (∅,∅) advance
  have grows : Monotone history := monotone_nat_of_le_succ
    fun n => ⟨Finset.subset_insert _ _,Finset.subset_insert _ _⟩
  let result := fun n => pair n (history n)
  refine ⟨fun n => (result n).1,fun n => (result n).2,fun n => (facts n _).1,
    fun n => (facts n _).2.1,fun n m earlier => ?_,fun m n earlier => ?_⟩
  · exact (facts m (history m)).2.2.1 _ ((grows earlier).1
      (show (result n).2 ∈ (history (n+1)).1 from Finset.mem_insert_self _ _))
  · exact (facts n (history n)).2.2.2 _ ((grows earlier).2
      (show (result m).1 ∈ (history (m+1)).2 from Finset.mem_insert_self _ _))

private lemma byReciprocals {u : ℕ → Y} {y : Y}
    (bound : ∀ᶠ n in atTop, dist (u n) y < δ n) : Tendsto u atTop (𝓝 y) :=
  Metric.tendsto_nhds.mpr fun _ positive => (bound.and
    (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds positive))).mono
      fun _ estimates => estimates.1.trans estimates.2

theorem p314_l52 [CompactSpace Y] (adherent : h ∈ closure A) {x : X} {U : Set Y}
    (opened : IsOpen U) (failure : h ⁻¹' U ∉ @nhds _ (weakBy A) x) :
    ∃ (f : ℕ → A) (t : ℕ → X) (b : Y), b ∉ U ∧
      (∀ n, Tendsto (fun m => (f m).val (t n)) atTop (𝓝 (h (t n)))) ∧
      (∀ m, Tendsto (fun n => (f m).val (t n)) atTop (𝓝 ((f m).val x))) ∧
      Tendsto (h ∘ t) atTop (𝓝 b) ∧ Tendsto (fun m => (f m).val x) atTop (𝓝 (h x)) := by
  obtain ⟨f,points,outside,base,column,row⟩ := diagonalChoice adherent failure
  obtain ⟨b,miss,indices,increasing,limit⟩ := opened.isClosed_compl.isCompact.tendsto_subseq
    (x := h ∘ points) outside
  exact ⟨f,points ∘ indices,b,miss,fun n => byReciprocals
    ((eventually_gt_atTop (indices n)).mono (column (indices n))),
    fun m => (byReciprocals (u := fun n => (f m).val (points n))
      ((eventually_gt_atTop m).mono (row m))).comp increasing.tendsto_atTop,
    limit,byReciprocals (Eventually.of_forall base)⟩
abbrev DiagonalFailureProducesTwoLimits := @p314_l52 -- 314:21-315:13 | Alternating finite tests and omitted arguments produces two iterated limits with one outside the chosen open set.

variable [CompactSpace Y]
lemma weakContinuity (interchange : Commutes A) (adherent : h ∈ closure A) :
    Continuous[weakBy A,_] h := by
  letI := weakBy A
  apply continuous_def.mpr
  intro U opened
  apply isOpen_iff_mem_nhds.mpr
  intro x member
  by_contra failure
  obtain ⟨f,t,b,outside,column,row,first,second⟩ := p314_l52 adherent opened failure
  have equal : b = h x := interchange (fun m => (f m).val) (fun m => (f m).property)
    t _ _ _ _ column row first second
  exact outside (equal.symm ▸ member)

variable [TopologicalSpace X] {S : Set (X → Y)}
theorem problem_13_4_105 [CountablyCompactSpace X] (compact : IsCountablyCompact S)
    (members : S ⊆ PointwiseMaps X Y) (sub : A ⊆ S) (adherent : h ∈ closure A) :
    Continuous[weakBy A,_] h := weakContinuity (p315_l55 compact members sub) adherent
abbrev WeakContinuityWithCountablyCompactSource := @problem_13_4_105 -- 318:23-24 | Countable compactness of the argument space already supplies the required cluster point.
theorem lemma_13_4_4 [CompactSpace X] (compact : IsCountablyCompact S)
    (members : S ⊆ PointwiseMaps X Y) (sub : A ⊆ S) (adherent : h ∈ closure A) :
    Continuous[weakBy A,_] h := problem_13_4_105 compact members sub adherent
abbrev PointClosureContinuousForWeakSource := @lemma_13_4_4 -- 314:17-315:58 | Every pointwise closure member is continuous for the topology induced by the original subfamily. | =WeakContinuityWithCountablyCompactSource
theorem problem_13_4_111 (members : A ⊆ PointwiseMaps X Y) (interchange : Commutes A) :
    closure A ⊆ PointwiseMaps X Y :=
  fun h adherent => @Continuous.comp X X Y _ (weakBy A) _ id h
    (weakContinuity interchange adherent) (continuous_id_of_le (weakBy_le members))
abbrev InterchangeEnsuresContinuousClosure := @problem_13_4_111 -- 318:36-40 | Commuting iterated limits force the pointwise closure to consist of continuous functions.

def relativeHull (A : Set (X → Y)) := closure A ∩ PointwiseMaps X Y
theorem problem_13_4_112 (members : A ⊆ PointwiseMaps X Y) (interchange : Commutes A) :
    IsCompact (relativeHull A) := by
  rw [relativeHull,inter_eq_self_of_subset_left (problem_13_4_111 members interchange)]
  exact isClosed_closure.isCompact
abbrev InterchangeGivesRelativeCompactness := @problem_13_4_112 -- 318:41-42 | The continuous relative closure is then the full compact product closure.
theorem problem_13_4_114 [CompactSpace X] (members : A ⊆ PointwiseMaps X Y)
    (compact : IsCompact (relativeHull A)) : Commutes A :=
  p315_l55 compact.isCountablyCompact inter_subset_right
    (subset_inter subset_closure members)
abbrev RelativeCompactnessForcesInterchange := @problem_13_4_114 -- 318:48-49 | On compact sources relative pointwise compactness supplies the two cluster points for interchange.
theorem lemma_13_4_5 [CompactSpace X] (members : A ⊆ PointwiseMaps X Y)
    (compact : IsCountablyCompact A) : IsCompact (relativeHull A) :=
  problem_13_4_112 members (p315_l55 compact members Subset.rfl)
abbrev CountablyCompactGivesRelativeCompactness := @lemma_13_4_5 -- 316:20-30 | Countably compact families have compact closure inside the continuous maps.
end

end Wilansky.TopologyForAnalysis.Chapter13
