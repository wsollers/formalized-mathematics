import Lebl.BasicAnalysis2.Chapter11.Uniform
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter11
open Filter Set Metric Bornology
open scoped Topology NNReal

variable {X E ι : Type*} [NormedAddCommGroup E]

def definition_11_6_1 (F : ι → X → E) := ∀ x, ∃ M : ℝ, ∀ i, ‖F i x‖ ≤ M
abbrev BoundedAtEachPoint := @definition_11_6_1 -- 172:11-20 Each orbit has a finite norm bound.
def p172_l21 (F : ι → X → E) := ∃ M : ℝ, ∀ i x, ‖F i x‖ ≤ M
abbrev CommonBound := @p172_l21 -- 172:21-29 One real bound works on all orbits at once.

theorem proposition_11_6_5 [Countable X] [ProperSpace E] {F : ℕ → X → E}
    (h : BoundedAtEachPoint F) :
    ∃ g : X → E, ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ x, Tendsto (fun n => F (s n) x) atTop (𝓝 (g x)) := by
  choose M b using h
  have k := isCompact_univ_pi (fun x => isCompact_closedBall (0 : E) (M x))
  obtain ⟨g,_,s,hs,t⟩ := k.tendsto_subseq (x := F)
    (fun n x _ => by simpa [mem_closedBall] using b x n)
  exact ⟨g,s,hs,tendsto_pi_nhds.mp t⟩
abbrev CountableDiagonal := @proposition_11_6_5 -- 172:58-173:37 Extract in the countable product of compact orbit balls.

variable [MetricSpace X]
abbrev definition_11_6_6 (F : ι → X → E) := UniformEquicontinuous F
abbrev CommonContinuity := @definition_11_6_6 -- 173:40-49 A modulus independent of the function and the pair of arguments.
theorem p173_l42 (F : ι → X → E) : CommonContinuity F ↔
    ∀ ε > 0, ∃ δ > 0, ∀ x y, dist x y < δ → ∀ i, ‖F i x - F i y‖ < ε := by
  simp only [CommonContinuity,definition_11_6_6,Metric.uniformEquicontinuous_iff,dist_eq_norm]
abbrev CommonDelta := @p173_l42 -- 173:41-49 Epsilon-delta formulation of the family condition.
theorem p173_l50 (F : ι → X → E) (h : UniformEquicontinuous F) : ∀ i, UniformContinuous (F i) :=
  h.uniformContinuous
abbrev IndividualUniformity := @p173_l50 -- 173:50-51 A common modulus also works individually.
theorem p173_l51 [Finite ι] (F : ι → X → E) : UniformEquicontinuous F ↔ ∀ i, UniformContinuous (F i) :=
  uniformEquicontinuous_finite
abbrev FiniteFamily := @p173_l51 -- 173:51-52 Finitely many uniform moduli can be combined.
abbrev p173_l53 (F : ι → X → E) (x : X) := EquicontinuousAt F x
abbrev LocalCommonContinuity := @p173_l53 -- 173:53-62 At a fixed point the radius may depend on that point.

variable [CompactSpace X]
theorem p172_l30 (F : ι → C(X,E)) :
    CommonBound (fun i => F i) ↔ IsBounded (range F) := by
  rw [isBounded_iff_forall_norm_le]
  constructor
  · rintro ⟨M,b⟩
    refine ⟨max M 0,?_⟩
    rintro _ ⟨i,rfl⟩
    exact (ContinuousMap.norm_le _ (le_max_right _ _)).mpr fun x => (b i x).trans (le_max_left _ _)
  · rintro ⟨M,b⟩
    exact ⟨M,fun i x => ((F i).norm_coe_le_norm x).trans (b _ (mem_range_self i))⟩
abbrev BoundedRangeCriterion := @p172_l30 -- 172:30-31 Common bounds are exactly boundedness in the supremum metric.

theorem exercise_11_6_9 {F : ι → X → E} (h : Equicontinuous F) : UniformEquicontinuous F :=
  uniformEquicontinuous_iff_uniformContinuous.mpr
    (CompactSpace.uniformContinuous_of_continuous (equicontinuous_iff_continuous.mp h))
abbrev CompactCommonModulus := @exercise_11_6_9 -- 177:54-56 Apply compact uniform continuity to the transposed family in the uniform function space.

theorem proposition_11_6_7 {F : ℕ → C(X,E)} {g : X → E}
    (t : TendstoUniformly (fun n => F n) g atTop) : UniformEquicontinuous (fun n => F n) := by
  let G : C(X,E) := ⟨g,t.continuous (Eventually.of_forall fun n => (F n).continuous).frequently⟩
  have h : Tendsto F atTop (𝓝 G) := ContinuousMap.tendsto_iff_tendstoUniformly.mpr t
  let S := insert G (range F)
  letI : CompactSpace S := isCompact_iff_compactSpace.mp h.isCompact_insert_range
  have u : UniformContinuous (fun p : S × X => p.1.val p.2) :=
    CompactSpace.uniformContinuous_of_continuous (by fun_prop)
  refine Metric.uniformEquicontinuous_iff.mpr fun ε e => ?_
  obtain ⟨δ,d,b⟩ := Metric.uniformContinuous_iff.mp u ε e
  refine ⟨δ,d,fun x y r n => ?_⟩
  let i : S := ⟨F n,mem_insert_of_mem _ (mem_range_self n)⟩
  exact b (a := (i,x)) (b := (i,y)) (by simp [Prod.dist_eq,d,r])
abbrev UniformLimitGivesCommonModulus := @proposition_11_6_7 -- 173:63-111 Evaluation is uniformly continuous on the product with the compact convergent sequence.

theorem proposition_11_6_8 (X : Type*) [MetricSpace X] [CompactSpace X] :
    ∃ D : Set X, D.Countable ∧ Dense D := TopologicalSpace.exists_countable_dense X
abbrev CompactSeparable := proposition_11_6_8 -- 174:3-17 Compact metric spaces have countable dense subsets.

variable [ProperSpace E]
theorem p174_l22 (F : ι → C(X,E)) (h : BoundedAtEachPoint (fun i => F i))
    (e : UniformEquicontinuous (fun i => F i)) : IsCompact (closure (range F)) := by
  have q : Equicontinuous (fun i : range F => (i.val : X → E)) := by
    choose j hj using fun i : range F => i.property
    simpa only [Function.comp_def,hj] using e.equicontinuous.comp j
  haveI : T2Space (UniformOnFun X E {K | IsCompact K}) := UniformOnFun.t2Space_of_covering
    (eq_univ_iff_forall.mpr fun x => mem_sUnion_of_mem (mem_singleton x) isCompact_singleton)
  refine ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
    (𝔖 := {s : Set X | IsCompact s}) (F := fun f : C(X,E) => (f : X → E))
    (fun _ hs => hs) ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding
    (fun K _ => q.equicontinuousOn K) ?_
  intro K _ x _
  obtain ⟨M,b⟩ := h x
  refine ⟨_,isCompact_closedBall (0 : E) M,?_⟩
  rintro _ ⟨i,rfl⟩
  simpa [mem_closedBall] using b i
abbrev RelativelyCompactFamily := @p174_l22 -- 174:22-175:92 Pointwise boundedness and a common modulus give compact closure in the uniform space.

theorem theorem_11_6_9 (F : ℕ → C(X,E)) (h : BoundedAtEachPoint (fun i => F i))
    (e : UniformEquicontinuous (fun i => F i)) :
    CommonBound (fun i => F i) ∧ ∃ g : C(X,E), ∃ s : ℕ → ℕ, StrictMono s ∧
      TendstoUniformly (fun i => F (s i)) g atTop := by
  have k := p174_l22 F h e
  obtain ⟨g,_,s,hs,t⟩ := k.tendsto_subseq fun i => subset_closure (mem_range_self i)
  exact ⟨(p172_l30 F).mpr (k.isBounded.subset subset_closure),g,s,hs,
    ContinuousMap.tendsto_iff_tendstoUniformly.mp t⟩
abbrev AscoliSequence := @theorem_11_6_9 -- 174:22-175:92 Uniform boundedness and a uniformly converging subsequence.
theorem corollary_11_6_10 (S : Set C(X,E)) (c : IsClosed S) (b : IsBounded S)
    (h : UniformEquicontinuous (fun i : S => (i.val : X → E))) : IsCompact S := by
  obtain ⟨M,k⟩ := isBounded_iff_forall_norm_le.mp b
  simpa [Subtype.range_coe,c.closure_eq] using p174_l22 (Subtype.val : S → C(X,E))
    (fun x => ⟨M,fun i => (i.val.norm_coe_le_norm x).trans (k i i.property)⟩) h
abbrev AscoliClosed := @corollary_11_6_10 -- 175:93-95 Closed bounded families with a common modulus are compact.

theorem exercise_11_6_7 {F : ℕ → X → E} {g : X → E}
    (e : UniformEquicontinuous F) (t : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (g x))) :
    TendstoUniformly F g atTop :=
  UniformFun.tendsto_iff_tendstoUniformly.mp
    ((e.equicontinuous.tendsto_uniformFun_iff_pi atTop g).mpr (tendsto_pi_nhds.mpr t))
abbrev UpgradePointwise := @exercise_11_6_7 -- 177:47-50 Uniform and pointwise limits coincide for this family.

theorem corollary_11_6_11 [NormedSpace ℝ E] {a b : ℝ} (f d : ℕ → ℝ → E)
    (hd : ∀ n x, x ∈ Icc a b → HasDerivWithinAt (f n) (d n x) (Icc a b) x)
    (M : ℝ≥0) (hm : ∀ n x, x ∈ Icc a b → ‖d n x‖₊ ≤ M)
    (p : Icc a b) (k : ℝ) (hk : ∀ n, ‖f n p‖ ≤ k) :
    ∃ g : C(Icc a b,E), ∃ s : ℕ → ℕ, StrictMono s ∧
      TendstoUniformly (fun i x => f (s i) x.val) g atTop := by
  have l (n) : LipschitzWith M (fun x : Icc a b => f n x) :=
    fun x y => (convex_Icc a b).lipschitzOnWith_of_nnnorm_hasDerivWithin_le (hd n) (hm n) x.property y.property
  let F (n) : C(Icc a b,E) := ⟨_,(l n).continuous⟩
  refine (theorem_11_6_9 F ?_ (LipschitzWith.uniformEquicontinuous _ M l)).2
  intro x
  refine ⟨M*dist x p+k,fun n => ?_⟩
  apply le_trans (sub_le_iff_le_add.mp (norm_sub_norm_le (f n x) (f n p)))
  exact add_le_add (by simpa [dist_eq_norm] using (l n).dist_le_mul x p) (hk n)
abbrev BoundedSlopesAndAnchor := @corollary_11_6_11 -- 175:98-176:44 Bounded derivatives and one bounded orbit suffice by a common Lipschitz estimate.

theorem exercise_11_6_3 (F : ℕ → C(X,ℂ)) (p : X) (hp : ∀ n, F n p = 0)
    (C α : ℝ) (c : 0 < C) (a : 0 < α) (_ : α ≤ 1)
    (b : ∀ n x y, ‖F n x-F n y‖ ≤ C * dist x y ^ α) :
    ∃ g : C(X,ℂ), g p = 0 ∧ (∀ x y, ‖g x-g y‖ ≤ C * dist x y ^ α) ∧
      ∃ s : ℕ → ℕ, StrictMono s ∧ TendstoUniformly (fun i => F (s i)) g atTop := by
  have e : UniformEquicontinuous (fun n => F n) := by
    refine (p173_l42 _).mpr fun ε h => ?_
    have t : ContinuousAt (fun r : ℝ => C*r^α) 0 := by fun_prop (disch := positivity)
    obtain ⟨δ,d,k⟩ := Metric.continuousAt_iff.mp t ε h
    exact ⟨δ,d,fun x y r n => (b n x y).trans_lt (by
      simpa [Real.zero_rpow a.ne',Real.dist_eq,abs_of_pos c,abs_of_nonneg (by positivity : 0 ≤ dist x y^α)]
        using k (x := dist x y) (by simpa))⟩
  obtain ⟨g,s,hs,t⟩ := (theorem_11_6_9 F (fun x => ⟨C*dist x p^α,fun n => by
    simpa [hp] using b n x p⟩) e).2
  refine ⟨g,tendsto_nhds_unique (t.tendsto_at p) (by simp [hp]),fun x y => ?_,s,hs,t⟩
  exact le_of_tendsto ((t.tendsto_at x).sub (t.tendsto_at y)).norm
    (Eventually.of_forall fun n => b (s n) x y)
abbrev PreserveHolder := @exercise_11_6_3 -- 176:81-96 The subsequential limit preserves both the anchor and the precise Hölder constants.

end Lebl.BasicAnalysis2.Chapter11
