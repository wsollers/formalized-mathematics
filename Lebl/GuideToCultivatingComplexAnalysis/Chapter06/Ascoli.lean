import Lebl.GuideToCultivatingComplexAnalysis.Chapter06.Sequences
import Lebl.GuideToCultivatingComplexAnalysis.Chapter03.Convergence
import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Topology.MetricSpace.HausdorffDistance

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter06
open Set Metric Filter Topology Chapter03
open scoped Topology NNReal

variable {ι X : Type*} [MetricSpace X] {F : ι → X → ℂ}
abbrev definition_6_1_3 (F : ι → X → ℂ) (x : X) := EquicontinuousAt F x
abbrev CommonModulusAt := @definition_6_1_3
abbrev p150_l11 (F : ι → X → ℂ) := Equicontinuous F
abbrev Equicontinuity := @p150_l11
abbrev p150_l12 (F : ι → X → ℂ) := UniformEquicontinuous F
abbrev GlobalModulus := @p150_l12

theorem p150_l07 (x : X) : CommonModulusAt F x ↔
    ∀ ε > 0, ∃ δ > 0, ∀ y, dist x y < δ → ∀ i, ‖F i x-F i y‖ < ε := by
  simp only [CommonModulusAt,definition_6_1_3,Metric.equicontinuousAt_iff,
    dist_comm x,dist_eq_norm (F _ _)]
abbrev CommonRadiusTest := @p150_l07

theorem p150_l13 : GlobalModulus F ↔
    ∀ ε > 0, ∃ δ > 0, ∀ x y, dist x y < δ → ∀ i, ‖F i x-F i y‖ < ε :=
  BasicAnalysis2.Chapter11.p173_l42 F
abbrev UniformRadiusTest := @p150_l13

theorem exercise_6_1_5 [Finite ι] (x : X) :
    (EquicontinuousAt F x ↔ ∀ i, ContinuousAt (F i) x) ∧
    (Equicontinuous F ↔ ∀ i, Continuous (F i)) ∧
    (UniformEquicontinuous F ↔ ∀ i, UniformContinuous (F i)) :=
  ⟨equicontinuousAt_finite,equicontinuous_finite,uniformEquicontinuous_finite⟩
abbrev FiniteCommonModuli := @exercise_6_1_5

abbrev proposition_6_1_4 := @CompactSpace.uniformEquicontinuous_of_equicontinuous
abbrev CompactEquicontinuity := @proposition_6_1_4
abbrev exercise_6_1_6 := @BasicAnalysis2.Chapter11.proposition_11_6_7
abbrev ModulusOfUniformlyConvergentSequence := @exercise_6_1_6

theorem exercise_6_1_7 {f d : ι → ℝ → ℝ}
    (h : ∀ i x, x ∈ Icc (0:ℝ) 1 → HasDerivWithinAt (f i) (d i x) (Icc 0 1) x)
    (b : ∀ i x, x ∈ Icc (0:ℝ) 1 → |d i x| ≤ 1) :
    UniformEquicontinuous (fun i (x : Icc (0:ℝ) 1) => f i x) := by
  apply LipschitzWith.uniformEquicontinuous _ 1
  intro i
  apply (lipschitzOnWith_iff_restrict (f := f i) (s := Icc (0:ℝ) 1)).mp
  apply (convex_Icc ..).lipschitzOnWith_of_nnnorm_hasDerivWithin_le (h i)
  intro x hx
  exact_mod_cast (show ‖d i x‖ ≤ (1:ℝ) by simpa using b i x hx)
abbrev UnitSlopeModulus := @exercise_6_1_7

abbrev proposition_6_1_5 := @BasicAnalysis2.Chapter11.proposition_11_6_8
abbrev CountableDenseSet := proposition_6_1_5
abbrev p151_l11 := @Metric.ball
abbrev MetricBall := @p151_l11

theorem theorem_6_1_6 [CompactSpace X] {f : ℕ → X → ℂ}
    (b : PointBound f) (e : Equicontinuous f) :
    JointBound f ∧ ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ g : X → ℂ, TendstoUniformly (f ∘ σ) g atTop := by
  let G (n : ℕ) : C(X,ℂ) := ⟨f n,e.continuous n⟩
  obtain ⟨a,g,σ,s,t⟩ := BasicAnalysis2.Chapter11.theorem_11_6_9 G b (proposition_6_1_4 e)
  exact ⟨a,σ,s,g,t⟩
abbrev CompactAscoli := @theorem_6_1_6

variable {U : Set ℂ}

def layer (U : Set ℂ) (n : ℕ) :=
  {z ∈ U | 1/((n:ℝ)+1) ≤ infDist z (frontier U) ∧ ‖z‖ ≤ (n:ℝ)+1}

theorem exercise_6_1_8 (o : IsOpen U) (h : U ≠ univ) (n : ℕ) :
    interior (layer U n) =
      {z ∈ U | 1/((n:ℝ)+1) < infDist z (frontier U) ∧ ‖z‖ < (n:ℝ)+1} ∧
    layer U n ⊆ interior (layer U (n+1)) := by
  have formula (k : ℕ) : interior (layer U k) =
      {z ∈ U | 1/((k:ℝ)+1) < infDist z (frontier U) ∧ ‖z‖ < (k:ℝ)+1} := by
    have b : 0 < (k:ℝ)+1 := by positivity
    apply Subset.antisymm
    · intro z hz
      obtain ⟨a,p,q⟩ := interior_subset hz
      have j := nonempty_frontier_iff.mpr (And.intro (show U.Nonempty from ⟨z,a⟩) h)
      obtain ⟨w,hw,e⟩ := isClosed_frontier.exists_infDist_eq_dist j z
      refine ⟨a,?_,?_⟩
      · by_contra! u
        have v : z ∈ closure (ball w (1/((k:ℝ)+1))) := by
          rw [closure_ball _ (by positivity),mem_closedBall,← e]
          exact u
        obtain ⟨y,hy,t⟩ := mem_closure_iff.mp v _ isOpen_interior hz
        exact (mem_ball.mp t).not_ge ((interior_subset hy).2.1.trans (infDist_le_dist_of_mem hw))
      have w := interior_mono (show layer U k ⊆ closedBall 0 ((k:ℝ)+1) from
        fun _ hx => mem_closedBall_zero_iff.mpr hx.2.2) hz
      rwa [interior_closedBall _ b.ne',mem_ball_zero_iff] at w
    apply interior_maximal (fun z hz => show z ∈ layer U k from ⟨hz.1,hz.2.1.le,hz.2.2.le⟩)
    exact o.inter ((isOpen_lt continuous_const (continuous_infDist_pt (frontier U))).inter
      (isOpen_lt continuous_norm continuous_const))
  refine ⟨formula n,?_⟩
  rw [formula]
  rintro x ⟨a,u,v⟩
  have m : (n:ℝ)+1 < ((n+1:ℕ):ℝ)+1 := by push_cast; linarith
  exact ⟨a,(one_div_lt_one_div_of_lt (by positivity) m).trans_le u,v.trans_lt m⟩
abbrev StrictLayerAndNesting := @exercise_6_1_8

theorem p152_l38 (o : IsOpen U) (n : ℕ) : IsCompact (layer U n) := by
  have e : layer U n = closedBall 0 ((n:ℝ)+1) ∩ (closure U ∩
      {z | 1/((n:ℝ)+1) ≤ infDist z (frontier U)}) := by
    ext z
    rw [mem_inter_iff,mem_closedBall_zero_iff]
    constructor
    · exact fun h => ⟨h.2.2,subset_closure h.1,h.2.1⟩
    rintro ⟨q,a,b⟩
    refine ⟨?_,b,q⟩
    by_contra v
    have l : z ∈ frontier U := ⟨a,by rwa [o.interior_eq]⟩
    exact (show 0 < 1/((n:ℝ)+1) by positivity).not_ge
      (le_trans b (infDist_zero_of_mem l).le)
  rw [e]
  exact (isCompact_closedBall ..).inter_right
    (isClosed_closure.inter (isClosed_le continuous_const (continuous_infDist_pt (frontier U))))
abbrev CompactBoundaryLayer := @p152_l38

theorem lemma_6_1_7 (o : IsOpen U) : ∃ K : ℕ → Set ℂ,
    (∀ n, IsCompact (K n)) ∧ (∀ n, K n ⊆ interior (K (n+1))) ∧
    (⋃ n, K n) = U ∧ ∀ A ⊆ U, IsCompact A → ∃ n, A ⊆ K n := by
  suffices ∃ K : ℕ → Set ℂ, (∀ n, IsCompact (K n)) ∧ (∀ n, K n ⊆ interior (K (n+1))) ∧
      (∀ n, K n ⊆ U) ∧ U ⊆ ⋃ n, interior (K n) by
    obtain ⟨K,k,t,s,u⟩ := this
    have m : Monotone K := monotone_nat_of_le_succ fun n => (t n).trans interior_subset
    refine ⟨K,k,t,Subset.antisymm (iUnion_subset s) (u.trans (iUnion_mono fun _ =>
      interior_subset)),fun A a c => ?_⟩
    obtain ⟨n,b⟩ := c.elim_directed_cover _ (fun _ => isOpen_interior) (a.trans u)
      (show Monotone (fun n => interior (K n)) from fun _ _ h => interior_mono (m h)).directed_le
    exact ⟨n,b.trans interior_subset⟩
  by_cases h : U = univ
  · subst U
    refine ⟨fun n => closedBall 0 ((n:ℝ)+1),fun _ => isCompact_closedBall ..,
      fun n x hx => ball_subset_interior_closedBall (mem_ball.mpr
        ((mem_closedBall.mp hx).trans_lt (by push_cast; linarith))),fun _ => subset_univ _,?_⟩
    intro x _
    obtain ⟨n,hn⟩ := exists_nat_gt ‖x‖
    exact mem_iUnion.mpr ⟨n,ball_subset_interior_closedBall (mem_ball_zero_iff.mpr (by linarith))⟩
  refine ⟨layer U,p152_l38 o,fun n => (exercise_6_1_8 o h n).2,fun _ _ hx => hx.1,?_⟩
  intro x hx
  have d : 0 < infDist x (frontier U) :=
    (isClosed_frontier.notMem_iff_infDist_pos (nonempty_frontier_iff.mpr ⟨⟨x,hx⟩,h⟩)).mp
      fun p => p.2 (o.interior_eq.symm ▸ hx)
  obtain ⟨n,a,b⟩ := ((tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds d)).and
    (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop ‖x‖))).exists
  exact mem_iUnion.mpr ⟨n,by rw [(exercise_6_1_8 o h n).1]; exact ⟨hx,a,by linarith⟩⟩
abbrev ExhaustByCompacts := @lemma_6_1_7

theorem corollary_6_1_8 {f : ℕ → ℂ → ℂ} (o : IsOpen U)
    (b : PointBound fun n (x : U) => f n x) (e : Equicontinuous fun n (x : U) => f n x) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ g, CompactLimit (f ∘ σ) g U := by
  classical
  letI := o.locallyCompactSpace
  let G (n : ℕ) : C(U,ℂ) := ⟨_,e.continuous n⟩
  have q : Equicontinuous (fun i : range G => (i.val : U → ℂ)) := by
    choose j hj using fun i : range G => i.property
    have h : Equicontinuous (fun n => (G n : U → ℂ)) := e
    simpa only [Function.comp_def,hj] using h.comp j
  have c : IsClosedEmbedding (ContinuousMap.toUniformOnFunIsCompact (α := U) (β := ℂ)) := by
    refine ⟨ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isEmbedding,?_⟩
    rw [ContinuousMap.range_toUniformOnFunIsCompact]
    exact UniformOnFun.isClosed_setOf_continuous CompactlyCoherentSpace.isCoherentWith
  have k : IsCompact (closure (range G)) := by
    refine ArzelaAscoli.isCompact_closure_of_isClosedEmbedding (𝔖 := {K : Set U | IsCompact K})
      (F := fun g : C(U,ℂ) => (g : U → ℂ)) (fun _ h => h) c
      (fun K _ => q.equicontinuousOn K) ?_
    intro _ _ x _
    obtain ⟨M,m⟩ := b x
    refine ⟨_,isCompact_closedBall (0:ℂ) M,?_⟩
    rintro _ ⟨n,rfl⟩
    exact mem_closedBall_zero_iff.mpr (m n)
  obtain ⟨g,_,σ,s,t⟩ := k.tendsto_subseq (x := G) fun n => subset_closure (mem_range_self n)
  refine ⟨σ,s,fun x => if hx : x ∈ U then g ⟨x,hx⟩ else 0,?_⟩
  apply (tendstoLocallyUniformlyOn_iff_forall_isCompact o).mp
  rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe]
  simpa [G,Function.comp_def] using ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp t
abbrev OpenAscoli := @corollary_6_1_8

end Lebl.GuideToCultivatingComplexAnalysis.Chapter06
