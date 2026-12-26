import Lebl.GuideToCultivatingComplexAnalysis.Chapter06.Sequences
import Lebl.GuideToCultivatingComplexAnalysis.Chapter06.Equicontinuity
import Lebl.GuideToCultivatingComplexAnalysis.Chapter03.Convergence
import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.UniformSpace.Ascoli

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter06
open Set Metric Filter Topology Chapter03
open scoped Topology NNReal

variable {ι X : Type*} [MetricSpace X] {F : ι → X → ℂ}

theorem exercise_6_1_5 [Finite ι] (x : X) :
    (EquicontinuousAt F x ↔ ∀ i, ContinuousAt (F i) x) ∧
    (Equicontinuous F ↔ ∀ i, Continuous (F i)) ∧
    (UniformEquicontinuous F ↔ ∀ i, UniformContinuous (F i)) :=
  ⟨equicontinuousAt_finite,equicontinuous_finite,uniformEquicontinuous_finite⟩
abbrev FiniteCommonModuli := @exercise_6_1_5

/-- The broader uniform-space statement remains available separately
from the metric proof of Lebl's proposition. -/
abbrev CompactUniformSpaceEquicontinuity := @CompactSpace.uniformEquicontinuous_of_equicontinuous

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

/-- Lebl's compact Arzelà–Ascoli theorem, pp. 151–152.
First use a finite ball cover at tolerance one to bound the whole family.
After diagonal selection, take the centers of a second cover in the dense
set so that one Cauchy cutoff works at every center. -/
theorem theorem_6_1_6 [CompactSpace X] {f : ℕ → X → ℂ}
    (b : PointBound f) (e : Equicontinuous f) :
    JointBound f ∧ ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ g : X → ℂ, TendstoUniformly (f ∘ σ) g atTop := by
  have modulus := Metric.uniformEquicontinuous_iff.mp (proposition_6_1_4 e)
  constructor
  · obtain ⟨δ, positive, control⟩ := modulus 1 zero_lt_one
    obtain ⟨centers, cover⟩ := isCompact_univ.elim_finite_subcover (fun y : X => ball y δ)
      (fun _ => isOpen_ball) (fun x _ => mem_iUnion.mpr ⟨x, mem_ball_self positive⟩)
    choose bound pointwise using b
    obtain ⟨M, common⟩ := (centers.finite_toSet.image bound).bddAbove
    refine ⟨1 + M, fun n x => ?_⟩
    obtain ⟨y, hy, near⟩ := mem_iUnion₂.mp (cover (mem_univ x))
    have small := control x y (mem_ball.mp near) n
    rw [dist_eq_norm] at small
    exact (norm_le_norm_sub_add (f n x) (f n y)).trans
      (add_le_add small.le ((pointwise y n).trans (common (mem_image_of_mem bound hy))))
  obtain ⟨D, countable, dense⟩ := proposition_6_1_5 X
  obtain ⟨σ, increasing, converges⟩ := p149_l05 b countable
  refine ⟨σ, increasing, ?_⟩
  let g := f ∘ σ
  have uniform : UniformCauchySeqOn g atTop univ := by
    apply Metric.uniformCauchySeqOn_iff.mpr
    intro ε positive
    have third : 0 < ε / 3 := by positivity
    obtain ⟨δ, radius, control⟩ := modulus (ε / 3) third
    have balls : (univ : Set X) ⊆ ⋃ y : D, ball (y : X) δ := by
      intro x _
      obtain ⟨y, hy, near⟩ := Metric.mem_closure_iff.mp (dense x) δ radius
      exact mem_iUnion.mpr ⟨⟨y, hy⟩, mem_ball.mpr near⟩
    obtain ⟨centers, cover⟩ := isCompact_univ.elim_finite_subcover
      (fun y : D => ball (y : X) δ) (fun _ => isOpen_ball) balls
    have cutoff : ∀ᶠ N : ℕ in atTop, ∀ y ∈ centers,
        ∀ m ≥ N, ∀ n ≥ N, dist (g m y) (g n y) < ε / 3 := by
      apply (eventually_all_finset centers).mpr
      intro y _
      obtain ⟨_, tends⟩ := converges y y.property
      obtain ⟨k, close⟩ := Metric.cauchySeq_iff.mp tends.cauchySeq (ε / 3) third
      exact (eventually_ge_atTop k).mono fun _ large m hm n hn =>
        close m (large.trans hm) n (large.trans hn)
    obtain ⟨N, atCenters⟩ := cutoff.exists
    refine ⟨N, fun m hm n hn x _ => ?_⟩
    obtain ⟨y, hy, near⟩ := mem_iUnion₂.mp (cover (mem_univ x))
    have left : dist (g m x) (g m y) < ε / 3 := control x y (mem_ball.mp near) (σ m)
    have middle := atCenters y hy m hm n hn
    have right : dist (g n y) (g n x) < ε / 3 := by
      rw [dist_comm]
      exact control x y (mem_ball.mp near) (σ n)
    apply lt_of_le_of_lt (dist_triangle4 (g m x) (g m y) (g n y) (g n x))
    linarith
  choose limit tends using fun x => cauchySeq_tendsto_of_complete (uniform.cauchySeq (mem_univ x))
  exact ⟨limit, tendstoUniformlyOn_univ.mp
    (uniform.tendstoUniformlyOn_of_tendsto fun x _ => tends x)⟩
abbrev CompactAscoli := @theorem_6_1_6

/-- Supplied solution of Exercise 6.1.9, p. 153. The common bound
on real derivatives gives one Lipschitz constant on the interval.
Theorem 6.1.6 then applies to the restricted maps. -/
theorem exercise_6_1_9 (f d : ℕ → ℝ → ℂ)
    (h : ∀ n x, x ∈ Icc (0:ℝ) 1 → HasDerivWithinAt (f n) (d n x) (Icc 0 1) x)
    {M : ℝ} (m : 0 < M) (b : ∀ n x, x ∈ Icc (0:ℝ) 1 → ‖d n x‖ ≤ M)
    (p : PointBound fun n (x : Icc (0:ℝ) 1) => f n x) :
    ∃ g : C(Icc (0:ℝ) 1,ℂ), ∃ σ : ℕ → ℕ, StrictMono σ ∧
      TendstoUniformly (fun i x => f (σ i) x.val) g atTop := by
  let F (n : ℕ) (x : Icc (0:ℝ) 1) := f n x
  have equi : UniformEquicontinuous F := by
    apply LipschitzWith.uniformEquicontinuous _ ⟨M, m.le⟩
    intro n
    apply (lipschitzOnWith_iff_restrict (f := f n) (s := Icc (0:ℝ) 1)).mp
    apply (convex_Icc ..).lipschitzOnWith_of_nnnorm_hasDerivWithin_le (h n)
    intro x hx
    exact_mod_cast b n x hx
  obtain ⟨_, σ, increasing, g, uniform⟩ := theorem_6_1_6 p equi.equicontinuous
  have continuous : Continuous g :=
    uniform.continuous (Eventually.frequently (Eventually.of_forall fun n =>
      equi.equicontinuous.continuous (σ n)))
  exact ⟨⟨g, continuous⟩, σ, increasing, uniform⟩
abbrev BoundedDerivativeSelection := @exercise_6_1_9

/-- Lebl's rational peaks on the symmetric unit interval.
The exercise uses the positive indices, represented below by `n + 1`. -/
def rationalPeak (n : ℕ) (x : Icc (-1 : ℝ) 1) : ℝ :=
  n * x.val / (1 + (n * x.val) ^ 2)

/-- Supplied solution of Exercise 6.1.10, p. 153. The value at the
moving point 1/(n+1) stays equal to one half, while the values at
zero vanish. The same pair rules out equicontinuity at zero. -/
theorem exercise_6_1_10 :
    JointBound (fun n => rationalPeak (n+1)) ∧
    (∀ x, Tendsto (fun n => rationalPeak (n+1) x) atTop (𝓝 0)) ∧
    ¬ TendstoUniformly (fun n => rationalPeak (n+1)) 0 atTop ∧
    ¬ Equicontinuous (fun n => rationalPeak (n+1)) := by
  have decays := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  let center (n : ℕ) : Icc (-1 : ℝ) 1 := ⟨1 / ((n : ℝ) + 1),
    le_trans (by norm_num : (-1 : ℝ) ≤ 0) (by positivity),
    (div_le_one (by positivity)).mpr (by simp)⟩
  have height (n : ℕ) : rationalPeak (n+1) (center n) = 1 / 2 := by
    have pos : 0 < (n : ℝ) + 1 := by positivity
    simp only [rationalPeak, center, Nat.cast_add, Nat.cast_one, one_div, mul_inv_cancel₀ pos.ne']
    norm_num
  refine ⟨⟨1 / 2, ?_⟩, ?_, ?_, ?_⟩
  · intro n x
    let t : ℝ := ((n+1 : ℕ) : ℝ) * x.val
    change ‖t / (1 + t ^ 2)‖ ≤ (1 : ℝ) / 2
    have pos : 0 < 1 + t ^ 2 := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_of_pos pos, div_le_iff₀ pos]
    nlinarith [sq_nonneg (|t| - 1), sq_abs t]
  · intro x
    by_cases zero : x.val = 0
    · simp [rationalPeak, zero]
    have denom : (0 : ℝ) ^ 2 + x.val ^ 2 ≠ 0 := by simpa using pow_ne_zero 2 zero
    have tends := (decays.mul_const x.val).div ((decays.pow 2).add_const (x.val ^ 2)) denom
    simp only [zero_mul, zero_div] at tends
    apply tends.congr'
    refine Eventually.of_forall fun n => ?_
    simp only [Pi.div_apply, rationalPeak, Nat.cast_add, Nat.cast_one]
    have pos : 0 < (n : ℝ) + 1 := by positivity
    field_simp
  · intro uniform
    obtain ⟨n, small⟩ := (Metric.tendstoUniformly_iff.mp uniform (1/2) (by norm_num)).exists
    have h := small (center n)
    rw [height] at h
    norm_num [Real.dist_eq] at h
  · intro equi
    let origin : Icc (-1 : ℝ) 1 := ⟨0, by norm_num⟩
    obtain ⟨δ, positive, control⟩ :=
      Metric.equicontinuousAt_iff.mp (equi origin) (1/2) (by norm_num)
    obtain ⟨n, near⟩ := (decays.eventually (gt_mem_nhds positive)).exists
    have close : dist (center n) origin < δ := by
      change dist (1 / ((n : ℝ) + 1)) 0 < δ
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
      exact near
    have h := control (center n) close n
    rw [height] at h
    norm_num [rationalPeak, origin, Real.dist_eq] at h
abbrev ShrinkingPeakFailure := exercise_6_1_10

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
