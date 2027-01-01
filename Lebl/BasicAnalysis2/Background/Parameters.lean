import Lebl.BasicAnalysis2.Background.Chains
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Topology.DerivedSet

/-! Supporting results for this book, which imports nothing from the source. The proofs were
carried over from Lebl.GuideToCultivatingComplexAnalysis, modules Chapter03.Parameters,
Chapter03.Reparametrization, Chapter03.Reversal, Chapter03.Smoothing. -/

noncomputable section
namespace Lebl.BasicAnalysis2.Background.PlanePaths

section
open Complex Set Filter Metric MeasureTheory PlaneCalculus
open scoped Real
open scoped Topology Interval
variable {U : Set ℂ} {T : Set ℝ} {F : ℂ → ℝ → ℂ} {a b : ℝ} {p z : ℂ} {r : ℝ}

def slice (F : ℂ → ℝ → ℂ) (t : ℝ) := fun z => F z t

def partialZ (F : ℂ → ℝ → ℂ) (z : ℂ) (t : ℝ) := deriv (slice F t) z

lemma jointDerivative (o : IsOpen U) (k : IsCompact T)
    (c : ContinuousOn (Function.uncurry F) (U ×ˢ T))
    (d : ∀ t ∈ T, DifferentiableOn ℂ (slice F t) U) :
    ContinuousOn (Function.uncurry (partialZ F)) (U ×ˢ T) := by
  rintro ⟨z,t⟩ ⟨hz,ht⟩
  let L := 𝓝[U ×ˢ T] (z,t)
  have h : TendstoLocallyUniformlyOn (fun q : ℂ × ℝ => slice F q.2) (slice F t) L U := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact o]
    intro K s hK
    have j := (hK.prod k).uniformContinuousOn_of_continuous
      (c.mono (Set.prod_mono s Subset.rfl))
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε e
    obtain ⟨δ,u,v⟩ := Metric.uniformContinuousOn_iff.mp j ε e
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds ((continuous_snd.tendsto (z,t)) (ball_mem_nhds t u))]
      with q hq hδ
    intro w hw
    apply v (w,t) ⟨hw,ht⟩ (w,q.2) ⟨hw,hq.2⟩
    simpa [Prod.dist_eq,dist_comm t,u] using (show dist q.2 t < δ from hδ)
  have j := h.deriv (by filter_upwards [self_mem_nhdsWithin] with q hq; exact d q.2 hq.2) o
  obtain ⟨R,hR,s⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (o.mem_nhds hz)
  have v := (tendstoLocallyUniformlyOn_iff_forall_isCompact o).mp j _ s (isCompact_closedBall z R)
  exact v.tendsto_comp (((d t ht).deriv o).continuousOn.mono s z (mem_closedBall_self hR.le))
    (tendsto_nhdsWithin_iff.mpr ⟨continuous_fst.continuousWithinAt,
      (continuous_fst.tendsto (z,t)).mono_left nhdsWithin_le_nhds (closedBall_mem_nhds _ hR)⟩)

private lemma integratePartial (o : IsOpen U) (l : a ≤ b)
    (c : ContinuousOn (Function.uncurry F) (U ×ˢ Icc a b))
    (d : ∀ t ∈ Icc a b, DifferentiableOn ℂ (slice F t) U)
    (k : ContinuousOn (Function.uncurry (partialZ F)) (U ×ˢ Icc a b)) (hz : z ∈ U) :
    HasDerivAt (fun w => ∫ t in a..b, F w t) (∫ t in a..b, partialZ F z t) z := by
  obtain ⟨R,hR,s⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (o.mem_nhds hz)
  obtain ⟨B,hB⟩ := ((isCompact_closedBall z R).prod isCompact_Icc).exists_bound_of_continuousOn
    (k.mono (Set.prod_mono s Subset.rfl))
  have int {G : ℂ → ℝ → ℂ} (v : ContinuousOn (Function.uncurry G) (U ×ˢ Icc a b))
      {w} (hw : w ∈ U) : IntervalIntegrable (G w) volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc l
      (v.comp (continuous_const.prodMk continuous_id).continuousOn (fun t ht => ⟨hw,ht⟩))
  have j : Ι a b ⊆ Icc a b := by rw [uIoc_of_le l]; exact Ioc_subset_Icc_self
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := partialZ F) (bound := fun _ => B) (closedBall_mem_nhds z hR)
    ((o.eventually_mem hz).mono fun _ hw => (int c hw).aestronglyMeasurable_restrict_uIoc)
    (int c hz) (int k hz).aestronglyMeasurable_restrict_uIoc
    (Eventually.of_forall fun t ht w hw => hB (w,t) ⟨hw,j ht⟩)
    intervalIntegrable_const (Eventually.of_forall fun t ht w hw =>
      ((d t (j ht)).differentiableAt (o.mem_nhds (s hw))).hasDerivAt)).2

theorem differentiateParameterIntegral (o : IsOpen U) (l : a ≤ b)
    (c : ContinuousOn (Function.uncurry F) (U ×ˢ Icc a b))
    (d : ∀ t ∈ Icc a b, DifferentiableOn ℂ (slice F t) U) (hz : z ∈ U) :
    HasDerivAt (fun w => ∫ t in a..b, F w t) (∫ t in a..b, partialZ F z t) z :=
  integratePartial o l c d (jointDerivative o isCompact_Icc c d) hz

theorem holomorphicIntegral (o : IsOpen U) (l : a ≤ b)
    (c : ContinuousOn (Function.uncurry F) (U ×ˢ Icc a b))
    (d : ∀ t ∈ Icc a b, DifferentiableOn ℂ (slice F t) U) :
    Holomorphic (fun w => ∫ t in a..b, F w t) U :=
  fun _ hz => (differentiateParameterIntegral o l c d hz).differentiableAt
variable {V : Set ℂ} {Ψ : ℂ → ℂ → ℂ}

lemma lineParameter {γ : ℝ → ℂ} (o : IsOpen U) (h : Pieces true γ a b)
    (c : ContinuousOn (Function.uncurry Ψ) (U ×ˢ (γ '' Icc a b)))
    (d : ∀ w ∈ γ '' Icc a b, Holomorphic (fun z => Ψ z w) U) :
    Holomorphic (fun z => Line γ a b (Ψ z)) U := by
  induction h with
  | @arc a b l v cg cv D _ =>
    let G := fun z t => Ψ z (γ t)*v t
    have e : (fun z => Line γ a b (Ψ z)) = fun z => ∫ t in a..b, G z t := by
      funext z
      exact intervalIntegral.integral_congr_Ioo_of_le l.le (fun t ht => by
        rw [(D t ht).deriv])
    rw [e]
    apply holomorphicIntegral o l.le
    · exact (c.comp (continuousOn_fst.prodMk
        (cg.comp continuousOn_snd (fun _ hq => hq.2)))
        (fun q hq => ⟨hq.1,mem_image_of_mem _ hq.2⟩)).mul
          (cv.comp continuousOn_snd (fun _ hq => hq.2))
    · exact fun t ht => (openHolomorphy o).mp fun z hz =>
        (d _ (mem_image_of_mem _ ht) _ hz).mul_const _
  | @join a b e p q i j =>
    have L : γ '' Icc a b ⊆ γ '' Icc a e := image_mono (Icc_subset_Icc_right q.lt.le)
    have R : γ '' Icc b e ⊆ γ '' Icc a e := image_mono (Icc_subset_Icc_left p.lt.le)
    intro z hz
    refine ((i (c.mono (Set.prod_mono Subset.rfl L)) (fun w hw => d w (L hw)) z hz).add
      (j (c.mono (Set.prod_mono Subset.rfl R)) (fun w hw => d w (R hw)) z hz)).congr_of_eventuallyEq ?_
    filter_upwards [o.mem_nhds hz] with w hw
    exact (lineSplit (.join p q) (c.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ ht => ⟨hw,ht⟩)) (left_mem_Icc.mpr (p.lt.trans q.lt).le)
      ⟨p.lt.le,q.lt.le⟩ (right_mem_Icc.mpr (p.lt.trans q.lt).le)).symm

theorem holomorphicChainIntegral (o : IsOpen U) (A : List (ℤ × Track V))
    (c : ContinuousOn (Function.uncurry Ψ) (U ×ˢ trace A))
    (d : ∀ w ∈ trace A, Holomorphic (fun z => Ψ z w) U) :
    Holomorphic (fun z => Along A (Ψ z)) U := by
  induction A with
  | nil => exact fun _ _ => differentiableAt_const _
  | cons w A ih =>
    have m : w.2.trace ⊆ trace (w::A) :=
      fun _ hw => mem_iUnion₂.mpr ⟨w,List.mem_cons_self,hw⟩
    have n : trace A ⊆ trace (w::A) := by
      intro z hz
      obtain ⟨x,hx,k⟩ := mem_iUnion₂.mp hz
      exact mem_iUnion₂.mpr ⟨x,List.mem_cons_of_mem _ hx,k⟩
    intro z hz
    exact ((lineParameter o w.2.path (c.mono (Set.prod_mono Subset.rfl m))
      (fun x hx => d _ (m hx)) z hz).const_mul (w.1 : ℂ)).add
        (ih (c.mono (Set.prod_mono Subset.rfl n)) (fun x hx => d _ (n hx)) z hz)

end

section
open Complex Filter Set Function Metric MeasureTheory PlaneCalculus
open scoped Topology ComplexConjugate
variable {a b c d : ℝ} {γ α : ℝ → ℂ} {f : ℂ → ℂ} {U : Set ℂ}

lemma loopInterior (h : SimpleLoop γ a b) (x : ℝ) (hx : x ∈ Ioo a b) (y : ℝ)
    (hy : y ∈ Icc a b) (e : γ x = γ y) : x = y := by
  rcases hy.1.eq_or_lt with j|j
  · exact (hx.2.ne (h.2 ⟨hx.1,hx.2.le⟩ ⟨Pieces.lt h.1.1,le_rfl⟩
      ((e.trans (congrArg γ j.symm)).trans h.1.2))).elim
  exact h.2 ⟨hx.1,hx.2.le⟩ ⟨j,hy.2⟩ e

end

section
open Set
variable {a b : ℝ} {γ : ℝ → ℂ} {U : Set ℂ}

private lemma reverseMem {t : ℝ} (h : t ∈ Icc (-b) (-a)) : -t ∈ Icc a b :=
  ⟨le_neg.mpr h.2,neg_le.mpr h.1⟩

private lemma reversePieces (h : Pieces true γ a b) :
    Pieces true (fun t => γ (-t)) (-b) (-a) := by
  induction h with
  | arc l v c k d nz =>
    refine .arc (neg_lt_neg l) (fun t => -v (-t))
      (c.comp continuous_neg.continuousOn (fun _ => reverseMem))
      (k.comp continuous_neg.continuousOn (fun _ => reverseMem)).neg ?_
      (fun e _ ht => neg_ne_zero.mpr (nz e _ (reverseMem ht)))
    intro t ht
    have D := d (-t) ⟨lt_neg.mpr ht.2,neg_lt.mpr ht.1⟩
    simpa [Function.comp_def] using D.scomp t (hasDerivAt_id' t).neg
  | join _ _ i j => exact .join j i

def Track.back (p : Track U) : Track U :=
  ⟨-p.stop,-p.start,fun t => p.curve (-t),reversePieces p.path,
    fun _ ht => p.inside (reverseMem ht)⟩

end

section
open Set Filter
open scoped Topology
variable {a b : ℝ} {γ v : ℝ → ℂ}

theorem closedPieceVelocities (h : a < b) (c : ContinuousOn γ (Icc a b)) (k : ContinuousOn v (Icc a b))
    (D : ∀ x ∈ Ioo a b, HasDerivAt γ (v x) x) :
    ∀ x ∈ Icc a b, HasDerivWithinAt γ (v x) (Icc a b) x := by
  have d : DifferentiableOn ℝ γ (Ioo a b) :=
    fun x hx => (D x hx).differentiableAt.differentiableWithinAt
  intro x hx
  rcases hx.1.eq_or_lt with e|l
  · subst x
    have q : Tendsto v (𝓝[>] a) (𝓝 (v a)) :=
      (k a (left_mem_Icc.mpr h.le)).mono_left
        (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsGT h) Ioo_subset_Icc_self))
    exact (hasDerivWithinAt_Ici_of_tendsto_deriv d
      ((c a (left_mem_Icc.mpr h.le)).mono Ioo_subset_Icc_self) (Ioo_mem_nhdsGT h)
      (q.congr' ((eventually_mem_set.mpr (Ioo_mem_nhdsGT h)).mono fun y hy => (D y hy).deriv.symm))).mono
        Icc_subset_Ici_self
  rcases hx.2.eq_or_lt with e|u
  · subst x
    have q : Tendsto v (𝓝[<] b) (𝓝 (v b)) :=
      (k b (right_mem_Icc.mpr h.le)).mono_left
        (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsLT h) Ioo_subset_Icc_self))
    exact (hasDerivWithinAt_Iic_of_tendsto_deriv d
      ((c b (right_mem_Icc.mpr h.le)).mono Ioo_subset_Icc_self) (Ioo_mem_nhdsLT h)
      (q.congr' ((eventually_mem_set.mpr (Ioo_mem_nhdsLT h)).mono fun y hy => (D y hy).deriv.symm))).mono
        Icc_subset_Iic_self
  exact (D _ ⟨l,u⟩).hasDerivWithinAt

end

end Lebl.BasicAnalysis2.Background.PlanePaths
