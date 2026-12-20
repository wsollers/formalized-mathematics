import Lebl.GuideToCultivatingComplexAnalysis.Chapter07.Poisson
import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.Analysis.Complex.Harmonic.MeanValue

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter07
open Set Metric Filter InnerProductSpace
open scoped Real
open Real (circleAverage)
open scoped Topology
variable {U : Set ℂ} {u v : ℂ → ℝ} {p z : ℂ} {R r : ℝ}

def localMean (u : ℂ → ℝ) (U : Set ℂ) :=
  ∀ p ∈ U, ∃ R > 0, ball p R ⊆ U ∧ ∀ r : ℝ, 0 < r → r < R → circleAverage u p r = u p

theorem p177_l32 (h : Harmonic u U) (s : ball p R ⊆ U) (a : 0 ≤ r) (b : r < R) :
    circleAverage u p r = u p :=
  HarmonicOnNhd.circleAverage_eq (h.mono ((closedBall_subset_ball (show |r| < R by rwa [abs_of_nonneg a])).trans s))
abbrev EveryInteriorRadius := @p177_l32

lemma smallMeans (o : IsOpen U) (h : Harmonic u U) : localMean u U := by
  intro p hp
  obtain ⟨R,a,s⟩ := Metric.isOpen_iff.mp o p hp
  exact ⟨R,a,s,fun _ j l => p177_l32 h s j.le l⟩

lemma strictCircle (a : 0 < r) (k : ContinuousOn u (sphere p r)) {M : ℝ}
    (m : ∀ w ∈ sphere p r, u w ≤ M) (l : ∃ w ∈ sphere p r, u w < M) :
    circleAverage u p r < M := by
  obtain ⟨w,hw,j⟩ := l
  rw [← abs_of_pos a,← image_circleMap_Ioc] at hw
  obtain ⟨t,ht,rfl⟩ := hw
  have c := k.comp_continuous (continuous_circleMap p r) (circleMap_mem_sphere p a.le)
  have d := intervalIntegral.integral_pos Real.two_pi_pos
    (continuous_const.sub c).continuousOn
    (fun x _ => sub_nonneg.mpr (m _ (circleMap_mem_sphere p a.le x)))
    ⟨t,⟨ht.1.le,ht.2⟩,sub_pos.mpr j⟩
  simp only [Pi.sub_apply] at d
  rw [intervalIntegral.integral_sub intervalIntegrable_const (c.intervalIntegrable _ _),
    intervalIntegral.integral_const,sub_zero,smul_eq_mul,sub_pos] at d
  rw [Real.circleAverage_def,smul_eq_mul,inv_mul_lt_iff₀ Real.two_pi_pos]
  exact d

lemma meanCompare (a : 0 < R) (k : ContinuousOn u (closedBall p R))
    (t : ∀ w ∈ sphere p R, u w ≤ 0)
    (h : ∀ z ∈ ball p R, ∃ r > 0, closedBall z r ⊆ ball p R ∧ u z ≤ circleAverage u z r) :
    ∀ z ∈ closedBall p R, u z ≤ 0 := by
  obtain ⟨x,hx,m⟩ := (isCompact_closedBall p R).exists_isMaxOn
    ⟨p,mem_closedBall_self a.le⟩ k
  have ct := k.upperSemicontinuousOn.isCompact_inter_preimage_Ici (isCompact_closedBall p R) (u x)
  obtain ⟨q,⟨hq,e⟩,b⟩ := ct.exists_isMaxOn ⟨x,hx,show u x ≤ u x from le_rfl⟩ Complex.continuous_re.continuousOn
  change u x ≤ u q at e
  rcases (mem_closedBall.mp hq).eq_or_lt with l | l
  · exact fun _ hz => (m hz).trans (e.trans (t _ (mem_sphere.mpr l)))
  obtain ⟨r,d,s,j⟩ := h q (mem_ball.mpr l)
  have y : q+(r:ℂ) ∈ sphere q r := by simp [mem_sphere,dist_eq_norm,abs_of_pos d]
  have w := sphere_subset_closedBall.trans (s.trans ball_subset_closedBall)
  have n : u (q+(r:ℂ)) < u q := by
    by_contra! f
    have := b (show q+(r:ℂ) ∈ closedBall p R ∩ u ⁻¹' Ici (u x) from ⟨w y,e.trans f⟩)
    simp at this; linarith
  exact False.elim ((strictCircle d (k.mono w)
    (fun _ hz => (m (w hz)).trans e) ⟨_,y,n⟩).not_ge j)

lemma oneRadius (a : 0 < R) (k : ContinuousOn u (closedBall p R))
    (h : ∀ z ∈ ball p R, ∃ r > 0, closedBall z r ⊆ ball p R ∧ circleAverage u z r = u z) :
    Harmonic u (ball p R) := by
  obtain ⟨g,c,e⟩ := corollary_7_2_4 a (k.mono sphere_subset_closedBall)
  let v := extension p R u
  have M (z) (hz : z ∈ ball p R) :
      ∃ r > 0, closedBall z r ⊆ ball p R ∧ circleAverage (u-v) z r = (u-v) z ∧
      circleAverage (v-u) z r = (v-u) z := by
    obtain ⟨r,d,s,b⟩ := h z hz
    have f : circleAverage v z r = v z :=
      HarmonicOnNhd.circleAverage_eq (g.mono (show closedBall z |r| ⊆ ball p R by rwa [abs_of_pos d]))
    have t := sphere_subset_closedBall.trans (s.trans ball_subset_closedBall)
    have i := (k.mono t).circleIntegrable d.le
    have j : CircleIntegrable v z r := (c.mono t).circleIntegrable d.le
    exact ⟨r,d,s,by rw [Real.circleAverage_sub i j,b,f]; rfl,
      by rw [Real.circleAverage_sub j i,f,b]; rfl⟩
  have l := meanCompare a (k.sub c) (fun z hz => by simp [e hz])
    (fun z hz => by obtain ⟨r,d,s,b,_⟩ := M z hz; exact ⟨r,d,s,b.ge⟩)
  have j := meanCompare a (c.sub k) (fun z hz => by simp [e hz])
    (fun z hz => by obtain ⟨r,d,s,_,b⟩ := M z hz; exact ⟨r,d,s,b.ge⟩)
  exact harmCongr isOpen_ball g fun z hz => le_antisymm
    (sub_nonpos.mp (j z (ball_subset_closedBall hz))) (sub_nonpos.mp (l z (ball_subset_closedBall hz)))

theorem exercise_7_2_18 (k : ContinuousOn u (closedBall 0 1))
    (h : ∀ z ∈ ball (0:ℂ) 1, ∃ r > 0, closedBall z r ⊆ ball 0 1 ∧ circleAverage u z r = u z) :
    Harmonic u (ball 0 1) := oneRadius one_pos k h
abbrev OneCirclePerPoint := @exercise_7_2_18

theorem theorem_7_2_5 (o : IsOpen U) (k : ContinuousOn u U) :
    Harmonic u U ↔ localMean u U := by
  refine ⟨smallMeans o,fun h p hp => ?_⟩
  obtain ⟨R,a,s⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (o.mem_nhds hp)
  suffices Harmonic u (ball p R) from this _ (mem_ball_self a)
  apply oneRadius a (k.mono s)
  intro z hz
  obtain ⟨r,d,_,l⟩ := h z (s (ball_subset_closedBall hz))
  obtain ⟨t,b,v⟩ := Metric.isOpen_iff.mp isOpen_ball z hz
  obtain ⟨q,j,e⟩ := exists_between (lt_min d b)
  exact ⟨q,j,(closedBall_subset_ball (lt_min_iff.mp e).2).trans v,l q j (lt_min_iff.mp e).1⟩
abbrev MeanValueCharacterization := @theorem_7_2_5

theorem exercise_7_2_12 (o : IsOpen U) (c : IsPreconnected U) (h : Harmonic u U)
    (m : IsLocalMax u p ∨ IsLocalMin u p) (hp : p ∈ U) : EqOn u (fun _ => u p) U := by
  have j {v : ℂ → ℝ} (g : Harmonic v U) (b : IsLocalMax v p) :
      v =ᶠ[𝓝 p] fun _ => v p := by
    obtain ⟨R,a,s,t⟩ := smallMeans o g p hp
    obtain ⟨r,d,l⟩ := Metric.mem_nhds_iff.mp b
    filter_upwards [ball_mem_nhds p (lt_min a d)] with z hz
    by_cases e : z = p
    · rw [e]
    obtain ⟨i,j⟩ := lt_min_iff.mp (mem_ball.mp hz)
    have q := dist_pos.mpr e
    have u := (sphere_subset_closedBall.trans (closedBall_subset_ball i)).trans s
    have k (w) (hw : w ∈ sphere p (dist z p)) : v w ≤ v p :=
      l (mem_ball.mpr ((mem_sphere.mp hw).trans_lt j))
    exact (k z (mem_sphere.mpr rfl)).eq_or_lt.resolve_right fun f =>
      (strictCircle q (g.contDiffOn.continuousOn.mono u) k
        ⟨z,mem_sphere.mpr rfl,f⟩).ne (t _ q i)
  apply (p167_l15 h).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const c hp
  rcases m with m | m
  · exact j h m
  · filter_upwards [j h.neg (m.mono fun _ l => neg_le_neg l)] with z hz
    exact neg_injective hz
abbrev MaximumFromAverages := @exercise_7_2_12

def compactConvergence (F : ℕ → ℂ → ℝ) (u : ℂ → ℝ) (U : Set ℂ) :=
  ∀ K ⊆ U, IsCompact K → TendstoUniformlyOn F u atTop K

theorem theorem_7_2_6 {F : ℕ → ℂ → ℝ} (o : IsOpen U)
    (h : ∀ n, Harmonic (F n) U) (l : compactConvergence F u U) : Harmonic u U := by
  have k := ((tendstoLocallyUniformlyOn_iff_forall_isCompact o).mpr l).continuousOn
    (Eventually.of_forall fun n => (h n).contDiffOn.continuousOn).frequently
  apply (theorem_7_2_5 o k).mpr
  intro p hp
  obtain ⟨R,a,s⟩ := Metric.isOpen_iff.mp o p hp
  refine ⟨R,a,s,fun r d b => ?_⟩
  have j := (closedBall_subset_ball b).trans s
  have t := sphere_subset_closedBall.trans j
  apply eq_of_dist_eq_zero
  by_contra! e
  let ε := dist (circleAverage u p r) (u p)
  have q : 0 < ε := lt_of_le_of_ne dist_nonneg e.symm
  obtain ⟨n,w⟩ := (Metric.tendstoUniformlyOn_iff.mp
    (l _ j (isCompact_closedBall p r)) (ε/2) (half_pos q)).exists
  have f := (h n).contDiffOn.continuousOn
  have y := w p (mem_closedBall_self d.le)
  have g : dist (circleAverage u p r) (F n p) ≤ ε/2 := by
    rw [← p177_l32 (h n) s d.le b,Real.dist_eq,
      ← Real.circleAverage_sub ((k.mono t).circleIntegrable d.le) ((f.mono t).circleIntegrable d.le)]
    apply Real.abs_circleAverage_le_circleAverage_abs.trans
    apply Real.circleAverage_mono_on_of_le_circle (((k.sub f).abs.mono t).circleIntegrable d.le)
    intro z hz
    rw [abs_of_pos d] at hz
    simpa [Real.dist_eq] using (w z (sphere_subset_closedBall hz)).le
  exact (lt_irrefl ε) (calc
    ε ≤ _ := dist_triangle_right _ _ (F n p)
    _ < ε := by linarith)
abbrev CompactLimitHarmonic := @theorem_7_2_6

theorem p177_l10 (A B x y : ℝ) :
    A*((x+y)/2)+B = (A*x+B+(A*y+B))/2 := by ring
abbrev AffineMidpoint := p177_l10

theorem exercise_7_2_11 {f : ℝ → ℝ} (k : Continuous f)
    (m : ∀ a b, a < b → f ((a+b)/2) = (f a+f b)/2) :
    ∃ A B, ∀ x, f x = A*x+B := by
  have h (a b : ℝ) : f ((a+b)/2) = (f a+f b)/2 := by
    rcases lt_trichotomy a b with l | rfl | l
    · exact m a b l
    · rw [add_self_div_two,add_self_div_two]
    · simpa [add_comm] using m b a l
  let g : ℝ →+ ℝ := {
    toFun := fun x => f x - f 0
    map_zero' := sub_self _
    map_add' := fun x y => by have t := h (x+y) 0; rw [add_zero,h x y] at t; linarith }
  let L := g.toRealLinearMap (k.sub continuous_const)
  refine ⟨L 1,f 0,fun x => ?_⟩
  have t := L.map_smul x 1
  simp only [smul_eq_mul,mul_one] at t
  rw [mul_comm,← t]
  exact (sub_add_cancel _ _).symm
abbrev ContinuousMidpointAffine := @exercise_7_2_11

theorem exercise_7_2_14 (a : 0 < r) (h : Harmonic u (closedBall 0 r)) (e : u 0 = 0) :
    (1/2:ℝ) * (∫ t in -π..π, |u (circleMap 0 r t)|) =
      ∫ t in -π..π, max (u (circleMap 0 r t)) 0 := by
  have k := h.contDiffOn.continuousOn.comp_continuous (continuous_circleMap 0 r)
    (fun t => sphere_subset_closedBall (circleMap_mem_sphere 0 a.le t))
  have z := HarmonicOnNhd.circleAverage_eq (h.mono (show closedBall 0 |r| ⊆ closedBall (0:ℂ) r by rw [abs_of_pos a]))
  rw [symmetricAverage,smul_eq_mul,e,mul_eq_zero] at z
  have q := z.resolve_left (inv_ne_zero Real.two_pi_pos.ne')
  have b (x : ℝ) : max x 0 = (1/2:ℝ)*(|x|+x) := by
    rcases le_total x 0 with l | l
    · rw [max_eq_right l,abs_of_nonpos l]; ring
    · rw [max_eq_left l,abs_of_nonneg l]; ring
  simp_rw [b]
  simp only [Function.comp_def] at k
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
    (k.abs.intervalIntegrable _ _) (k.intervalIntegrable _ _),q,add_zero]
abbrev PositivePartMass := @exercise_7_2_14

end Lebl.GuideToCultivatingComplexAnalysis.Chapter07
