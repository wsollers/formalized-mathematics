import Lebl.GuideToCultivatingComplexAnalysis.Chapter07.Harnack
import Lebl.GuideToCultivatingComplexAnalysis.Chapter05.Punctures
import Lebl.GuideToCultivatingComplexAnalysis.Chapter05.Applications

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter07
open Set Metric Filter Complex InnerProductSpace Chapter02 Chapter05
open scoped Topology
variable {U : Set ℂ} {p x : ℂ} {u v : ℂ → ℝ} {R r : ℝ}

def poleLog (p : ℂ) (z : ℂ) := Real.log ‖z-p‖

lemma logH (p : ℂ) : Harmonic (poleLog p) {p}ᶜ :=
  proposition_7_1_7 isOpen_compl_singleton (F := fun z => z-p)
    (fun _ _ => differentiableAt_id.sub_const _) fun _ hz => sub_ne_zero.mpr hz

lemma logDown (p : ℂ) : Tendsto (poleLog p) (𝓝[≠] p) atBot := by
  apply Real.tendsto_log_nhdsNE_zero.comp (f := fun z : ℂ => ‖z-p‖)
  apply tendsto_nhdsWithin_iff.mpr
  exact ⟨by simpa using (((continuous_id.sub continuous_const).norm.tendsto p).mono_left
    (nhdsWithin_le_nhds (s := {p}ᶜ)) : Tendsto (fun z => ‖z-p‖) _ (𝓝 ‖p-p‖)),
    eventually_mem_nhdsWithin.mono fun _ hz => norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz)⟩

theorem p183_l28 : ¬∃ u, HarmonicAt u 0 ∧ (poleLog 0 =ᶠ[𝓝[≠] 0] u) := by
  rintro ⟨g,d,e⟩
  obtain ⟨z,hz,h,l⟩ := (e.and (((logDown 0).eventually (eventually_lt_atBot (g 0-1))).and
    (d.analyticAt.continuousAt.continuousWithinAt.eventually
      (lt_mem_nhds (show g 0-1 < g 0 by linarith))))).exists
  exact h.not_ge (l.le.trans_eq hz.symm)
abbrev LogThresholdObstruction := p183_l28

lemma offCenter (a : 0 < r) : sphere p r ⊆ {p}ᶜ := by
  intro z hz
  exact dist_pos.mp (a.trans_eq (mem_sphere.mp hz).symm)

lemma annulusMax (a : 0 < r) (m : x ∈ ball p R) (j : r < dist x p)
    (c : ContinuousOn u (closedBall p R \ {p})) (h : Harmonic u (ball p R \ {p}))
    (b : ∀ z ∈ sphere p R, u z ≤ 0) (t : ∀ z ∈ sphere p r, u z ≤ 0) : u x ≤ 0 := by
  let A := ball p R ∩ {z | r < dist z p}
  have o : IsOpen A := isOpen_ball.inter (isOpen_lt continuous_const (by fun_prop))
  have s : closure A ⊆ closedBall p R \ {p} := by
    intro z hz
    have d := closure_inter_subset_inter_closure _ _ hz
    have e : r ≤ dist z p := closure_lt_subset_le continuous_const
      (by fun_prop : Continuous (fun w => dist w p)) d.2
    exact ⟨closure_ball_subset_closedBall d.1,dist_pos.mp (a.trans_le e)⟩
  have k : A ⊆ ball p R \ {p} := fun _ hz => ⟨hz.1,dist_pos.mp (a.trans hz.2)⟩
  have n : x ∈ A := ⟨m,j⟩
  obtain ⟨q,hq,l⟩ := boundaryMax o (isBounded_ball.subset inter_subset_left)
    ⟨_,n⟩ (c.mono s) (h.mono k)
  apply (l x (subset_closure n)).trans
  rcases frontier_inter_subset _ _ hq with y | y
  · exact b _ (by rw [← frontier_ball _ (pos_of_mem_ball m).ne']; exact y.1)
  exact t _ (mem_sphere.mpr (Eq.symm (frontier_lt_subset_eq continuous_const
    (by fun_prop : Continuous (fun w => dist w p)) y.2)))

lemma gluePoint (o : IsOpen U) (hp : p ∈ U) (a : 0 < R)
    (d : Harmonic u (U \ {p})) (g : Harmonic v (ball p R))
    (e : EqOn u v (ball p R \ {p})) :
    ∃ F, Harmonic F U ∧ EqOn F u (U \ {p}) := by
  refine ⟨Function.update u p (v p),fun z hz => ?_,fun _ hw => Function.update_of_ne hw.2 _ _⟩
  by_cases b : z = p
  · subst z
    apply (harmonicAt_congr_nhds _).mp (g _ (mem_ball_self a))
    filter_upwards [ball_mem_nhds p a] with w hw
    by_cases l : w = p
    · simp [l]
    rw [Function.update_of_ne l,e ⟨hw,l⟩]
  apply (harmonicAt_congr_nhds _).mp (d z ⟨hz,b⟩)
  filter_upwards [isOpen_ne.mem_nhds b] with w hw
  exact (Function.update_of_ne hw _ _).symm

lemma poissonRemainder (a : 0 < R) (s : closedBall p R ⊆ U) (h : Harmonic u (U \ {p})) :
    Harmonic (extension p R u) (ball p R) ∧
    ContinuousOn (u-extension p R u) (closedBall p R \ {p}) ∧
    Harmonic (u-extension p R u) (ball p R \ {p}) ∧
    EqOn (u-extension p R u) 0 (sphere p R) := by
  have k := h.contDiffOn.continuousOn
  obtain ⟨g,c,e⟩ := corollary_7_2_4 a (k.mono (fun _ hw =>
    ⟨s (sphere_subset_closedBall hw),offCenter a hw⟩))
  exact ⟨g,(k.mono fun _ hw => ⟨s hw.1,hw.2⟩).sub (c.mono sdiff_subset),
    (h.mono fun _ hw => ⟨s (ball_subset_closedBall hw.1),hw.2⟩).sub (g.mono sdiff_subset),
    fun _ hw => sub_eq_zero.mpr (e hw).symm⟩

lemma barrier (a : 0 < R) (b : R < 1) (c : ContinuousOn u (closedBall p R \ {p}))
    (h : Harmonic u (ball p R \ {p})) (e : ∀ z ∈ sphere p R, u z ≤ 0)
    (t : ∀ ε > 0, ∀ᶠ z in 𝓝[≠] p, u z + ε*poleLog p z ≤ 0)
    (m : x ∈ ball p R \ {p}) : u x ≤ 0 := by
  have j : 0 < dist x p := dist_pos.mpr m.2
  have l : ∀ᶠ ε in 𝓝[>] (0:ℝ), u x + ε*poleLog p x ≤ 0 := by
    filter_upwards [self_mem_nhdsWithin] with ε he
    obtain ⟨δ,d,L⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp (t ε he))
    obtain ⟨r,f,g⟩ := exists_between (lt_min d j)
    apply annulusMax f m.1 (lt_min_iff.mp g).2
      (c.add (((logH p).contDiffOn.continuousOn.mono (fun _ hw => hw.2)).const_smul ε))
      (h.add ((logH p).const_smul.mono (fun _ hw => hw.2)))
    · intro w hw
      have E : poleLog p w ≤ 0 := by
        rw [poleLog,← dist_eq_norm,mem_sphere.mp hw]
        exact Real.log_nonpos a.le b.le
      exact add_nonpos (e _ hw) (mul_nonpos_of_nonneg_of_nonpos (le_of_lt he) E)
    intro w hw
    exact L (mem_ball.mpr ((mem_sphere.mp hw).trans_lt (lt_min_iff.mp g).1)) (offCenter f hw)
  simpa using le_of_tendsto (show Tendsto (fun ε => u x + ε*poleLog p x)
    (𝓝[>] (0:ℝ)) (𝓝 (u x + 0*poleLog p x)) from
    (continuous_const.add (continuous_id.mul continuous_const)).continuousWithinAt) l

theorem equation_7_2 (t : Tendsto (fun z => u z / poleLog p z) (𝓝[≠] p) (𝓝 0))
    {ε : ℝ} (a : 0 < ε) :
    ∀ᶠ z in 𝓝[≠] p, u z + ε*poleLog p z ≤ 0 ∧ -u z + ε*poleLog p z ≤ 0 := by
  filter_upwards [(logDown p).eventually (eventually_lt_atBot 0),
    t.eventually (Ioo_mem_nhds (neg_lt_zero.mpr a) a)] with z hz h
  exact ⟨by linarith [(lt_div_iff_of_neg hz).mp h.1],by linarith [(div_lt_iff_of_neg hz).mp h.2]⟩
abbrev TwoSidedLogControl := @equation_7_2

theorem theorem_7_3_1 (o : IsOpen U) (hp : p ∈ U) (h : Harmonic u (U \ {p}))
    (t : Tendsto (fun z => u z / Real.log ‖z-p‖) (𝓝[≠] p) (𝓝 0)) :
    ∃ F, Harmonic F U ∧ EqOn F u (U \ {p}) := by
  obtain ⟨R,a,s⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (o.mem_nhds hp) (ball_mem_nhds p one_pos))
  have b : R < 1 := by
    have i := (s (show p+(R:ℂ) ∈ closedBall p R by simp [mem_closedBall,dist_eq_norm,abs_of_pos a])).2
    simpa [mem_ball,dist_eq_norm,abs_of_pos a] using i
  obtain ⟨g,c,d,e⟩ := poissonRemainder a (s.trans inter_subset_left) h
  have l := (g _ (mem_ball_self a)).analyticAt.continuousAt.continuousWithinAt.tendsto.div_atBot (logDown p)
  have j : Tendsto (fun z => (u-extension p R u) z / poleLog p z) (𝓝[≠] p) (𝓝 0) := by
    simpa [poleLog,sub_div] using t.sub l
  apply gluePoint o hp a h g
  intro z hz
  have y := barrier a b c d (fun _ hw => (e hw).le)
    (fun ε i => (equation_7_2 j i).mono fun _ h => h.1) hz
  have x := barrier a b c.neg d.neg (fun _ hw => by simp [e hw])
    (fun ε i => (equation_7_2 j i).mono fun _ h => h.2) hz
  exact sub_eq_zero.mp (le_antisymm y (neg_nonpos.mp x))
abbrev SublogarithmicRemoval := @theorem_7_3_1

theorem exercise_7_2_13 (o : IsOpen U) (hp : p ∈ U) (k : ContinuousOn u U)
    (h : Harmonic u (U \ {p})) : Harmonic u U := by
  have l := (k.continuousAt (o.mem_nhds hp)).continuousWithinAt.tendsto.div_atBot (logDown p)
  obtain ⟨F,d,e⟩ := theorem_7_3_1 o hp h l
  have j : F =ᶠ[𝓝[≠] p] u := by
    filter_upwards [self_mem_nhdsWithin,(o.eventually_mem hp).filter_mono nhdsWithin_le_nhds] with z n m
    exact e ⟨m,n⟩
  have v := tendsto_nhds_unique ((d p hp).analyticAt.continuousAt.continuousWithinAt.tendsto.congr' j)
    (k.continuousAt (o.mem_nhds hp)).continuousWithinAt.tendsto
  exact harmCongr o d fun z hz => by
    by_cases b : z = p
    · rwa [b]
    exact e ⟨hz,b⟩
abbrev ContinuousPointRemoval := @exercise_7_2_13

theorem exercise_7_3_3 {A B : ℝ} (o : IsOpen U) (hp : p ∈ U)
    (d : Harmonic u U) (g : Harmonic v U)
    (e : ∀ z ∈ U \ {p}, u z-A*poleLog p z = v z-B*poleLog p z) :
    A = B ∧ EqOn u v U := by
  have l := ((d.sub g) _ hp).analyticAt.continuousAt.continuousWithinAt.tendsto.div_atBot (logDown p)
  have t : Tendsto (fun _ : ℂ => A-B) (𝓝[≠] p) (𝓝 0) := by
    apply l.congr'
    filter_upwards [self_mem_nhdsWithin,(o.eventually_mem hp).filter_mono nhdsWithin_le_nhds,
      (logDown p).eventually (eventually_lt_atBot 0)] with z hz m j
    rw [div_eq_iff j.ne,Pi.sub_apply]
    linarith [e z ⟨m,hz⟩]
  have a := sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds t)
  subst B
  have k : EqOn u v (U \ {p}) := fun z hz => sub_right_injective.mp (e z hz)
  have q : u =ᶠ[𝓝[≠] p] v := by
    filter_upwards [self_mem_nhdsWithin,(o.eventually_mem hp).filter_mono nhdsWithin_le_nhds] with z n m
    exact k ⟨m,n⟩
  refine ⟨rfl,fun z hz => ?_⟩
  by_cases b : z = p
  · subst z
    exact tendsto_nhds_unique ((d p hp).analyticAt.continuousAt.continuousWithinAt.tendsto.congr' q)
      (g p hp).analyticAt.continuousAt.continuousWithinAt.tendsto
  exact k ⟨hz,b⟩
abbrev UniqueLogCoefficient := @exercise_7_3_3

end Lebl.GuideToCultivatingComplexAnalysis.Chapter07
