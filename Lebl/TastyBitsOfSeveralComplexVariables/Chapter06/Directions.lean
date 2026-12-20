import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.Parameters
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter01.Inverse
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Set Filter Metric Chapter01
open scoped Topology
variable {n : ℕ}

lemma along_segment {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {x y : E}
    {f : E → ℂ} {r : ℝ} (h : DifferentiableOn ℂ f (ball x r))
    (b : y ∈ ball x (r/2)) (v : f y ≠ 0) :
    AnalyticAt ℂ (fun t : ℂ => f (x + t • (y-x))) 0 ∧
    ¬ ∀ᶠ t : ℂ in 𝓝 0, f (x + t • (y-x)) = 0 := by
  let L (t : ℂ) := x + t • (y-x)
  have sub : MapsTo L (ball 0 2) (ball x r) := by
    intro t ht
    have c : ‖t‖ < 2 := by simpa [mem_ball] using ht
    unfold L
    rw [mem_ball,dist_eq_norm_sub,add_sub_cancel_left,norm_smul,← dist_eq_norm_sub]
    nlinarith [mem_ball.mp b,dist_nonneg (x := y) (y := x)]
  have d : DifferentiableOn ℂ (f ∘ L) (ball 0 2) :=
    h.comp (by unfold L; fun_prop) sub
  have z : (0:ℂ) ∈ ball 0 2 := mem_ball_self (by norm_num)
  refine ⟨d.analyticAt (isOpen_ball.mem_nhds z),fun e => ?_⟩
  have eq := Chapter03.extend_germ ⟨isOpen_ball,isConnected_ball (by norm_num)⟩
    d (differentiableOn_const 0) z e (show (1:ℂ) ∈ ball 0 2 by norm_num [mem_ball])
  exact v (by simpa [L] using eq)

def tilt (a : Space n) : (Space n × ℂ) ≃L[ℂ] (Space n × ℂ) where
  toFun z := (z.1 + z.2 • a,z.2)
  invFun z := (z.1 - z.2 • a,z.2)
  left_inv _ := by simp
  right_inv _ := by simp
  map_add' x y := by simp [add_smul]; abel
  map_smul' c x := by simp [smul_add,mul_smul]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem exercise_6_2_5 {f : Space n × ℂ → ℂ} (h : ∀ᶠ x in 𝓝 0, DifferentiableAt ℂ f x)
    (m : f 0 = 0) (t : ¬ f =ᶠ[𝓝 0] 0) {ε : ℝ} (e : 0 < ε) :
    ∃ a : Space n, ‖a‖ < ε ∧ (∀ z, ‖tilt a z - z‖ ≤ ε * ‖z‖) ∧
      ∃ k : ℕ, 0 < k ∧ analyticOrderAt (fun w => f (tilt a (0,w))) 0 = k := by
  obtain ⟨r,rp,s⟩ := Metric.mem_nhds_iff.mp h
  have d : DifferentiableOn ℂ f (ball 0 r) := fun _ b => (s b).differentiableWithinAt
  let w : ℂ := (r/4 : ℝ)
  have wp : 0 < ‖w‖ := norm_pos_iff.mpr (by simp [w,rp.ne'])
  have b : ((0:Space n),w) ∈ ball (0 : Space n × ℂ) (r/2) := by
    rw [mem_ball_zero_iff,Prod.norm_def,norm_zero,show ‖w‖ = r/4 by simp [w, abs_of_pos rp]]
    exact max_lt (by linarith) (by linarith)
  have c : ContinuousAt (fun x : Space n × ℂ => ‖x.2⁻¹ • x.1‖) (0,w) :=
    ((continuousAt_snd.inv₀ (norm_pos_iff.mp wp)).smul continuousAt_fst).norm
  obtain ⟨z,zr,za,ne⟩ : ∃ z : Space n × ℂ, z ∈ ball 0 (r/2) ∧ ‖z.2⁻¹ • z.1‖ < ε ∧
      z.2 ≠ 0 ∧ f z ≠ 0 := by
    by_contra! no
    have zero : EqOn f (fun _ => 0) (ball 0 r) := by
      apply Chapter03.extend_germ ⟨isOpen_ball,isConnected_ball rp⟩ d (differentiableOn_const 0)
        (ball_subset_ball (half_le_self rp.le) b)
      filter_upwards [isOpen_ball.mem_nhds b,c.eventually (gt_mem_nhds (by simpa using e :
        ‖w⁻¹ • (0:Space n)‖ < ε)),continuousAt_snd.eventually_ne (norm_pos_iff.mp wp)]
        with z hz a i using no z hz a i
    exact t (zero.eventuallyEq_of_mem (ball_mem_nhds _ rp))
  let a := z.2⁻¹ • z.1
  let g (u : ℂ) := f (tilt a (0,u))
  have w' : z = z.2 • (a,(1:ℂ)) := by
    apply Prod.ext <;> simp [a,smul_inv_smul₀ ne.1]
  have ha : AnalyticAt ℂ g 0 := Complex.analyticAt_iff_eventually_differentiableAt.mpr (by
    have l : Differentiable ℂ (fun u : ℂ => tilt a (0,u)) := by fun_prop
    have r : Tendsto (fun u : ℂ => tilt a (0,u)) (𝓝 0) (𝓝 0) := by
      simpa [tilt] using! l.continuous.tendsto 0
    exact (r.eventually h).mono fun _ m => m.comp _ (f := fun u => tilt a (0,u)) (l _))
  have hz : ¬ ∀ᶠ u in 𝓝 0, g u = 0 := by
    intro eq
    apply (along_segment d zr ne.2).2
    have lim : Tendsto (fun u : ℂ => u*z.2) (𝓝 0) (𝓝 0) := by
      simpa using (show Continuous (fun u : ℂ => u*z.2) by fun_prop).tendsto 0
    filter_upwards [lim.eventually eq] with u hu
    have E : u • z = (u*z.2) • (a,(1:ℂ)) := by rw [← smul_smul,← w']
    rw [sub_zero,zero_add,E]; simpa [g,tilt] using hu
  obtain ⟨k,v,cv,nv,ev⟩ := ha.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hz
  refine ⟨a,za,?_,k,Nat.pos_of_ne_zero ?_,ha.analyticOrderAt_eq_natCast.mpr ⟨v,cv,nv,ev⟩⟩
  · intro x
    have h : ‖x.2‖ ≤ ‖x‖ := by rw [Prod.norm_def]; exact le_max_right _ _
    change ‖(x.1 + x.2 • a - x.1,x.2-x.2)‖ ≤ _
    rw [add_sub_cancel_left,sub_self,Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _),norm_smul]
    rw [mul_comm]
    exact mul_le_mul za.le h (norm_nonneg _) e.le
  · rintro rfl
    exact nv (by simpa [g,tilt,show f (0,0) = 0 from m,eq_comm] using ev.self_of_nhds)
abbrev SmallPreparationShear := @exercise_6_2_5

section Lines
variable {f : Space n → ℂ} {k : ℕ}

private lemma line_coeff (d : ∀ᶠ x in 𝓝 0, DifferentiableAt ℂ f x) (v : Space n) :
    let g := fun t : ℂ => f (t • v)
    AnalyticAt ℂ g 0 ∧ ∀ j, p037_l34 j (p022_l31 f 0) v =
      iteratedDeriv j g 0 / j.factorial := by
  intro g
  let c (j : ℕ) := p037_l34 j (p022_l31 f 0) v
  have h : HasFPowerSeriesAt g (FormalMultilinearSeries.ofScalars ℂ c) 0 := by
    rw [hasFPowerSeriesAt_iff]
    have l : Tendsto (fun t : ℂ => t • v) (𝓝 0) (𝓝 0) := by
      simpa using (show Continuous (fun t : ℂ => t • v) by fun_prop).tendsto 0
    filter_upwards [l.eventually (p169_l10 d)] with t a
    have e (j) := (a.2 j).2 t v
    simpa only [sub_zero,zero_add,FormalMultilinearSeries.coeff_ofScalars,smul_eq_mul,c,g,e]
      using a.1
  have an : AnalyticAt ℂ g 0 := ⟨_,h⟩
  refine ⟨an,fun j => ?_⟩
  have e := h.eq_formalMultilinearSeries an.hasFPowerSeriesAt
  simpa only [FormalMultilinearSeries.coeff_ofScalars,c] using
    congrArg (fun P : FormalMultilinearSeries ℂ ℂ ℂ => P.coeff j) e

theorem p174_l34 (d : ∀ᶠ x in 𝓝 0, DifferentiableAt ℂ f x) (v : Space n) :
    definition_6_2_1 0 f ≤ analyticOrderAt (fun t : ℂ => f (t • v)) 0 := by
  obtain ⟨an,h⟩ := line_coeff d v
  rcases an.eventually_eq_zero_or_eventually_ne_zero with e|e
  · rw [analyticOrderAt_eq_top.mpr e]; exact le_top
  have ne : ¬ ∀ᶠ t : ℂ in 𝓝 0, f (t • v) = 0 := fun q =>
    (e.and (q.filter_mono nhdsWithin_le_nhds)).exists.elim fun _ i => i.1 i.2
  obtain ⟨j,g,dg,nz,u⟩ := an.exists_eventuallyEq_pow_smul_nonzero_iff.mpr ne
  have ord := an.analyticOrderAt_eq_natCast.mpr ⟨g,dg,nz,u⟩
  rw [ord]
  have nonzero : p037_l34 j (p022_l31 f 0) v ≠ 0 := by
    rw [h]
    exact div_ne_zero ((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero an).mp ord).2
      (by exact_mod_cast j.factorial_ne_zero)
  by_contra bad
  apply nonzero
  suffices (fun α : (p018_l79 (n := n)) ⁻¹' {j} =>
      p022_l31 f 0 α.val * p018_l35 v α.val) = 0 by
    unfold p037_l34
    rw [this]; exact tsum_zero
  funext α
  have l : p018_l79 α.val = j := α.property
  have z : p022_l31 f 0 α.val = 0 := by
    by_contra q
    exact bad (iInf_le_of_le α.val (iInf_le_of_le q (by rw [l])))
  simp [z]
abbrev AmbientOrderBoundsLineOrder := @p174_l34

private lemma initial_form (d : ∀ᶠ x in 𝓝 0, DifferentiableAt ℂ f x)
    (a : definition_6_2_1 0 f = k) :
    Differentiable ℂ (p037_l34 k (p022_l31 f 0)) ∧
      ¬ (p037_l34 k (p022_l31 f 0) =ᶠ[𝓝 0] 0) := by
  classical
  let S := (p018_l79 (n := n)) ⁻¹' {k}
  let c := p022_l31 f 0
  letI : Fintype S := ((p169_l10 d).self_of_nhds.2 k).1.fintype
  constructor
  · change Differentiable ℂ (fun z => ∑' α : S, c α.val * p018_l35 z α.val)
    simp only [tsum_fintype,p018_l35]
    fun_prop
  intro zero
  have h : Expands 0 (S.indicator c) 0 := by
    filter_upwards [zero] with z e
    have eq : p019_l30 (S.indicator c) 0 z =
        S.indicator (fun α => c α * p018_l35 z α) := by
      funext α
      by_cases h : α ∈ S <;> simp [p019_l30,h]
    rw [p019_l57,eq,← hasSum_subtype_iff_indicator]
    change HasSum (fun α : S => c α.val * p018_l35 z α.val) ((0 : Space n → ℂ) z)
    rw [← e]
    exact (hasSum_fintype _).summable.hasSum
  have z : Expands (0:Space n) 0 0 := Eventually.of_forall fun _ => by unfold p019_l57 p019_l30; simp
  obtain ⟨α,b,m⟩ := (p169_l27.mp a).2
  have e := congrFun ((unique_coeff h).trans (unique_coeff z).symm) α
  have ne : (p018_l82 α : ℂ) ≠ 0 := by
    unfold p018_l82; exact_mod_cast Finset.prod_ne_zero_iff.mpr (fun _ _ => Nat.factorial_ne_zero _)
  simpa [show α ∈ S from b,c,p022_l31,ne,m] using e

theorem p174_l39 {f : Space (n+1) → ℂ} (d : ∀ᶠ x in 𝓝 0, DifferentiableAt ℂ f x)
    (a : definition_6_2_1 0 f = k) (B : (Space n × ℂ) ≃L[ℂ] Space (n+1))
    {ε : ℝ} (e : 0 < ε) :
    ∃ b : Space n, ‖b‖ < ε ∧ analyticOrderAt (fun t : ℂ => f (B (tilt b (0,t)))) 0 = k := by
  let H := p037_l34 k (p022_l31 f 0)
  obtain ⟨dh,nz⟩ := initial_form d a
  have c : ContinuousAt (fun x : Space n × ℂ => ‖x.2⁻¹ • x.1‖) (0,1) :=
    ((continuousAt_snd.inv₀ one_ne_zero).smul continuousAt_fst).norm
  obtain ⟨z,l,m,h⟩ : ∃ z : Space n × ℂ, ‖z.2⁻¹ • z.1‖ < ε ∧ z.2 ≠ 0 ∧ H (B z) ≠ 0 := by
    by_contra! bad
    have zero : EqOn (H ∘ B) 0 univ := by
      apply Chapter03.extend_germ ⟨isOpen_univ,isConnected_univ⟩
        (dh.comp B.differentiable).differentiableOn (differentiableOn_const 0) (mem_univ (0,1))
      filter_upwards [c.eventually (gt_mem_nhds (by simpa using e :
        ‖(1:ℂ)⁻¹ • (0:Space n)‖ < ε)),continuousAt_snd.eventually_ne one_ne_zero]
        with z u v using bad z u v
    exact nz (Eventually.of_forall fun x => by
      simpa [H] using zero (mem_univ (B.symm x)))
  let b := z.2⁻¹ • z.1
  let v := B (b,1)
  have t : H v ≠ 0 := by
    intro j
    apply h
    have eq : z.2 • v = B z := by
      rw [show v = B (b,1) from rfl,← map_smul]
      congr 1; apply Prod.ext <;> simp [b,smul_inv_smul₀ m]
    rw [← eq,show H (z.2 • v) = z.2 ^ k * H v from
      ((p169_l10 d).self_of_nhds.2 k).2 _ _,j,mul_zero]
  obtain ⟨an,coeff⟩ := line_coeff d v
  refine ⟨b,l,?_⟩
  rw [show (fun t : ℂ => f (B (tilt b (0,t)))) = (fun t : ℂ => f (t • v)) by
    funext t
    rw [show t • v = B (t • (b,1)) from (B.map_smul t (b,1)).symm]
    simp [tilt]]
  refine (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero an).mpr
    ⟨(natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero an).mp (a ▸ p174_l34 d v),?_⟩
  intro q
  exact t ((coeff k).trans (by rw [q,zero_div]))
abbrev SmallShearRealizesOrder := @p174_l39

theorem exercise_6_3_3 {U : Set (Space n)} {f : Space n → ℂ} (u : Chapter00.Domain U)
    (d : DifferentiableOn ℂ f U) {x} (m : x ∈ U) (z : f x = 0) :
    ¬ IsSimplyConnected (regularSet U f) := by
  intro sc
  obtain ⟨b,hb,nb⟩ := sc.nonempty
  have a : ¬ EqOn f 0 U := fun t => nb (t hb)
  have v := of_joint u.1 d
  have o := (p041_l37 u v a).1
  obtain ⟨r,rp,s⟩ := Metric.mem_nhds_iff.mp (u.1.mem_nhds m)
  obtain ⟨y,h,hy⟩ := mem_closure_iff_nhds.mp ((p041_l37 u v a).2 m) _
    (ball_mem_nhds x (half_pos rp))
  let L (t : ℂ) := x + t • (y-x)
  obtain ⟨analytic,ne⟩ := along_segment (d.mono s) h (show f y ≠ 0 from hy.2)
  obtain ⟨k,g,dg,ng,e⟩ := analytic.exists_eventuallyEq_pow_smul_nonzero_iff.mpr ne
  have pos : 0 < k := Nat.pos_of_ne_zero (by
    rintro rfl; exact ng (by simpa [z,eq_comm] using e.self_of_nhds))
  have order : analyticOrderAt (f ∘ L) 0 = k :=
    analytic.analyticOrderAt_eq_natCast.mpr ⟨g,dg,ng,e⟩
  obtain ⟨G,c,l⟩ := Complex.exists_continuousOn_pow_eq sc o
    (d.continuousOn.mono (show regularSet U f ⊆ U from inter_subset_left))
    (by rintro ⟨w,hw,t⟩; exact hw.2 t) (Nat.succ_ne_zero k)
  have D : DifferentiableOn ℂ G (regularSet U f) := by
    intro w hw
    have ng : G w ≠ 0 := fun t => hw.2 (by rw [← l,t]; simp)
    let P (t : ℂ) := t^(k+1)
    have pd : Differentiable ℂ P := by unfold P; fun_prop
    have der := (hasDerivAt_id' (G w)).pow (k+1)
    have nz : ((k+1:ℕ):ℂ) * G w ^ (k+1-1) * 1 ≠ 0 := by simp [ng]; exact_mod_cast Nat.succ_ne_zero k
    obtain ⟨H,r,s⟩ := local_inverse isOpen_univ pd.differentiableOn (mem_univ (G w))
      der.hasFDerivAt (by
        intro t u h
        apply mul_right_cancel₀ nz
        simpa [smul_eq_mul,mul_comm] using h)
    change ∀ᶠ t in 𝓝 (G w ^ (k+1)), _ at s
    rw [l] at s
    refine ((s.self_of_nhds.2.comp w (d.differentiableAt (u.1.mem_nhds hw.1))).congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [(c.continuousAt (o.mem_nhds hw)).eventually r] with j hj
    simpa [P,l,Function.comp] using hj.symm
  have bound : p040_l43 U (regularSet U f) G := by
    intro w hw
    refine ⟨max 1 (‖f w‖+1),?_⟩
    filter_upwards [((d.continuousOn.continuousAt (u.1.mem_nhds hw)).norm.eventually
      (gt_mem_nhds (show ‖f w‖ < ‖f w‖+1 by linarith))).filter_mono nhdsWithin_le_nhds] with j hj
    rcases le_total ‖G j‖ 1 with h|h
    · exact h.trans (le_max_left _ _)
    calc
      ‖G j‖ = ‖G j‖ ^ 1 := (pow_one _).symm
      _ ≤ ‖G j‖ ^ (k+1) := pow_le_pow_right₀ h (by omega)
      _ = ‖f j‖ := by rw [← norm_pow,l]
      _ ≤ _ := hj.le.trans (le_max_right (1:ℝ) _)
  obtain ⟨F,hF,rF,_⟩ := theorem_1_6_1 u v a (of_joint o D) bound
  have pow : EqOn (F^(k+1)) f U := p041_l35 u v a ((joint u.1 hF).continuousOn.pow _)
    d.continuousOn fun j hj => by rw [Pi.pow_apply,rF hj,l]
  have cL : Differentiable ℂ L := by unfold L; fun_prop
  have T : Tendsto L (𝓝 0) (𝓝 x) := by simpa [L] using cL.continuous.tendsto 0
  have AF : AnalyticAt ℂ (F ∘ L) 0 := Complex.analyticAt_iff_eventually_differentiableAt.mpr
    ((T.eventually (u.1.eventually_mem m)).mono fun _ j =>
      ((joint u.1 hF).differentiableAt (u.1.mem_nhds j)).comp _ (cL _))
  have eq : (F ∘ L)^(k+1) =ᶠ[𝓝 0] f ∘ L :=
    (T.eventually (u.1.eventually_mem m)).mono fun _ j => pow j
  have count : analyticOrderNatAt ((F ∘ L)^(k+1)) 0 = k := by
    rw [analyticOrderNatAt,analyticOrderAt_congr eq,order]; simp
  rw [analyticOrderNatAt_pow AF,smul_eq_mul] at count
  rcases Nat.eq_zero_or_pos (analyticOrderNatAt (F ∘ L) 0) with j|j
  · rw [j,mul_zero] at count; omega
  · nlinarith
abbrev NonemptyZerosObstructSimpleConnectivity := @exercise_6_3_3

end Lines
end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
