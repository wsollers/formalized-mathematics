import Lebl.GuideToCultivatingComplexAnalysis.Chapter07.Reflection
import Lebl.BasicAnalysis1.Chapter05.Grids
import Lebl.BasicAnalysis1.Chapter05.Continuity

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter07
open Set Metric Complex Filter Bornology Chapter02 Chapter03 Chapter05 InnerProductSpace
open scoped Real
open scoped Topology ComplexConjugate
variable {u v : ℂ → ℝ} {f : ℂ → ℂ} {ψ : ℝ → ℝ}

lemma uniqueTraceNearZero {g : ℂ → ℂ} (d : Holomorphic f {0}ᶜ)
    (h : Holomorphic g {0}ᶜ) (e : EqOn f g (sphere 0 1)) : f =ᶠ[𝓝[≠] 0] g := by
  let V := ball (0:ℂ) 2 \ {0}
  have o : IsOpen V := isOpen_ball.sdiff isClosed_singleton
  have a : (1:ℂ) ∈ V := by norm_num [V,mem_ball]
  have c : (1:ℂ) ∈ closure ({z | f z = g z} \ {1}) := by
    have t : Tendsto (circleMap 0 1) (𝓝[≠] (0:ℝ)) (𝓝 1) := by
      simpa [circleMap] using ((continuous_circleMap 0 1).tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    apply mem_closure_iff_nhds.mpr
    intro W hw
    obtain ⟨x,b,n,j⟩ := ((t.eventually (eventually_mem_set.mpr hw)).and
      (eventually_mem_nhdsWithin.and (mem_nhdsWithin_of_mem_nhds
        (ball_mem_nhds 0 Real.two_pi_pos) : ∀ᶠ x : ℝ in 𝓝[≠] 0, x ∈ ball 0 (2*π)))).exists
    refine ⟨_,b,e (circleMap_mem_sphere 0 zero_le_one x),fun m => n ?_⟩
    exact eq_of_circleMap_eq one_ne_zero (by simpa [Real.dist_eq] using mem_ball.mp j)
      (show circleMap 0 1 x = circleMap 0 1 0 by simpa [circleMap] using
        (show circleMap 0 1 x = 1 from m))
  have D : Holomorphic f V := fun z hz => d z hz.2
  have H : Holomorphic g V := fun z hz => h z hz.2
  have E := (((p027_l15 o).mp D).analyticOnNhd o).eqOn_of_preconnected_of_mem_closure
    (((p027_l15 o).mp H).analyticOnNhd o) (puncturedConnected _ (by norm_num)) a c
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (ball_mem_nhds (0:ℂ) (show (0:ℝ) < 2 by norm_num))] with z n m
  exact E ⟨m,n⟩

theorem exercise_7_1_7_b (h : Harmonic u univ) (d : Holomorphic f {0}ᶜ)
    (e : ∀ z ∈ sphere (0:ℂ) 1, f z = ↑(u z)) (b : Pole f 0) :
    ∃ P : Polynomial ℂ, ∀ z, u z = (P.eval z).re := by
  obtain ⟨G,D,E⟩ := h.exists_analyticOnNhd_univ_re_eq
  have H : Differentiable ℂ G := fun z => (D z trivial).differentiableAt
  let L := conj ∘ G ∘ conj
  have A : Differentiable ℂ L := fun z => by
    simpa only [conj_conj] using (H (conj z)).conj_conj
  have k : f =ᶠ[𝓝[≠] 0] (fun z => (G z + L z⁻¹)/2) := by
    apply uniqueTraceNearZero d (fun z hz =>
      ((H z).add ((A _).comp z (differentiableAt_fun_id.inv (show z ≠ 0 from hz)))).div_const _)
    intro z hz
    dsimp only; rw [e z hz,← E]; simp only [Pi.div_apply, Pi.add_apply, Pi.inv_apply, Function.comp_apply, ← unitInverse hz]
    apply Complex.ext <;> simp [L,div_re,div_im] <;> ring
  have P : Pole (InfinityGerm G) 0 := by
    refine ⟨p128_l24 H,tendsto_norm_atTop_iff_cobounded.mp (tendsto_atTop.2 ?_)⟩
    intro M
    have l : Tendsto (conj : ℂ → ℂ) (𝓝[≠] 0) (𝓝[≠] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨by simpa using (continuous_conj.tendsto (0:ℂ)).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ)),?_⟩
      filter_upwards [self_mem_nhdsWithin] with z hz
      simpa using (show z ≠ 0 from hz)
    have t := (tendsto_norm_cobounded_atTop.comp b.2).comp l
    filter_upwards [l.eventually k,t.eventually (eventually_ge_atTop (M+‖G 0‖+1)),
      ((H.continuous.continuousAt (x := 0)).norm.tendsto.comp
        (l.mono_right nhdsWithin_le_nhds)).eventually (gt_mem_nhds (lt_add_one ‖G 0‖))]
      with z ez j q
    have m := norm_add_le (G (conj z)) (L (conj z)⁻¹)
    change M+‖G 0‖+1 ≤ ‖f (conj z)‖ at j
    change ‖G (conj z)‖ < ‖G 0‖+1 at q
    rw [ez,norm_div,Complex.norm_ofNat] at j
    change M ≤ ‖G (1/z)‖
    rw [one_div]
    have r : ‖L (conj z)⁻¹‖ = ‖G z⁻¹‖ := by simp [L]
    rw [r] at m
    by_cases y : M ≤ 0
    · exact y.trans (norm_nonneg _)
    linarith [norm_nonneg (G 0)]
  obtain ⟨Q,_,q⟩ := (exercise_5_2_18 H).1.mp P
  exact ⟨Q,fun z => by rw [← q,← E]⟩
abbrev PoleForcesPolynomial := @exercise_7_1_7_b

def stepTerm (q : ℕ → ℝ) (x : ℝ) (n : ℕ) :=
  if q n ≤ x then (1:ℝ)/2/2^n else 0

def p176_l41 (q : ℕ → ℝ) (x : ℝ) := ∑' n, stepTerm q x n
abbrev JumpSeries := p176_l41

lemma stepSum (q : ℕ → ℝ) (x : ℝ) : Summable (stepTerm q x) := by
  apply Summable.of_nonneg_of_le _ _ (summable_geometric_two' 1)
  · intro i; unfold stepTerm; split <;> positivity
  intro i; unfold stepTerm; split
  · exact le_rfl
  positivity

theorem exercise_7_2_10_a (q : ℕ → ℝ) :
    Monotone (JumpSeries q) ∧ (∀ x, JumpSeries q x ∈ Icc (0:ℝ) 1) ∧
      Lebl.BasicAnalysis1.Chapter05.RI (JumpSeries q) 0 1 ∧
      IntervalIntegrable (JumpSeries q) MeasureTheory.volume 0 1 ∧
      ∀ n, q n ∈ Ioc (0:ℝ) 1 → ¬ContinuousWithinAt (JumpSeries q) (Icc 0 1) (q n) := by
  have l (x y : ℝ) (h : x ≤ y) (i : ℕ) : stepTerm q x i ≤ stepTerm q y i := by
    unfold stepTerm
    by_cases j : q i ≤ x
    · simp [j,j.trans h]
    rw [if_neg j]; split <;> positivity
  have m : Monotone (JumpSeries q) :=
    fun x y h => (stepSum q x).tsum_le_tsum (l x y h) (stepSum q y)
  refine ⟨m,fun x => ⟨tsum_nonneg (fun i => by unfold stepTerm; split <;> positivity),?_⟩,
    Lebl.BasicAnalysis1.Chapter05.exercise_5_2_14_a zero_le_one (m.monotoneOn _),
    m.intervalIntegrable,fun n hn c => ?_⟩
  · refine ((stepSum q x).tsum_le_tsum ?_ (summable_geometric_two' 1)).trans_eq
      (tsum_geometric_two' 1)
    intro i; unfold stepTerm; split
    · exact le_rfl
    positivity
  let a : ℝ := 1/2/2^n
  have p : 0 < a := by unfold a; positivity
  have lft : 𝓝[<] (q n) ≤ 𝓝[Icc 0 1] (q n) := by
    rw [← nhdsWithin_Ioo_eq_nhdsLT hn.1]
    exact nhdsWithin_mono _ fun _ hw => ⟨hw.1.le,hw.2.le.trans hn.2⟩
  obtain ⟨x,hx,j⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT hn.1)).and
    ((c.tendsto.mono_left lft).eventually
      (lt_mem_nhds (sub_lt_self (JumpSeries q (q n)) p)))).exists
  have b := (stepSum q (q n)).sub (stepSum q x)
  have y := b.le_tsum n (fun i _ => sub_nonneg.mpr (l x (q n) hx.2.le i))
  rw [(stepSum q (q n)).tsum_sub (stepSum q x)] at y
  have k : a ≤ JumpSeries q (q n) - JumpSeries q x := by
    simpa [stepTerm,hx.2.not_ge,JumpSeries,p176_l41,a] using y
  linarith
abbrev GeometricJumpDiscontinuities := exercise_7_2_10_a

lemma phaseDescent (p : Function.Periodic ψ (2*π)) (a b : ℝ)
    (e : circleMap 0 1 a = circleMap 0 1 b) : ψ a = ψ b := by
  obtain ⟨n,j⟩ := (circleMap_eq_circleMap_iff 0 one_ne_zero).mp e
  have q : a = b+n*(2*π) := by simpa [mul_assoc] using congrArg im j
  rw [q,p.int_mul n b]

lemma phaseTrace (p : Function.Periodic ψ (2*π)) (c : Continuous ψ) :
    ContinuousOn (ψ ∘ arg) (sphere (0:ℂ) 1) := by
  intro z hz
  have k : ‖z‖ = 1 := by simpa [mem_sphere] using hz
  have n : z ≠ 0 := norm_pos_iff.mp (by rw [k]; exact one_pos)
  have a : ContinuousAt (fun w => arg (w/z)) z :=
    (continuousAt_arg (by simpa [div_self n] using one_mem_slitPlane)).comp
      (continuousAt_id.div_const z)
  have H : ContinuousAt (fun w => ψ (arg (w/z)+arg z)) z :=
    c.continuousAt.comp (a.add_const _)
  apply H.continuousWithinAt.congr
  · intro w hw
    have t : ‖w‖ = 1 := by simpa [mem_sphere] using hw
    apply phaseDescent p
    have r := norm_mul_exp_arg_mul_I (w/z)
    rw [norm_div,t,k,div_one,ofReal_one,one_mul] at r
    have s := norm_mul_exp_arg_mul_I z
    have v := norm_mul_exp_arg_mul_I w
    simp only [t,k,ofReal_one,one_mul] at s v
    simp [circleMap,add_mul,Complex.exp_add,r,s,v,div_mul_cancel₀ _ n]
  · simp [div_self n]

theorem exercise_7_2_10_c (p : Function.Periodic ψ (2*π)) (c : Continuous ψ) :
    ∃ u : ℂ → ℝ, ContinuousOn u (closedBall 0 1) ∧ Harmonic u (ball 0 1) ∧
      (∀ t, u (circleMap 0 1 t) = ψ t) ∧
      ∃ f, Holomorphic f (ball 0 1) ∧ EqOn (re ∘ f) u (ball 0 1) := by
  have k := phaseTrace p c
  obtain ⟨h,g,j⟩ := theorem_7_2_3 k
  obtain ⟨d,e⟩ := schwarzData one_pos k
  refine ⟨_,g,h,fun t => ?_,_,d,e⟩
  rw [j (circleMap_mem_sphere 0 zero_le_one t)]
  apply phaseDescent p
  simpa [circleMap_zero] using norm_mul_exp_arg_mul_I (circleMap 0 1 t)
abbrev RoughTraceLift := @exercise_7_2_10_c

theorem exercise_7_2_10_d (b : Dense {t | ¬DifferentiableAt ℝ ψ t})
    (k : ContinuousOn u (closedBall 0 1)) (e : ∀ t, u (circleMap 0 1 t) = ψ t)
    (h : EqOn (re ∘ f) u (ball 0 1)) (z : ℂ) (hz : z ∈ sphere 0 1)
    (U : Set ℂ) (o : IsOpen U) (m : z ∈ U) :
    ¬∃ G, Holomorphic G U ∧ EqOn G f (ball 0 1 ∩ U) := by
  rintro ⟨G,d,g⟩
  have E : EqOn (re ∘ G) u (closedBall 0 1 ∩ U) := by
    have s : EqOn (re ∘ G) u (ball 0 1 ∩ U) :=
      fun w hw => (congrArg re (g hw)).trans (h hw.1)
    apply s.of_subset_closure ((continuous_re.comp_continuousOn (proposition_2_1_3 d)).mono inter_subset_right)
      (k.mono inter_subset_left) (inter_subset_inter ball_subset_closedBall Subset.rfl)
    intro w hw
    apply mem_closure_iff_nhds.mpr
    intro W j
    have y : w ∈ closure (ball (0:ℂ) 1) := by rw [closure_ball _ one_ne_zero]; exact hw.1
    obtain ⟨x,⟨r,t⟩,l⟩ := mem_closure_iff_nhds.mp y _ (inter_mem j (o.mem_nhds hw.2))
    exact ⟨x,r,l,t⟩
  have a : circleMap 0 1 (arg z) = z := by
    simpa [circleMap_zero,show ‖z‖ = 1 by simpa [mem_sphere] using hz]
      using norm_mul_exp_arg_mul_I z
  have O := o.preimage (continuous_circleMap 0 1)
  obtain ⟨x,j,l⟩ := dense_iff_inter_open.mp b _ O ⟨arg z,by simpa [mem_preimage,a]⟩
  apply l
  have F : DifferentiableAt ℝ (circleMap 0 1) x := by unfold circleMap; fun_prop
  apply (reCLM.differentiableAt.comp x (((d _ j).restrictScalars ℝ).comp x F)).congr_of_eventuallyEq
  filter_upwards [O.mem_nhds j] with y hy
  exact (e y).symm.trans (E ⟨circleMap_mem_closedBall 0 zero_le_one y,hy⟩).symm
abbrev NaturalBoundaryFromTrace := @exercise_7_2_10_d

theorem exercise_7_3_8_b :
    let V := ball (0:ℂ) 1 \ {0}
    ∃ u, Harmonic u V ∧ (∀ z ∈ V, z.im = 0 → u z = 0) ∧
      ¬∃ g, Harmonic g (ball 0 1) ∧ EqOn g u V := by
  intro V
  let u := fun z : ℂ => (z⁻¹).im
  refine ⟨u,(p166_l60 (isOpen_ball.sdiff isClosed_singleton)
    (F := fun z => z⁻¹) (fun z hz => differentiableAt_fun_id.inv (show z ≠ 0 from hz.2))).2,
    fun z _ j => by simp [u,inv_im,j],?_⟩
  rintro ⟨g,h,e⟩
  have c := (h _ (mem_ball_self one_pos)).1.continuousAt
  have t : Tendsto (fun r : ℝ => r*I) (𝓝[>] 0) (𝓝 (0:ℂ)) := by
    simpa using ((show Continuous (fun r : ℝ => r*I) by fun_prop).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  obtain ⟨r,j,a,b,q⟩ := ((t.eventually (ball_mem_nhds _ one_pos)).and
    (eventually_mem_nhdsWithin.and (((c.tendsto.comp t).eventually
      (lt_mem_nhds (sub_one_lt (g 0)))).and
        (tendsto_inv_nhdsGT_zero.eventually (eventually_gt_atTop (1-g 0)))))).exists
  have n : 0 < r := a
  have y : (r:ℂ)*I ∈ V := ⟨j,mul_ne_zero (ofReal_ne_zero.mpr n.ne') I_ne_zero⟩
  change g 0-1 < g (r*I) at b
  rw [e y] at b
  have l : u (r*I) = -r⁻¹ := by simp [u]; field_simp
  rw [l] at b
  linarith
abbrev NonremovableOddDipole := exercise_7_3_8_b

lemma finiteLiouville {S : Set ℂ} (s : S.Finite) {M : ℝ}
    (h : Harmonic u Sᶜ) (b : ∀ z ∉ S, |u z| ≤ M) :
    ∃ a, ∀ z ∉ S, u z = a := by
  induction S, s using Set.Finite.induction_on generalizing u with
  | empty =>
    rw [compl_empty] at h
    have c := exercise_7_1_9 (h.add (hc M)) (fun z => by
      simp only [Pi.add_apply]; linarith [(abs_le.mp (b z (by simp))).1])
    exact ⟨u 0,fun z _ => add_right_cancel (c z)⟩
  | @insert p S n s ih =>
    have o := s.isClosed.isOpen_compl
    have J : (insert p S)ᶜ = Sᶜ \ {p} := by ext; simp [and_comm]
    rw [J] at h
    obtain ⟨g,d,e⟩ := boundedRemoval o n h (M := M)
      (fun z hz => b z (by rw [← mem_compl_iff,J]; exact hz))
    have l (z : ℂ) (m : z ∉ S) : |g z| ≤ M := by
      by_cases j : z = p
      · subst z
        apply le_of_tendsto (((d _ n).1.continuousAt.abs).continuousWithinAt
          (s := {p}ᶜ)).tendsto
        filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (o.mem_nhds n)]
          with w hw k
        rw [e ⟨k,hw⟩]
        exact b w (by rw [← mem_compl_iff,J]; exact ⟨k,hw⟩)
      rw [e ⟨m,j⟩]
      exact b z (by simp [m,j])
    obtain ⟨a,A⟩ := ih d l
    refine ⟨a,fun z hz => ?_⟩
    rw [← mem_compl_iff,J] at hz
    exact (e hz).symm.trans (A _ hz.1)

theorem exercise_7_3_10_a {S : Set ℂ} (s : S.Finite) (r : ∀ z ∈ S, z.im = 0)
    (k : ContinuousOn u ({z | 0 ≤ z.im} \ S)) (l : ContinuousOn v ({z | 0 ≤ z.im} \ S))
    (h : Harmonic u {z | 0 < z.im}) (g : Harmonic v {z | 0 < z.im})
    (e : ∀ z ∉ S, z.im = 0 → u z = v z) {M : ℝ}
    (b : ∀ z : ℂ, 0 < z.im → |u z-v z| ≤ M) :
    EqOn u v ({z | 0 ≤ z.im} \ S) := by
  have S' : MapsTo conj Sᶜ Sᶜ := by
    intro z hz m
    have y := conj_eq_iff_im.mpr (r _ m)
    rw [conj_conj] at y
    exact hz (y.symm ▸ m)
  have d := theorem_7_3_3 s.isClosed.isOpen_compl S'
    ((k.sub l).mono fun z hz => ⟨hz.2,hz.1⟩) ((h.sub g).mono inter_subset_right)
    (fun z hz w => sub_eq_zero.mpr (e z hz w))
  have a : 0 ≤ M := (abs_nonneg _).trans (b I (by simp))
  have B (z) (hz : z ∉ S) : |OddMirror (u-v) z| ≤ M := by
    rcases lt_trichotomy z.im 0 with t|t|t
    · simpa [OddMirror,p186_l18,t.not_ge,abs_sub_comm] using b (conj z) (by simpa)
    · simp [OddMirror,p186_l18,t,e z hz t,a]
    simpa [OddMirror,p186_l18,t.le] using b z t
  obtain ⟨c,j⟩ := finiteLiouville s d.1 B
  have y : I ∉ S := fun m => by simpa using r _ m
  have q := j I y
  have t := j (conj I) (S' y)
  norm_num [OddMirror,p186_l18] at q t
  intro z hz
  have p := (d.2 ⟨hz.2,hz.1⟩).symm.trans (j z hz.2)
  change u z - v z = c at p
  linarith
abbrev FiniteTraceHalfPlaneUniqueness := @exercise_7_3_10_a

end Lebl.GuideToCultivatingComplexAnalysis.Chapter07
