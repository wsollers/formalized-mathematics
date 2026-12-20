import Lebl.GuideToCultivatingComplexAnalysis.Chapter04.Index
import Mathlib.Topology.Connected.LocallyConnected

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter04
open Complex Metric Filter Set Bornology Chapter02 Chapter03
open scoped Topology

variable {U V : Set ℂ} {A B : List (ℤ × Track U)} {f : ℂ → ℂ} {p q z : ℂ}

def definition_4_2_1 (A : List (ℤ × Track U)) (V : Set ℂ) :=
  ∀ z ∉ V, Winding A z = 0
abbrev NullIn {U} := @definition_4_2_1 U

theorem p096_l78 (A : List (ℤ × Track U)) : NullIn A univ :=
  fun _ hz => (hz trivial).elim
abbrev PlaneNull := @p096_l78

lemma unitInPuncture : sphere (0:ℂ) 1 ⊆ ({0}ᶜ : Set ℂ) := by
  rintro z h (e : z = 0); simp [e] at h

theorem p096_l81 :
    let A := roundChain one_pos (subset_univ (sphere (0:ℂ) 1))
    NullIn A univ ∧ ¬ NullIn A {0}ᶜ ∧ ¬ SameChain A [] := by
  intro A
  have i : Winding A 0 = 1 := (exercise_4_1_6 one_pos _).1 (mem_ball_self one_pos)
  refine ⟨p096_l78 A,fun h => one_ne_zero (i.symm.trans (h 0 (by simp))),?_⟩
  intro h
  obtain ⟨F,c,e⟩ := p059_l15 (trace A) (traceCompact A).isClosed
    (poleContinuous (p := 0) (by
      simp [A,trace,roundChain,circleTrack,Track.trace,(p056_l47 0 one_pos).2.1]))
  have l := h F c.continuousOn
  rw [alongCongr e,windIntegral,i,mul_one,p058_l113] at l
  exact tau_ne l
abbrev NullNotEmpty := p096_l81

abbrev p097_l17 (f : ℂ → ℂ) (z w : ℂ) := dslope f z w
abbrev DividedDifference := p097_l17

lemma swapSlope (f : ℂ → ℂ) (z w : ℂ) : dslope f z w = dslope f w z := by
  by_cases e : w = z
  · rw [e]
  rw [dslope_of_ne f e,dslope_of_ne f (Ne.symm e),slope_comm]

theorem exercise_4_2_1_hint (o : IsOpen V) (d : Holomorphic f V) (m : segment ℝ p q ⊆ V) :
    dslope f p q = ∫ t : ℝ in 0..1, deriv f (Edge p q t) := by
  by_cases e : q = p
  · subst q
    simp [dslope_same,show Edge p p = fun _ => p by
      funext; unfold Edge definition_3_1_12; ring]
  have c := (((p027_l15 o).mp d).deriv o).continuousOn
  have h := sidePrimitive m c (F := f) (fun w hw => (d w hw).hasDerivAt.hasDerivWithinAt)
  unfold side Line definition_3_1_3 at h
  simp_rw [(edgeD _ _ _).deriv,intervalIntegral.integral_mul_const] at h
  apply mul_right_cancel₀ (sub_ne_zero.mpr e)
  rw [h,mul_comm,← smul_eq_mul,sub_smul_dslope]
abbrev SegmentMeanDerivative := @exercise_4_2_1_hint

theorem exercise_4_2_1 (o : IsOpen V) (d : Holomorphic f V) :
    ContinuousOn (fun a : ℂ × ℂ => dslope f a.1 a.2) (V ×ˢ V) ∧
    ∀ w ∈ V, Holomorphic (fun z => dslope f z w) V := by
  have D := (p027_l15 o).mp d
  constructor
  · rintro ⟨x,y⟩ ⟨hx,hy⟩
    apply ContinuousAt.continuousWithinAt
    by_cases e : y = x
    · subst y
      obtain ⟨r,hr,m⟩ := nhds_basis_closedBall.mem_iff.mp (o.mem_nhds hx)
      obtain ⟨g,c,j⟩ := p059_l15 _ isClosed_closedBall ((D.deriv o).continuousOn.mono m)
      let G := fun (a : ℂ × ℂ) (t : ℝ) => g (Edge a.1 a.2 t)
      have H : Continuous (fun a => ∫ t : ℝ in 0..1, G a t) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := G) (by unfold G Function.uncurry Edge definition_3_1_12; fun_prop) _ _
      apply H.continuousAt.congr
      filter_upwards [prod_mem_nhds (closedBall_mem_nhds x hr) (closedBall_mem_nhds x hr)]
        with a ha
      have s := (convex_closedBall x r).segment_subset ha.1 ha.2
      rw [exercise_4_2_1_hint o d (s.trans m)]
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le zero_le_one]
      exact fun t ht => j (s (edgeMem ht))
    · have C : ContinuousAt (fun a : ℂ × ℂ => (f a.2-f a.1)/(a.2-a.1)) (x,y) :=
        (((d _ hy).continuousAt.comp continuousAt_snd).sub
          ((d _ hx).continuousAt.comp continuousAt_fst)).div
            (continuousAt_snd.sub continuousAt_fst) (sub_ne_zero.mpr e)
      apply C.congr
      filter_upwards [(ContinuousAt.ne_iff_eventually_ne
        (continuousAt_snd (p := (x,y))) continuousAt_fst).mp e] with a ha
      rw [dslope_of_ne f ha,slope_def_field]
  · intro w hw
    have E := (p027_l15 o).mpr ((Complex.differentiableOn_dslope (o.mem_nhds hw)).mpr D)
    simpa only [show (fun z => dslope f z w) = dslope f w from funext fun _ => swapSlope ..] using E
abbrev JointDividedDifference := @exercise_4_2_1

theorem p097_l42 (c : ContinuousOn f (trace A)) (n : z ∉ trace A) :
    Along A (dslope f z) = CauchySum A f z - f z * (τ * Winding A z) := by
  have j : ContinuousOn (fun w => f w / (w-z)) (trace A) :=
    c.div (continuousOn_id.sub continuousOn_const)
      (fun w hw => sub_ne_zero.mpr (ne_of_mem_of_not_mem hw n))
  have m : ContinuousOn (fun w => f z * poleAt z w) (trace A) := continuousOn_const.mul (poleContinuous n)
  rw [CauchySum,← windIntegral,← alongMultiple, ← alongDiff j m]
  apply alongCongr
  intro w hw
  dsimp only
  rw [dslope_of_ne _ (ne_of_mem_of_not_mem hw n),slope_def_field,sub_div,poleAt,div_eq_mul_inv]
  simp [div_eq_mul_inv]
abbrev DixonOverlapIdentity := @p097_l42

theorem p097_l68 (c : ContinuousOn f (trace A)) {d M : ℝ} (l : 0 < d)
    (m : ∀ w ∈ trace A, ‖f w‖ ≤ M) (n : ∀ w ∈ trace A, d ≤ ‖w-z‖) :
    ‖CauchySum A f z‖ ≤ M / d * weight A (fun _ => 1) := by
  have h := c.div (continuousOn_id.sub (continuousOn_const (c := z)))
    (fun w hw => norm_pos_iff.mp (l.trans_le (n w hw)))
  refine (proposition_3_1_14 (A := A) h).2 _ fun w hw => ?_
  simp only [Pi.div_apply,Pi.sub_apply,id_eq]; rw [norm_div]
  exact div_le_div₀ ((norm_nonneg _).trans (m w hw)) (m w hw) l (n w hw)
abbrev CauchySumEstimate := @p097_l68

lemma sumDecay (c : ContinuousOn f (trace A)) : Tendsto (CauchySum A f) (cobounded ℂ) (𝓝 0) := by
  obtain ⟨M,m⟩ := (traceCompact A).exists_bound_of_continuousOn c
  obtain ⟨R,j⟩ := (traceCompact A).isBounded.exists_norm_le
  rw [Metric.tendsto_nhds]
  intro ε hε
  let B := M*weight A (fun _ => 1)
  let d := (|B|+1)/ε
  have hd : 0 < d := by unfold d; positivity
  filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop (R+d))] with z hz
  rw [dist_zero_right]
  have k (w) (hw : w ∈ trace A) : d ≤ ‖w-z‖ := by
    rw [norm_sub_rev]; linarith [norm_sub_norm_le z w,j w hw]
  refine (p097_l68 c hd m k).trans_lt ?_
  rw [div_mul_eq_mul_div,div_lt_iff₀ hd]
  unfold d
  rw [mul_div_cancel₀ _ hε.ne']
  exact lt_of_le_of_lt (le_abs_self B) (lt_add_one _)

lemma indexLocal (h : Cycle A) (n : z ∉ trace A) :
    ∀ᶠ w in 𝓝 z, w ∉ trace A ∧ Winding A w = Winding A z := by
  have o := (traceCompact A).isClosed.isOpen_compl
  filter_upwards [o.connectedComponentIn.mem_nhds (mem_connectedComponentIn n)] with w hw
  exact ⟨connectedComponentIn_subset _ _ hw,(proposition_4_1_3 h n).1 w hw⟩

theorem p097_l63 (h : Cycle A) : IsOpen {z | z ∉ trace A ∧ Winding A z = 0} := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  filter_upwards [indexLocal h hz.1] with w hw
  exact ⟨hw.1,hw.2.trans hz.2⟩
abbrev OpenZeroIndexRegion := @p097_l63

theorem p097_l31 (o : IsOpen V) (d : Holomorphic f V) (h : Cycle A) (m : trace A ⊆ V)
    (n : NullIn A V) :
    ∃ H : ℂ → ℂ, Differentiable ℂ H ∧ Tendsto H (cobounded ℂ) (𝓝 0) ∧
      (∀ z ∈ V, H z = Along A (dslope f z)) ∧
      ∀ z ∉ trace A, Winding A z = 0 → H z = CauchySum A f z := by
  classical
  let H := fun z => if z ∈ V then Along A (dslope f z) else CauchySum A f z
  have c := ((p027_l15 o).mp d).continuousOn.mono m
  have L (z) (hz : z ∈ V) : H z = Along A (dslope f z) := if_pos hz
  have R (z) (hz : z ∉ trace A) (k : Winding A z = 0) : H z = CauchySum A f z := by
    by_cases i : z ∈ V
    · rw [L _ i,p097_l42 c hz,k,mul_zero,mul_zero,sub_zero]
    exact if_neg i
  refine ⟨H,?_,(sumDecay c).congr' ((vanishesFar h).mono fun x hx => (R _ hx.1 hx.2).symm),L,R⟩
  intro z
  by_cases hz : z ∈ V
  · obtain ⟨C,D⟩ := exercise_4_2_1 o d
    have E := corollary_3_4_2 (Ψ := dslope f) o A
      (C.mono (prod_mono (Subset.refl _) m)) (fun w hw => D _ (m hw))
    exact (E z hz).congr_of_eventuallyEq ((o.eventually_mem hz).mono L)
  · have j : z ∉ trace A := fun k => hz (m k)
    exact (sumHolo c z j).congr_of_eventuallyEq
      ((indexLocal h j).mono fun w hw => R w hw.1 (hw.2.trans (n _ hz)))
abbrev DixonEntireExtension := @p097_l31

lemma dixonZero (o : IsOpen V) (d : Holomorphic f V) (h : Cycle A) (m : trace A ⊆ V)
    (n : NullIn A V) (hz : z ∈ V) : Along A (dslope f z) = 0 := by
  obtain ⟨H,D,T,L,_⟩ := p097_l31 o d h m n
  rw [Metric.cobounded_eq_cocompact] at T
  rw [← L _ hz,D.eq_const_of_tendsto_cocompact T]; rfl

theorem theorem_4_2_2 (o : IsOpen V) (d : Holomorphic f V) (h : Cycle A) (m : trace A ⊆ V)
    (n : NullIn A V) (hz : z ∈ V) (k : z ∉ trace A) :
    Winding A z * f z = τ⁻¹ * CauchySum A f z := by
  have j := dixonZero o d h m n hz
  rw [p097_l42 (((p027_l15 o).mp d).continuousOn.mono m) k,sub_eq_zero] at j
  rw [j]; field_simp [tau_ne]
abbrev HomologyIntegralFormula := @theorem_4_2_2

lemma regularize (o : IsOpen V) (m : trace A ⊆ V) (d : Holomorphic f V)
    (k : ∀ g, Holomorphic g V → ∀ z ∈ V, z ∉ trace A →
      Winding A z * g z = τ⁻¹ * CauchySum A g z) : Along A f = 0 := by
  rcases V.eq_empty_or_nonempty with e|v
  · have j : A = [] := by
      cases A with
      | nil => rfl
      | cons w A =>
        have t := m (individualTrace (w := w) (by simp)
          (mem_image_of_mem w.2.curve (left_mem_Icc.mpr (Pieces.lt w.2.path).le)))
        simp [e] at t
    rw [j,p058_l113]
  have ex : ∃ z ∈ V, z ∉ trace A := by
    by_contra! b
    have eq := Subset.antisymm (show V ⊆ trace A from b) m
    have t := (traceCompact A)
    rw [← eq] at t
    have C := (show IsClopen V from ⟨t.isClosed,o⟩).eq_univ v
    obtain ⟨R,r⟩ := t.isBounded.exists_norm_le
    have j := r (((|R|+1:ℝ):ℂ)) (by simp [C])
    rw [norm_real,Real.norm_eq_abs,abs_of_pos (show 0 < |R|+1 by positivity)] at j
    linarith [le_abs_self R]
  obtain ⟨z,hz,j⟩ := ex
  have H := k (fun w => (w-z)*f w)
    (fun w hw => (differentiableAt_id.sub_const _).mul (d w hw)) z hz j
  have E : CauchySum A (fun w => (w-z)*f w) z = Along A f := by
    apply alongCongr
    intro w hw
    exact mul_div_cancel_left₀ _ (sub_ne_zero.mpr (ne_of_mem_of_not_mem hw j))
  rw [E,sub_self,zero_mul,mul_zero,eq_comm,mul_eq_zero] at H
  exact H.resolve_left (inv_ne_zero tau_ne)

theorem theorem_4_2_3 (o : IsOpen V) (d : Holomorphic f V) (h : Cycle A) (m : trace A ⊆ V)
    (n : NullIn A V) : Along A f = 0 :=
  regularize o m d (fun _ D _ hz k => theorem_4_2_2 o D h m n hz k)
abbrev HomologyCauchy := @theorem_4_2_3

theorem exercise_4_2_5 (o : IsOpen V) (m : trace A ⊆ V) :
    (∀ f, Holomorphic f V → Along A f = 0) ↔
    (∀ f, Holomorphic f V → ∀ z ∈ V, z ∉ trace A →
      Winding A z * f z = τ⁻¹ * CauchySum A f z) := by
  refine ⟨?_,fun k _ d => regularize o m d k⟩
  intro k f d z hz j
  have D := (p027_l15 o).mp d
  have t := k _ ((p027_l15 o).mpr ((Complex.differentiableOn_dslope (o.mem_nhds hz)).mpr D))
  rw [p097_l42 (D.continuousOn.mono m) j,sub_eq_zero] at t
  rw [t]; field_simp [tau_ne]
abbrev FormulaIffVanishing := @exercise_4_2_5

theorem exercise_4_2_2 (h : Cycle A) (n : 0 ∉ trace A) {k : ℤ} (e : Winding A 0 = k) :
    Along A (fun w => cos w / w) = τ*k := by
  have D := theorem_4_2_2 isOpen_univ (f := cos) (fun z _ => (hasDerivAt_cos z).differentiableAt)
    h (subset_univ _) (p096_l78 _) trivial n
  simp only [e,cos_zero,mul_one,CauchySum,sub_zero] at D
  rw [D,mul_inv_cancel_left₀ tau_ne]
abbrev CosineOverCoordinate := @exercise_4_2_2

end Lebl.GuideToCultivatingComplexAnalysis.Chapter04
