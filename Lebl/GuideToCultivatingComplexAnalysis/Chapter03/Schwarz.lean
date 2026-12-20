import Lebl.GuideToCultivatingComplexAnalysis.Chapter03.Entire
import Mathlib.Analysis.Complex.Schwarz

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter03
open Complex Filter Set Metric Bornology Chapter02
open scoped Topology ComplexConjugate
variable {f g : ℂ → ℂ} {U : Set ℂ} {p q a b z : ℂ} {r s : ℝ}

lemma unitDisc : disc = ball (0:ℂ) 1 := by ext; simp [disc,mem_ball_zero_iff]
lemma discOpen : IsOpen disc := unitDisc.symm ▸ isOpen_ball
lemma zeroDisc : (0:ℂ) ∈ disc := by simp [disc]
lemma negDisc (h : z ∈ disc) : -z ∈ disc := by simpa [disc] using h

theorem exercise_3_5_1 (hr : 0 < r) (d : DifferentiableOn ℂ f (ball p r))
    (m : MapsTo f (ball p r) (ball q s)) (e : f p = q) :
    (∀ z ∈ ball p r, dist (f z) q ≤ s/r * dist z p) ∧ ‖deriv f p‖ ≤ s/r ∧
    ((∃ z ∈ ball p r, z ≠ p ∧ dist (f z) q = s/r * dist z p) ∨ ‖deriv f p‖ = s/r →
      ∃ c : ℂ, ‖c‖ = s/r ∧ ∀ z ∈ ball p r, f z = q+c*(z-p)) := by
  subst q
  have u := m.mono_right ball_subset_closedBall
  refine ⟨fun _ hz => Complex.dist_le_div_mul_dist_of_mapsTo_ball d u hz,
    Complex.norm_deriv_le_div_of_mapsTo_ball d u hr,fun h => ?_⟩
  have j : ∃ w ∈ ball p r, ‖dslope f p w‖ = s/r := by
    rcases h with ⟨w,hw,n,k⟩ | k
    · refine ⟨w,hw,?_⟩
      rw [dslope_of_ne _ n,slope_def_field,norm_div,← dist_eq_norm,← dist_eq_norm,k,
        mul_div_cancel_right₀ _ (dist_ne_zero.mpr n)]
    exact ⟨p,mem_ball_self hr,by rw [dslope_same,k]⟩
  obtain ⟨c,t,v⟩ := Complex.affine_of_mapsTo_ball_of_exists_norm_dslope_eq_div' d u j
  exact ⟨c,t,fun z hz => by simpa [smul_eq_mul,mul_comm] using v hz⟩
abbrev ScaledSchwarz := @exercise_3_5_1

theorem lemma_3_5_1 (d : Holomorphic f disc) (m : MapsTo f disc disc) (e : f 0 = 0) :
    (∀ z ∈ disc, ‖f z‖ ≤ ‖z‖) ∧ ‖deriv f 0‖ ≤ 1 ∧
    ((∃ z ∈ disc, z ≠ 0 ∧ ‖f z‖ = ‖z‖) ∨ ‖deriv f 0‖ = 1 →
      ∃ θ : ℝ, ∀ z ∈ disc, f z = exp (θ*I)*z) := by
  rw [unitDisc] at d m ⊢
  have j := exercise_3_5_1 one_pos ((p027_l15 isOpen_ball).mp d) m e
  simp only [dist_zero_right,div_one,one_mul,sub_zero,zero_add] at j
  refine ⟨j.1,j.2.1,fun h => ?_⟩
  obtain ⟨c,hc,k⟩ := j.2.2 h
  have v := norm_mul_exp_arg_mul_I c
  rw [hc,ofReal_one,one_mul] at v
  exact ⟨c.arg,fun z hz => by rw [v,k z hz]⟩
abbrev SchwarzRigidity := @lemma_3_5_1

theorem p087_l03 (d : Holomorphic f disc) (m : MapsTo f disc disc) (e : f 0 = 0) :
    Holomorphic (dslope f 0) disc ∧ dslope f 0 0 = deriv f 0 ∧
    ∀ z ∈ disc, f z = z * dslope f 0 z ∧ ‖dslope f 0 z‖ ≤ 1 := by
  have h := lemma_3_5_1 d m e
  refine ⟨(p027_l15 discOpen).mpr ((Complex.differentiableOn_dslope
    (discOpen.mem_nhds zeroDisc)).mpr ((p027_l15 discOpen).mp d)),dslope_same _ _,fun z hz => ?_⟩
  have v : f z = z * dslope f 0 z := by
    simpa [smul_eq_mul,e] using (sub_smul_dslope f 0 z).symm
  refine ⟨v,?_⟩
  by_cases n : z = 0
  · rw [n,dslope_same]; exact h.2.1
  have k := h.1 z hz
  rw [v,norm_mul] at k
  exact le_of_mul_le_mul_left (by simpa using k) (norm_pos_iff.mpr n)
abbrev SchwarzQuotient := @p087_l03

theorem p087_l44 (n : ℕ) (h : 1 < n) (hz : z ∈ disc) (v : z ≠ 0) :
    ‖z^n‖ < ‖z‖ ∧ deriv (fun x : ℂ => x^n) 0 = 0 ∧
    Tendsto (fun k : ℕ => z^k) atTop (𝓝 0) := by
  refine ⟨?_,?_,tendsto_pow_atTop_nhds_zero_of_norm_lt_one hz⟩
  · rw [norm_pow]
    simpa using pow_lt_pow_right_of_lt_one₀ (norm_pos_iff.mpr v) (show ‖z‖ < 1 from hz) h
  change deriv ((fun x : ℂ => x) ^ n) 0 = 0
  rw [((hasDerivAt_id' (0:ℂ)).pow n).deriv]
  simp [show n-1 ≠ 0 by omega]
abbrev StrictPowerExample := @p087_l44

theorem p087_l47 (M : ℝ) : ∃ n : ℕ, 1 < n ∧ ∃ z ∈ disc,
    M < ‖deriv (fun x : ℂ => x^n) z‖ := by
  obtain ⟨n,h⟩ := exists_nat_gt (max M 1)
  let g := fun x : ℝ => (n:ℝ)*x^(n-1)
  have v : M < g 1 := by simpa [g] using (lt_of_le_of_lt (le_max_left _ _) h)
  have j := (show Continuous g by unfold g; fun_prop).continuousWithinAt
    (s := Iio 1) (x := 1)
  obtain ⟨x,hx,k⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT zero_lt_one)).and
    (j.eventually (lt_mem_nhds v))).exists
  refine ⟨n,by exact_mod_cast (lt_of_le_of_lt (le_max_right _ _) h),
    x,by simp [disc,abs_of_pos hx.1,hx.2],?_⟩
  change M < ‖deriv ((fun x : ℂ => x) ^ n) (x:ℂ)‖
  rw [((hasDerivAt_id' (x:ℂ)).pow n).deriv]
  simpa [g,norm_mul,norm_pow,abs_of_pos hx.1] using k
abbrev UnboundedPowerSlopes := p087_l47

private lemma cayleySchwarz (d : Holomorphic f upper) (m : MapsTo f upper upper) (e : f I = I) :
    (∀ z ∈ upper, ‖(f z-I)/(f z+I)‖ ≤ ‖(z-I)/(z+I)‖) ∧ ‖deriv f I‖ ≤ 1 := by
  obtain ⟨b,h,g,i,k⟩ := p035_l15
  have n := i.1.mapsTo b.surjOn
  have t : I ∈ upper := by simp [upper]
  have p : cay I = 0 := by simp [cay]
  have q : g 0 = I := p ▸ i.1 t
  let F := cay ∘ f ∘ g
  have j := lemma_3_5_1 (f := F) (fun z hz =>
    (h _ (m (n hz))).comp z ((d _ (n hz)).comp z (k _ hz)))
    (b.mapsTo.comp (m.comp n)) (by simp [F,q,e,p])
  constructor
  · intro z hz
    have A := j.1 (cay z) (b.mapsTo hz)
    simp only [F, Function.comp_apply,i.1 hz] at A
    simpa [cay] using A
  have l := (p035_l26 (isOpen_lt continuous_const continuous_im) h k b.mapsTo i.1 t).1
  rw [p] at l
  have D := (h _ (m (n zeroDisc))).hasDerivAt.comp 0
    ((d _ (n zeroDisc)).hasDerivAt.comp 0 (k _ zeroDisc).hasDerivAt)
  have v : deriv F 0 = deriv f I := by
    rw [show deriv F 0 = _ from D.deriv]
    simp only [Function.comp_apply,q,e]
    linear_combination deriv f I * l
  rw [← v]; exact j.2.1

theorem exercise_3_5_2 (d : Holomorphic f upper) (m : MapsTo f upper upper) (e : f I = I) :
    (∀ z ∈ upper, ‖(f z-I)/(conj (f z)-I)‖ ≤ ‖(z-I)/(conj z-I)‖) ∧ ‖deriv f I‖ ≤ 1 := by
  have h := cayleySchwarz d m e
  have v (w : ℂ) : ‖conj w-I‖ = ‖w+I‖ := by
    rw [← norm_conj (w+I),map_add,conj_I,sub_eq_add_neg]
  refine ⟨fun z hz => ?_,h.2⟩
  simpa only [norm_div,v] using h.1 z hz
abbrev HalfPlaneSchwarz := @exercise_3_5_2

theorem p088_l15 (o : IsOpen U) (d : Holomorphic f U) (m : MapsTo f U U)
    (hp : p ∈ U) (e : f p = p) (n : ℕ) :
    MapsTo f^[n] U U ∧ Holomorphic f^[n] U ∧ f^[n] p = p ∧
      HasDerivAt f^[n] ((deriv f p)^n) p := by
  induction n with
  | zero => exact ⟨mapsTo_id U,fun _ _ => differentiableAt_id,rfl,by simpa using hasDerivAt_id p⟩
  | succ n ih =>
    rw [Function.iterate_succ',pow_succ']
    refine ⟨m.comp ih.1,fun w hw => (d _ (ih.1 hw)).comp _ (ih.2.1 _ hw),
      by simp [ih.2.2.1,e],?_⟩
    exact (show HasDerivAt f (deriv f p) (f^[n] p) by rw [ih.2.2.1]; exact
      (d p hp).hasDerivAt).comp _ ih.2.2.2
abbrev LinearTermOfIterates := @p088_l15

theorem exercise_3_5_3_a (o : IsOpen U) (b : IsBounded U) (d : Holomorphic f U)
    (m : MapsTo f U U) (hp : p ∈ U) (e : f p = p) : ‖deriv f p‖ ≤ 1 := by
  obtain ⟨r,hr,s⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (o.mem_nhds hp)
  obtain ⟨B,k⟩ := isBounded_iff_forall_norm_le.mp b
  by_contra! h
  obtain ⟨n,v⟩ := pow_unbounded_of_one_lt (B/r) h
  obtain ⟨u,g,_,l⟩ := p088_l15 o d m hp e n
  have D := ((p027_l15 o).mp g).mono s
  have q := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
    ⟨D.mono ball_subset_closedBall,D.continuousOn.mono closure_ball_subset_closedBall⟩
    (fun z hz => k _ (u (s (sphere_subset_closedBall hz))))
  rw [l.deriv,norm_pow] at q
  exact v.not_ge q
abbrev CartanDerivative := @exercise_3_5_3_a

theorem exercise_3_5_3_c :
    (∃ f : ℂ → ℂ, Differentiable ℂ f ∧ f 0 = 0 ∧ 1 < ‖deriv f 0‖) ∧
    (∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g 0 = 0 ∧ deriv g 0 = 1 ∧ g 1 ≠ 1) := by
  refine ⟨⟨fun z => 2*z,by fun_prop,by simp,?_⟩,
    ⟨fun z => z + z^2,by fun_prop,by simp,?_,by norm_num⟩⟩
  · rw [((hasDerivAt_id' (0:ℂ)).const_mul 2).deriv]; norm_num
  change deriv ((fun x : ℂ => x) + (fun x : ℂ => x)^2) 0 = 1
  rw [((hasDerivAt_id' (0:ℂ)).add ((hasDerivAt_id' (0:ℂ)).pow 2)).deriv]; norm_num
abbrev UnboundedCounterexamples := exercise_3_5_3_c

def p088_l29 (a z : ℂ) := (z-a)/(1-conj a*z)
abbrev Shift := p088_l29

lemma denom (ha : a ∈ disc) (hz : ‖z‖ ≤ 1) : 1-conj a*z ≠ 0 := by
  apply sub_ne_zero.mpr
  intro e
  have v : ‖conj a * z‖ < 1 := by
    rw [norm_mul,norm_conj]
    exact (mul_le_of_le_one_right (norm_nonneg _) hz).trans_lt ha
  simp [← e] at v

lemma shiftD (ha : a ∈ disc) (hz : ‖z‖ ≤ 1) :
    HasDerivAt (Shift a) ((1-(‖a‖:ℂ)^2)/(1-conj a*z)^2) z := by
  have h := ((hasDerivAt_id' z).sub_const a).div
    ((hasDerivAt_const z 1).sub ((hasDerivAt_id' z).const_mul (conj a))) (denom ha hz)
  apply h.congr_deriv
  simp only [Pi.sub_apply,Pi.mul_apply,← Complex.conj_mul']; ring

theorem exercise_3_5_4_i (ha : a ∈ disc) :
    Shift a a = 0 ∧ Shift a 0 = -a ∧ deriv (Shift a) 0 = 1-(‖a‖:ℂ)^2 ∧
    deriv (Shift a) a = 1/(1-(‖a‖:ℂ)^2) := by
  have h := show ‖a‖ < 1 from ha
  refine ⟨by simp [Shift,p088_l29],by simp [Shift,p088_l29],?_,?_⟩
  · simp [(shiftD ha (show ‖(0:ℂ)‖ ≤ 1 by simp)).deriv]
  rw [(shiftD ha h.le).deriv,Complex.conj_mul']
  have v := denom ha h.le
  rw [Complex.conj_mul'] at v
  field_simp
abbrev DiscShiftData := @exercise_3_5_4_i

lemma shiftIdentity (a z : ℂ) :
    ‖1-conj a*z‖^2 - ‖z-a‖^2 = (1-‖a‖^2)*(1-‖z‖^2) := by
  apply Complex.ofReal_injective
  push_cast
  simp only [← Complex.mul_conj',map_sub,map_mul,map_one,starRingEnd_self_apply]
  ring

lemma shiftMaps (ha : a ∈ disc) : MapsTo (Shift a) disc disc := by
  intro z hz
  have u : ‖a‖ < 1 := ha
  have v : ‖z‖ < 1 := hz
  have h := mul_pos (show 0 < 1-‖a‖^2 by nlinarith [norm_nonneg a])
    (show 0 < 1-‖z‖^2 by nlinarith [norm_nonneg z])
  change ‖(z-a)/(1-conj a*z)‖ < 1
  rw [norm_div,div_lt_one (norm_pos_iff.mpr (denom ha v.le))]
  nlinarith [shiftIdentity a z,norm_nonneg (z-a),norm_nonneg (1-conj a*z)]

lemma shiftSphere (ha : a ∈ disc) (hz : z ∈ sphere (0:ℂ) 1) :
    Shift a z ∈ sphere (0:ℂ) 1 := by
  have e : ‖z‖ = 1 := by simpa [mem_sphere] using hz
  have j := shiftIdentity a z
  rw [e] at j
  rw [mem_sphere,dist_zero_right,Shift,p088_l29,norm_div,
    div_eq_iff (norm_ne_zero_iff.mpr (denom ha e.le))]
  nlinarith [norm_nonneg (z-a),norm_nonneg (1-conj a*z)]

lemma shiftUndo (ha : a ∈ disc) (hz : ‖z‖ ≤ 1) : Shift (-a) (Shift a z) = z := by
  have h := denom ha (show ‖a‖ ≤ 1 from (show ‖a‖ < 1 from ha).le)
  have k : 1-conj (-a)*Shift a z ≠ 0 := by
    rw [show 1-conj (-a)*Shift a z = (1-conj a*a)/(1-conj a*z) by
      simp only [Shift,p088_l29,map_neg]; field_simp [denom ha hz]; ring]
    exact div_ne_zero h (denom ha hz)
  rw [Shift,p088_l29,div_eq_iff k]
  rw [show 1-conj (-a)*Shift a z = (1-conj a*a)/(1-conj a*z) by
    simp only [Shift,p088_l29,map_neg]; field_simp [denom ha hz]; ring]
  simp only [Shift,p088_l29, sub_neg_eq_add]
  rw [← mul_div_assoc, ← eq_sub_iff_add_eq, div_sub' (denom ha hz)]
  congr 1; ring

lemma undo (ha : a ∈ disc) (hz : z ∈ disc) : Shift (-a) (Shift a z) = z :=
  shiftUndo ha (show ‖z‖ < 1 from hz).le

lemma redo (ha : a ∈ disc) (hz : z ∈ disc) : Shift a (Shift (-a) z) = z := by
  simpa using undo (negDisc ha) hz

theorem exercise_3_5_4_ii (ha : a ∈ disc) :
    Shift a '' sphere 0 1 = sphere 0 1 ∧ Shift a '' disc = disc := by
  constructor
  · refine Subset.antisymm (image_subset_iff.mpr fun z hz => shiftSphere ha hz) ?_
    intro z hz
    exact ⟨_,shiftSphere (negDisc ha) hz,by simpa using shiftUndo (negDisc ha) (show ‖z‖ ≤ 1 by simpa [mem_sphere] using (mem_sphere.mp hz).le)⟩
  exact Subset.antisymm (image_subset_iff.mpr (shiftMaps ha)) fun z hz =>
    ⟨_,shiftMaps (negDisc ha) hz,redo ha hz⟩
abbrev ShiftImages := @exercise_3_5_4_ii

theorem exercise_3_5_4_iii (ha : a ∈ disc) :
    Shift a ∈ Automorphisms disc ∧ InvOn (Shift (-a)) (Shift a) disc disc := by
  have h : InvOn (Shift (-a)) (Shift a) disc disc :=
    ⟨fun _ hz => undo ha hz,fun _ hz => redo ha hz⟩
  have d {u : ℂ} (hu : u ∈ disc) : Holomorphic (Shift u) disc :=
    fun _ hz => (shiftD hu (show ‖_‖ < 1 from hz).le).differentiableAt
  exact ⟨⟨⟨shiftMaps ha,h.1.injOn,h.2.surjOn (shiftMaps (negDisc ha))⟩,
    d ha,_,h,d (negDisc ha)⟩,h⟩
abbrev InverseShift := @exercise_3_5_4_iii

theorem proposition_3_5_2 (ha : a ∈ disc) :
    Shift a a = 0 ∧ Shift a 0 = -a ∧ deriv (Shift a) 0 = 1-(‖a‖:ℂ)^2 ∧
    deriv (Shift a) a = 1/(1-(‖a‖:ℂ)^2) ∧ Shift a '' sphere 0 1 = sphere 0 1 ∧
    Shift a '' disc = disc ∧ Shift a ∈ Automorphisms disc ∧ InvOn (Shift (-a)) (Shift a) disc disc :=
  let ⟨e,h,l,k⟩ := exercise_3_5_4_i ha
  let ⟨u,v⟩ := exercise_3_5_4_ii ha
  ⟨e,h,l,k,u,v,exercise_3_5_4_iii ha⟩
abbrev DiscShifts := @proposition_3_5_2

lemma autoNorm (h : f ∈ Automorphisms disc) (e : f 0 = 0) :
    (∀ z ∈ disc, ‖f z‖ = ‖z‖) ∧ ‖deriv f 0‖ = 1 := by
  obtain ⟨b,d,g,i,k⟩ := h
  have m := i.1.mapsTo b.surjOn
  have q := lemma_3_5_1 d b.mapsTo e
  have v := lemma_3_5_1 k m (by simpa [e] using i.1 zeroDisc)
  constructor
  · exact fun z hz => le_antisymm (q.1 z hz) (by simpa [i.1 hz] using v.1 _ (b.mapsTo hz))
  have j := congrArg norm (p035_l26 discOpen d k b.mapsTo i.1 zeroDisc).1
  rw [e,norm_mul,norm_one] at j
  exact le_antisymm q.2.1 (j.ge.trans (mul_le_of_le_one_left (norm_nonneg _) v.2.1))

theorem proposition_3_5_3 (h : f ∈ Automorphisms disc) :
    ∃ a ∈ disc, ∃ θ : ℝ, ∀ z ∈ disc, f z = exp (θ*I)*Shift a z := by
  obtain ⟨a,ha,v⟩ := h.1.surjOn zeroDisc
  have j := composeBio (exercise_3_5_4_iii (negDisc ha)).1 h
  have e : (f ∘ Shift (-a)) 0 = 0 := by simp [(exercise_3_5_4_i (negDisc ha)).2.1,v]
  obtain ⟨θ,t⟩ := (lemma_3_5_1 j.2.1 j.1.mapsTo e).2.2 (Or.inr (autoNorm j e).2)
  exact ⟨a,ha,θ,fun z hz => by simpa [undo ha hz] using t _ (shiftMaps ha hz)⟩
abbrev AllDiscAutomorphisms := @proposition_3_5_3

theorem p089_l12 (h : f ∈ Automorphisms disc) (e : f 0 = 0) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ z ∈ disc, dslope f 0 z = u ∧ dslope f 0 z ≠ 0 := by
  obtain ⟨θ,t⟩ := (lemma_3_5_1 h.2.1 h.1.mapsTo e).2.2 (Or.inr (autoNorm h e).2)
  have k := (p087_l03 h.2.1 h.1.mapsTo e).2
  refine ⟨exp (θ*I),by simp [norm_exp],fun z hz => ?_⟩
  have v : dslope f 0 z = exp (θ*I) := by
    by_cases j : z = 0
    · rw [j,k.1]
      have q : f =ᶠ[𝓝 0] fun w => exp (θ*I)*w :=
        (discOpen.eventually_mem zeroDisc).mono fun _ hw => t _ hw
      rw [q.deriv_eq,((hasDerivAt_id' (0:ℂ)).const_mul _).deriv,mul_one]
    exact mul_left_cancel₀ j ((k.2 z hz).1.symm.trans ((t z hz).trans (mul_comm _ _)))
  exact ⟨v,v.symm ▸ exp_ne_zero _⟩
abbrev ZeroFreeAutomorphismQuotient := @p089_l12

theorem p089_l18 (h : f ∈ Automorphisms disc) {K : Set ℂ} (s : K ⊆ disc) (k : IsCompact K) :
    IsCompact (disc ∩ f ⁻¹' K) := by
  obtain ⟨b,_,g,i,d⟩ := h
  have m := i.1.mapsTo b.surjOn
  have a : disc ∩ f ⁻¹' K = g '' K := by
    ext z
    constructor
    · exact fun hz => ⟨f z,hz.2,i.1 hz.1⟩
    rintro ⟨w,hw,rfl⟩
    exact ⟨m (s hw),show f (g w) ∈ K by rw [i.2 (s hw)]; exact hw⟩
  rw [a]
  exact k.image_of_continuousOn (fun z hz => (d z (s hz)).continuousAt.continuousWithinAt)
abbrev DiscAutomorphismsProper := @p089_l18

theorem exercise_3_5_5 (m : MapsTo g disc disc)
    (k : ∀ K ⊆ disc, IsCompact K → IsCompact (disc ∩ g ⁻¹' K))
    {u : ℕ → ℂ} (h : ∀ n, u n ∈ disc) (t : Tendsto (fun n => ‖u n‖) atTop (𝓝 1)) :
    Tendsto (fun n => ‖g (u n)‖) atTop (𝓝 1) := by
  apply tendsto_order.2
  constructor
  · intro r hr
    let K := disc ∩ g ⁻¹' closedBall 0 r
    have j := k _ (by rw [unitDisc]; exact closedBall_subset_ball hr) (isCompact_closedBall 0 r)
    by_cases n : K.Nonempty
    · obtain ⟨z,hz,l⟩ := j.exists_isMaxOn n continuous_norm.continuousOn
      filter_upwards [t.eventually (lt_mem_nhds (show ‖z‖ < 1 from hz.1))] with i hi
      exact lt_of_not_ge fun w => hi.not_ge (l (show u i ∈ K from
        ⟨h i,mem_closedBall_zero_iff.mpr w⟩))
    exact Eventually.of_forall fun i => lt_of_not_ge fun w =>
      n ⟨u i,h i,mem_closedBall_zero_iff.mpr w⟩
  exact fun r hr => Eventually.of_forall fun i =>
    (show ‖g (u i)‖ < 1 from m (h i)).trans hr
abbrev ProperDiscBoundary := @exercise_3_5_5

end Lebl.GuideToCultivatingComplexAnalysis.Chapter03
