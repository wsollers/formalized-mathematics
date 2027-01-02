import Kinsey.TopologyOfSurfaces.Chapter11.SecantTurn
import Kinsey.TopologyOfSurfaces.Chapter11.Turns

/-! How a homeomorphic picture of the plane turns the chord between two points. -/

namespace Kinsey.TopologyOfSurfaces.Chapter11.Phase
open Set Filter
open scoped Topology Real
noncomputable section

lemma exp_im (z : ℂ) : ∃ ρ : ℝ, 0 < ρ ∧ Complex.exp (z.im*Complex.I) = ρ*Complex.exp z := by
  refine ⟨Real.exp (-z.re),Real.exp_pos _,?_⟩
  conv_rhs => rw [← Complex.re_add_im z]
  rw [Complex.ofReal_exp,← Complex.exp_add]
  push_cast; ring_nf
  simp

/-- A continuous angle whose direction stays on one line is constant. -/
lemma steady {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S) {f : X → ℝ}
    (cf : ContinuousOn f S) {c : ℂ}
    (h : ∀ z ∈ S, ∃ ρ : ℝ, Complex.exp (f z*Complex.I) = ρ*c) {z w : X} (hz : z ∈ S)
    (hw : w ∈ S) : f z = f w := by
  wlog l : f z < f w generalizing z w
  · rcases (not_lt.mp l).eq_or_lt with a|a
    · exact a.symm
    · exact (this hw hz a).symm
  have m1 : 0 < min 1 (f w-f z) := lt_min one_pos (by linarith)
  have m2 := min_le_left 1 (f w-f z)
  have m3 := min_le_right 1 (f w-f z)
  obtain ⟨u,hu,e⟩ := hS.intermediate_value hz hw cf
    (show f z+min 1 (f w-f z) ∈ Icc (f z) (f w) from ⟨by linarith,by linarith⟩)
  obtain ⟨ρ,hρ⟩ := h z hz
  obtain ⟨τ,hτ⟩ := h u hu
  have nz := Complex.exp_ne_zero (f z*Complex.I)
  have nc : c ≠ 0 := by rintro rfl; rw [mul_zero] at hρ; exact nz hρ
  have d : Complex.exp (((f u-f z : ℝ):ℂ)*Complex.I) = ((τ/ρ : ℝ) : ℂ) := by
    push_cast
    rw [sub_mul,Complex.exp_sub,hρ,hτ,mul_div_mul_right _ _ nc]
  have i := congrArg Complex.im d
  rw [Complex.exp_ofReal_mul_I_im,Complex.ofReal_im,e,add_sub_cancel_left] at i
  have p := Real.sin_pos_of_pos_of_lt_pi m1 (by linarith [Real.two_le_pi])
  exact (p.ne' i).elim

/-- Off the diagonal, `κ (a,b)` is the angle from `b-a` to `H b - H a`. -/
structure Bearing (H : ℂ → ℂ) (κ : ℂ × ℂ → ℝ) : Prop where
  cont : ∀ p : ℂ × ℂ, p.1 ≠ p.2 → ContinuousAt κ p
  turn : ∀ p : ℂ × ℂ, p.1 ≠ p.2 →
    ∃ ρ : ℝ, 0 < ρ ∧ H p.2-H p.1 = ρ*(Complex.exp (κ p*Complex.I)*(p.2-p.1))
  swap : ∀ p : ℂ × ℂ, p.1 ≠ p.2 → κ p = κ p.swap

theorem bearing_exists {H : ℂ → ℂ} (cH : Continuous H) (inj : Function.Injective H)
    (one : Turns (fun t => H (loop t)-H 0) 1) : ∃ κ, Bearing H κ := by
  let G : ℂ × ℂ → ℂ := fun p => (H (p.1+Complex.exp p.2)-H p.1)/Complex.exp p.2
  have nG (p) : G p ≠ 0 := div_ne_zero
    (sub_ne_zero.mpr fun e => Complex.exp_ne_zero p.2 (by simpa using inj e)) (Complex.exp_ne_zero _)
  have cG : Continuous G := Continuous.div (by fun_prop) (by fun_prop) fun _ => Complex.exp_ne_zero _
  obtain ⟨L,hL⟩ := Chapter01.lift_log (0:ℂ × ℂ) G cG nG
  have shift (a ζ : ℂ) : ∃ n : ℤ, L (a,ζ+period) = L (a,ζ)+n*period := by
    refine Complex.exp_eq_exp_iff_exists_int.mp ?_
    rw [hL,hL]
    simp only [G,period,Complex.exp_add,Complex.exp_two_pi_mul_I,mul_one]
  have at0 : L (0,period) = L (0,0) := by
    obtain ⟨-,M,hM,eM⟩ := one
    have := same_change (M := ⟨fun t => L (0,(t.val:ℂ)*period)+(t.val:ℂ)*period,by fun_prop⟩) hM
      fun t => by
        change Complex.exp (L (0,(t.val:ℂ)*period)+(t.val:ℂ)*period) = _
        rw [Complex.exp_add,hL]
        simp only [G,zero_add]
        rw [div_mul_cancel₀ _ (Complex.exp_ne_zero _)]; rfl
    rw [eM] at this
    change _ = L (0,((1:ℝ):ℂ)*period)+((1:ℝ):ℂ)*period-(L (0,((0:ℝ):ℂ)*period)+((0:ℝ):ℂ)*period) at this
    simp only [Complex.ofReal_one,Complex.ofReal_zero,one_mul,zero_mul,add_zero,Int.cast_one] at this
    linear_combination -this
  have whole {n : ℤ} {z w : ℂ} (h : z = w+n*period) : (z-w).im = 2*π*n := by
    rw [h]; simp [period]; ring
  have per (a : ℂ) : Function.Periodic (fun ζ => L (a,ζ)) period := fun ζ => by
    obtain ⟨n,hn⟩ := shift a ζ
    have k : (L (a,ζ+period)-L (a,ζ)).im = (L (0,0+period)-L (0,0)).im :=
      steady (X := ℂ × ℂ) (c := 1) isPreconnected_univ
        (f := fun q => (L (q.1,q.2+period)-L (q.1,q.2)).im)
        (Continuous.continuousOn (by fun_prop)) (fun q _ => by
          obtain ⟨n,hn⟩ := shift q.1 q.2
          refine ⟨1,?_⟩
          rw [whole hn,Complex.ofReal_one,mul_one]
          have := Complex.exp_int_mul_two_pi_mul_I n
          rw [← this]; push_cast; ring_nf) (mem_univ (a,ζ)) (mem_univ (0,0))
    rw [zero_add,at0,sub_self,Complex.zero_im,whole hn] at k
    have n0 : (n:ℝ) = 0 := (mul_eq_zero.mp k).resolve_left Real.two_pi_pos.ne'
    have n0' : n = 0 := by exact_mod_cast n0
    change L (a,ζ+period) = L (a,ζ)
    rw [hn,n0']; simp
  have free {a ζ ξ : ℂ} (h : Complex.exp ζ = Complex.exp ξ) : L (a,ζ) = L (a,ξ) := by
    obtain ⟨n,rfl⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
    exact (per a).int_mul n ξ
  let κ : ℂ × ℂ → ℝ := fun p => (L (p.1,Complex.log (p.2-p.1))).im
  have cont (p : ℂ × ℂ) (h : p.1 ≠ p.2) : ContinuousAt κ p := by
    have h' : p.2-p.1 ≠ 0 := sub_ne_zero.mpr h.symm
    let ζ : ℂ × ℂ → ℂ := fun q => Complex.log ((q.2-q.1)/(p.2-p.1))+Complex.log (p.2-p.1)
    have cζ : ContinuousAt ζ p := by
      refine (ContinuousAt.clog (Continuous.continuousAt (by fun_prop)) ?_).add continuousAt_const
      rw [div_self h']; exact Complex.one_mem_slitPlane
    have k : ContinuousAt (fun q : ℂ × ℂ => (L (q.1,ζ q)).im) p :=
      Complex.continuous_im.continuousAt.comp
        (L.continuous.continuousAt.comp (f := fun q : ℂ × ℂ => (q.1,ζ q)) (continuousAt_fst.prodMk cζ))
    refine k.congr ?_
    filter_upwards [(isOpen_ne_fun continuous_fst continuous_snd).mem_nhds h] with q hq
    have hq' : q.2-q.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hq)
    refine congrArg Complex.im (free ?_)
    rw [Complex.exp_add,Complex.exp_log (div_ne_zero hq' h'),Complex.exp_log h',
      Complex.exp_log hq',div_mul_cancel₀ _ h']
  have turn (p : ℂ × ℂ) (h : p.1 ≠ p.2) : ∃ ρ : ℝ, 0 < ρ ∧
      H p.2-H p.1 = ρ*(Complex.exp (κ p*Complex.I)*(p.2-p.1)) := by
    have h' : p.2-p.1 ≠ 0 := sub_ne_zero.mpr h.symm
    obtain ⟨ρ,hρ,e⟩ := exp_im (L (p.1,Complex.log (p.2-p.1)))
    refine ⟨ρ⁻¹,inv_pos.mpr hρ,?_⟩
    rw [show Complex.exp (κ p*Complex.I) = _ from e,hL]
    simp only [G]
    rw [Complex.exp_log h',add_sub_cancel]
    have := Complex.ofReal_ne_zero.mpr hρ.ne'
    push_cast
    field_simp
  refine ⟨κ,cont,turn,fun p h => ?_⟩
  let f : ℂ × ℂ → ℝ := fun q => κ (q.1,q.1+Complex.exp q.2)-κ (q.1+Complex.exp q.2,q.1)
  have ne (q : ℂ × ℂ) : q.1 ≠ q.1+Complex.exp q.2 := fun e =>
    Complex.exp_ne_zero q.2 (left_eq_add.mp e)
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun q =>
    (ContinuousAt.comp (g := κ) (f := fun q : ℂ × ℂ => (q.1,q.1+Complex.exp q.2)) (cont _ (ne q))
      (Continuous.continuousAt (by fun_prop))).sub
    (ContinuousAt.comp (g := κ) (f := fun q : ℂ × ℂ => (q.1+Complex.exp q.2,q.1)) (cont _ (ne q).symm)
      (Continuous.continuousAt (by fun_prop)))
  have all (q w) : f q = f w := steady (c := 1) isPreconnected_univ cf.continuousOn (fun q _ => by
    obtain ⟨ρ,hρ,a⟩ := turn (q.1,q.1+Complex.exp q.2) (ne q)
    obtain ⟨τ,hτ,b⟩ := turn (q.1+Complex.exp q.2,q.1) (ne q).symm
    refine ⟨τ/ρ,?_⟩
    have n1 := Complex.ofReal_ne_zero.mpr hρ.ne'
    have n2 := Complex.exp_ne_zero q.2
    have n3 := Complex.exp_ne_zero (κ (q.1+Complex.exp q.2,q.1)*Complex.I)
    have k : (ρ:ℂ)*Complex.exp (κ (q.1,q.1+Complex.exp q.2)*Complex.I) =
        τ*Complex.exp (κ (q.1+Complex.exp q.2,q.1)*Complex.I) := by
      refine mul_right_cancel₀ n2 ?_
      simp only at a b
      linear_combination -a-b
    simp only [f]
    push_cast
    rw [sub_mul,Complex.exp_sub,mul_one,div_eq_div_iff n3 n1]
    linear_combination k) (mem_univ q) (mem_univ w)
  have h' : p.2-p.1 ≠ 0 := sub_ne_zero.mpr h.symm
  have e1 : p.1+Complex.exp (Complex.log (p.2-p.1)) = p.2 := by rw [Complex.exp_log h']; ring
  have e2 : p.2+Complex.exp (Complex.log (p.2-p.1)+π*Complex.I) = p.1 := by
    rw [Complex.exp_add,Complex.exp_log h',Complex.exp_pi_mul_I]; ring
  have k := all (p.1,Complex.log (p.2-p.1)) (p.2,Complex.log (p.2-p.1)+π*Complex.I)
  simp only [f] at k
  rw [e1,e2] at k
  change κ (p.1,p.2) = κ (p.2,p.1)
  linarith

/-- A continuous injective path has a continuous inverse near time zero. -/
lemma inverse_near {m : ℝ → ℝ} (cm : Continuous m) (im : Function.Injective m) :
    ∃ g : ℝ → ℝ, g (m 0) = 0 ∧ ContinuousAt g (m 0) ∧ ∀ᶠ y in 𝓝 (m 0), m (g y) = y := by
  have gm : Function.LeftInverse (Function.invFun m) m := Function.leftInverse_invFun im
  have hit (ε : ℝ) (hε : 0 < ε) : m '' Icc (-ε) ε ∈ 𝓝 (m 0) := by
    have s := intermediate_value_uIcc (a := -ε) (b := ε) cm.continuousOn
    rw [uIcc_of_le (by linarith : -ε ≤ ε)] at s
    refine mem_of_superset ?_ s
    rcases cm.strictMono_of_inj im with h|h
    · exact uIcc_of_le (h (by linarith : -ε < ε)).le ▸ Icc_mem_nhds (h (by linarith)) (h hε)
    · exact uIcc_of_ge (h (by linarith : -ε < ε)).le ▸ Icc_mem_nhds (h hε) (h (by linarith))
  refine ⟨Function.invFun m,gm 0,?_,?_⟩
  · refine Metric.continuousAt_iff'.mpr fun ε hε => ?_
    filter_upwards [hit (ε/2) (half_pos hε)] with y hy
    obtain ⟨t,ht,rfl⟩ := hy
    rw [gm,gm,Real.dist_eq,sub_zero]
    exact (abs_le.mpr ht).trans_lt (half_lt_self hε)
  · filter_upwards [hit 1 one_pos] with y hy
    obtain ⟨t,-,rfl⟩ := hy
    rw [gm]

/-- The bearing of two points close to `exp (θ i)` on its ray tends to `μ`. -/
def Edge (κ : ℂ × ℂ → ℝ) (θ μ : ℝ) : Prop :=
  Tendsto (fun p : ℝ × ℝ => κ (p.1*Complex.exp (θ*Complex.I),p.2*Complex.exp (θ*Complex.I)))
    (𝓝[{p | p.1 ≠ p.2}] (1,1)) (𝓝 μ)

lemma edge_unique {κ : ℂ × ℂ → ℝ} {θ μ ν : ℝ} (h : Edge κ θ μ) (k : Edge κ θ ν) : μ = ν := by
  haveI : (𝓝[{p : ℝ × ℝ | p.1 ≠ p.2}] (1,1)).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.mp (Metric.mem_closure_iff.mpr fun ε hε => ?_)
    refine ⟨(1,1+ε/2),by simp [hε.ne'],?_⟩
    rw [Prod.dist_eq,dist_self,Real.dist_eq]
    simp only [sub_add_cancel_left,abs_neg,abs_of_pos (half_pos hε)]
    exact max_lt hε (half_lt_self hε)
  exact tendsto_nhds_unique h k

lemma secant_ne {F : ℝ × ℝ → ℂ} {w : ℂ → ℂ} (nw : ∀ φ, w (F (0,φ)) ≠ 0)
    (ne : ∀ t φ, 0 < t → F (t,φ) ≠ F (0,φ)) (p) : secant F w p ≠ 0 := by
  unfold secant
  split_ifs with h
  · exact heading_ne (sub_ne_zero.mpr (ne p.1 p.2 h))
  · exact heading_ne (nw _)

/-- If a flow line runs along the picture of a ray, chords in the ray have a limiting
bearing, whichever way the flow line runs. -/
theorem edge_bearing {H v : ℂ → ℂ} {κ : ℂ × ℂ → ℝ} (b : Bearing H κ) (cH : Continuous H)
    (iH : Function.Injective H) {θ : ℝ} {m : ℝ → ℝ} (cm : Continuous m)
    (im : Function.Injective m) (m0 : m 0 = 1)
    (al : Along v fun t => H (m t*Complex.exp (θ*Complex.I)))
    (cv : ∀ t, ContinuousAt v (H (m t*Complex.exp (θ*Complex.I))))
    (nv : ∀ t, v (H (m t*Complex.exp (θ*Complex.I))) ≠ 0) : ∃ μ, Edge κ θ μ := by
  unfold Edge
  have ha := Complex.exp_ne_zero (θ*Complex.I)
  set a := Complex.exp (θ*Complex.I)
  have apart {s t : ℝ} (h : s ≠ t) : (s:ℂ)*a ≠ t*a := fun e =>
    h (Complex.ofReal_injective (mul_right_cancel₀ ha e))
  let F : ℝ × ℝ → ℂ := fun p => H (m (p.2+p.1)*a)
  have ne (t φ : ℝ) (ht : 0 < t) : F (t,φ) ≠ F (0,φ) := fun e =>
    apart (fun h => ht.ne' (by simpa using im h)) (iH e)
  have cS : Continuous (secant F v) := by
    refine secant_cont (by fun_prop) (fun p => cv _) (fun φ => nv _) (fun φ => ?_) ne
    obtain ⟨σ,c,mono,cσ,hc,eq⟩ := al
    refine ⟨fun t => σ (φ+t),c,fun _ _ h => mono (by linarith),by fun_prop,?_,fun t => eq _⟩
    rintro _ ⟨t,rfl⟩
    exact hc _ ⟨φ+t,rfl⟩
  obtain ⟨L,hL⟩ := Chapter01.lift_log (0:ℝ × ℝ) _ cS (secant_ne (fun φ => nv _) ne)
  have off {q : ℝ × ℝ} (h : 0 < q.1) : (m q.2:ℂ)*a ≠ m (q.2+q.1)*a :=
    apart fun e => h.ne' (by simpa using (im e).symm)
  let f : ℝ × ℝ → ℝ := fun q => (L q).im-κ (m q.2*a,m (q.2+q.1)*a)
  have const {q : ℝ × ℝ} (h : 0 < q.1) : f q = f (1,0) := by
    refine steady (S := {q : ℝ × ℝ | 0 < q.1}) (c := a)
      ((convex_halfSpace_gt (LinearMap.fst ℝ ℝ ℝ).isLinear 0).isPreconnected)
      (fun q hq => ContinuousAt.continuousWithinAt ?_) (fun q hq => ?_) h (show (0:ℝ) < 1 from one_pos)
    · exact ContinuousAt.sub (by fun_prop) (ContinuousAt.comp (g := κ)
        (f := fun q : ℝ × ℝ => ((m q.2:ℂ)*a,(m (q.2+q.1):ℂ)*a)) (b.cont _ (off hq))
        (Continuous.continuousAt (by fun_prop)))
    · obtain ⟨ρ,-,e⟩ := exp_im (L q)
      obtain ⟨τ,-,g⟩ := b.turn (m q.2*a,m (q.2+q.1)*a) (off hq)
      simp only at g
      have n := Complex.exp_ne_zero (κ (m q.2*a,m (q.2+q.1)*a)*Complex.I)
      rw [hL,secant,if_pos (show 0 < q.1 from hq),heading] at e
      simp only [F,add_zero] at e
      refine ⟨ρ*τ*(m (q.2+q.1)-m q.2)/‖H (m (q.2+q.1)*a)-H (m q.2*a)‖,?_⟩
      simp only [f]
      push_cast
      rw [sub_mul,Complex.exp_sub,e]
      nth_rw 1 [g]
      field_simp
  obtain ⟨g,g0,cg,hg⟩ := inverse_near cm im
  rw [m0] at g0 cg hg
  refine ⟨(L (0,0)).im-f (1,0),?_⟩
  have lim : Tendsto (fun p : ℝ × ℝ => (L (|g p.2-g p.1|,min (g p.1) (g p.2))).im-f (1,0))
      (𝓝 (1,1)) (𝓝 ((L (0,0)).im-f (1,0))) := by
    have c1 : ContinuousAt (fun p : ℝ × ℝ => g p.1) (1,1) :=
      ContinuousAt.comp (g := g) (f := Prod.fst) cg continuousAt_fst
    have c2 : ContinuousAt (fun p : ℝ × ℝ => g p.2) (1,1) :=
      ContinuousAt.comp (g := g) (f := Prod.snd) cg continuousAt_snd
    have c : ContinuousAt (fun p : ℝ × ℝ => (|g p.2-g p.1|,min (g p.1) (g p.2))) (1,1) :=
      (c2.sub c1).abs.prodMk (c1.min c2)
    have k : ContinuousAt (fun p : ℝ × ℝ => (L (|g p.2-g p.1|,min (g p.1) (g p.2))).im-f (1,0)) (1,1) :=
      (ContinuousAt.comp (g := fun q => (L q).im) (Continuous.continuousAt (by fun_prop)) c).sub
        continuousAt_const
    have := k.tendsto
    simpa [g0] using this
  refine (lim.mono_left nhdsWithin_le_nhds).congr' ?_
  have h1 := (continuous_fst.tendsto ((1:ℝ),(1:ℝ))).eventually hg
  have h2 := (continuous_snd.tendsto ((1:ℝ),(1:ℝ))).eventually hg
  filter_upwards [nhdsWithin_le_nhds h1,nhdsWithin_le_nhds h2,self_mem_nhdsWithin] with p e1 e2 np
  have key {s t : ℝ} (h : s < t) : κ (m s*a,m t*a) = (L (t-s,s)).im-f (1,0) := by
    rw [← const (q := (t-s,s)) (sub_pos.mpr h)]
    simp only [f,add_sub_cancel]; ring
  rcases lt_trichotomy (g p.1) (g p.2) with h|h|h
  · rw [abs_of_pos (sub_pos.mpr h),min_eq_left h.le,← key h,e1,e2]
  · exact (np (by rw [← e1,← e2,h])).elim
  · rw [abs_of_neg (sub_neg.mpr h),neg_sub,min_eq_right h.le,← key h,e1,e2]
    exact (b.swap (p.1*a,p.2*a) (apart np)).symm

end
end Kinsey.TopologyOfSurfaces.Chapter11.Phase
