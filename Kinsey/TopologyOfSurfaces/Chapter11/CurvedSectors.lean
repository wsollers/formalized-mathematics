import Kinsey.TopologyOfSurfaces.Chapter11.SectorTurn
import Kinsey.TopologyOfSurfaces.Chapter11.Bearings

/-! The angle rule for a sector seen through a homeomorphic picture of the plane. -/

namespace Kinsey.TopologyOfSurfaces.Chapter11.Phase
open Set Filter
open scoped Topology Real
noncomputable section

/-- The quotient `(exp z - 1)/z`, continued by `1`. -/
def stretch (z : ℂ) : ℂ := dslope Complex.exp 0 z

lemma stretch_mul (z : ℂ) : z*stretch z = Complex.exp z-1 := by
  simpa [stretch] using sub_smul_dslope Complex.exp 0 z

lemma stretch_cont : Continuous stretch := continuous_iff_continuousAt.mpr fun z => by
  by_cases h : z = 0
  · subst h
    exact continuousAt_dslope_same.mpr Complex.differentiableAt_exp
  · exact (continuousAt_dslope_of_ne h).mpr Complex.continuous_exp.continuousAt

lemma stretch_zero : stretch 0 = 1 := by simp [stretch,dslope_same]

lemma stretch_ne {z : ℂ} (h : |z.im| < 2*π) : stretch z ≠ 0 := by
  intro e
  have k := stretch_mul z
  rw [e,mul_zero] at k
  obtain ⟨n,hn⟩ := Complex.exp_eq_one_iff.mp (sub_eq_zero.mp k.symm)
  have i : z.im = n*(2*π) := by rw [hn]; simp
  have n0 : n = 0 := by
    rw [i,abs_mul,abs_of_pos Real.two_pi_pos] at h
    have : |(n:ℝ)| < 1 := by
      by_contra! c
      nlinarith [Real.two_pi_pos]
    exact Int.abs_lt_one_iff.mp (by exact_mod_cast this)
  rw [hn,n0] at e
  simp [stretch_zero] at e

lemma stretch_real (u : ℝ) : ∃ ρ : ℝ, stretch u = ρ := by
  by_cases h : u = 0
  · exact ⟨1,by simp [h,stretch_zero]⟩
  · refine ⟨(Real.exp u-1)/u,?_⟩
    have h' := Complex.ofReal_ne_zero.mpr h
    push_cast
    rw [eq_div_iff h',mul_comm,stretch_mul]

lemma drift_ray {s : Sector} {x : ℂ} {α β γ : ℝ} {N : Set ℂ}
    {e : Quadrant ≃ₜ ↥(wedge x α β ∩ N)}
    (h : (∀ p, p.val.im = 0 ↔ (e p).val ∈ ray x γ) ∨ ∀ p, p.val.re = 0 ↔ (e p).val ∈ ray x γ)
    {p : Quadrant} (hp : p ≠ corner) (k : (e p).val ∈ ray x γ) (t : ℝ) :
    (e (drift s t p)).val ∈ ray x γ := by
  have n : p.val ≠ 0 := fun q => hp ((corner_iff p).mpr q)
  rcases h with h|h
  · exact (h _).mp ((run_im s t n).mpr ((h p).mpr k))
  · exact (h _).mp ((run_re s t n).mpr ((h p).mpr k))

/-- In the straight picture the chord from a point of the unit circle to its position after
a fixed time turns by the angle of the sector plus the excess of its kind. -/
theorem plane_turn {s : Sector} {α β : ℝ} (hab : α < β) (hβ : β < α+2*π)
    (e : Quadrant ≃ₜ ↥(wedge 0 α β ∩ univ)) (e0 : (e corner).val = 0)
    {P : ℝ → Quadrant} (cP : Continuous P) (nP : ∀ φ, P φ ≠ corner)
    (eP : ∀ φ ∈ Icc α β, (e (P φ)).val = 0+(1:ℝ)*Complex.exp (φ*Complex.I))
    (eα : ∀ p, p.val.im = 0 ↔ (e p).val ∈ ray 0 α)
    (eβ : ∀ p, p.val.re = 0 ↔ (e p).val ∈ ray 0 β) {T : ℝ} (hT : 0 < T)
    {A : ℝ → ℝ} (cA : ContinuousOn A (Icc α β))
    (hA : ∀ φ ∈ Icc α β, ∃ ρ : ℝ, 0 < ρ ∧ Complex.exp (A φ*Complex.I) =
      ρ*((e (drift s T (P φ))).val-(e (P φ)).val)) : A β-A α = β-α+excess s := by
  let F : ℝ × ℝ → ℂ := logMotion s e P
  have cF : Continuous F := logMotion_cont hβ e e0 cP nP
  have bF (p) : (F p).im ∈ Icc α β :=
    (turned_mem hβ (e _).2.1 (moved_ne e e0 (drift_ne s _ (nP _)))).1
  let δ : ℝ → ℂ := fun φ => F (T,φ)-F (0,φ)
  let U : Set ℂ := {z | |z.im| < 2*π}
  have bδ (φ) : δ φ ∈ U := by
    have a := bF (T,φ); have b := bF (0,φ)
    change |(F (T,φ)-F (0,φ)).im| < 2*π
    rw [Complex.sub_im,abs_lt]
    exact ⟨by linarith [a.1,b.2],by linarith [a.2,b.1]⟩
  have vU : Convex ℝ U := by
    have : U = Complex.imLm ⁻¹' Ioo (-(2*π)) (2*π) := by ext z; exact abs_lt (a := z.im)
    rw [this]; exact (convex_Ioo _ _).linear_preimage _
  have oU : IsOpen U := isOpen_lt (by fun_prop) continuous_const
  haveI : ContractibleSpace U := vU.contractibleSpace ⟨_,bδ 0⟩
  haveI : LocallyPathConnectedSpace U := oU.locallyPathConnectedSpace
  obtain ⟨Λ,hΛ⟩ := Chapter01.lift_log (⟨_,bδ 0⟩ : U) (fun z => stretch z.val)
    (stretch_cont.comp continuous_subtype_val) fun z => stretch_ne z.2
  have real {z w : U} (hz : z.val.im = 0) (hw : w.val.im = 0) : (Λ z).im = (Λ w).im := by
    let j : ℝ → U := fun u => ⟨u,by simp [U,Real.pi_pos]⟩
    have cj : Continuous j := Complex.continuous_ofReal.subtype_mk _
    have k := steady (S := univ) (c := 1) isPreconnected_univ (f := fun u => (Λ (j u)).im)
      (Continuous.continuousOn (by fun_prop)) (fun u _ => by
        obtain ⟨ρ,-,h⟩ := exp_im (Λ (j u))
        obtain ⟨τ,hτ⟩ := stretch_real u
        refine ⟨ρ*τ,?_⟩
        rw [h,hΛ]; change _*stretch u = _
        rw [hτ]; push_cast; ring) (mem_univ z.val.re) (mem_univ w.val.re)
    have back {z : U} (hz : z.val.im = 0) : j z.val.re = z :=
      Subtype.ext (Complex.ext (by simp [j]) (by simp [j,hz]))
    simpa only [back hz,back hw] using k
  have cδ : Continuous δ := by fun_prop
  let D : ℝ × ℝ → ℂ := fun p => heading (F (max p.1 T,p.2)-F (0,p.2))
  have nF (t φ : ℝ) (ht : 0 < t) : F (t,φ)-F (0,φ) ≠ 0 :=
    sub_ne_zero.mpr (logMotion_ne hβ e e0 nP t φ ht)
  have nD (p : ℝ × ℝ) := nF (max p.1 T) p.2 (hT.trans_le (le_max_right _ _))
  have cD : Continuous D := continuous_iff_continuousAt.mpr fun p =>
    ContinuousAt.comp (g := heading) (f := fun p : ℝ × ℝ => F (max p.1 T,p.2)-F (0,p.2))
      (heading_cont (nD p)) (Continuous.continuousAt (by fun_prop))
  have expF (p) : Complex.exp (F p) = (e (drift s p.1 (P p.2))).val-0 :=
    logMotion_exp hβ e e0 nP p
  have d0 (p) : drift s 0 p = p := Subtype.ext (run_zero s _)
  have key := chord_turn hab hβ one_pos (subset_univ _) e e0 cP nP eP eα eβ cD
    (fun p => heading_ne (nD p)) hT.le (fun t φ _ h => by simp only [D,max_eq_left h]; rfl)
    (fun t φ h _ => by simp only [D,max_eq_right h,max_self])
    (l := fun φ => A φ*Complex.I-φ*Complex.I-Λ ⟨δ φ,bδ φ⟩)
    (((Complex.continuous_ofReal.comp_continuousOn cA).mul continuousOn_const).sub
      (Continuous.continuousOn (by fun_prop)) |>.sub
      (Λ.continuous.comp (cδ.subtype_mk bδ)).continuousOn) fun φ hφ => by
      obtain ⟨ρ,hρ,h⟩ := hA φ hφ
      have n : δ φ ≠ 0 := nF T φ hT
      have nn := norm_pos_iff.mpr n
      have nc := Complex.ofReal_ne_zero.mpr nn.ne'
      have a0 : Complex.exp (F (0,φ)) = (e (P φ)).val := by rw [expF,d0,sub_zero]
      have a1 : Complex.exp (F (T,φ)) = (e (drift s T (P φ))).val := by rw [expF,sub_zero]
      have a2 := eP φ hφ
      rw [zero_add,Complex.ofReal_one,one_mul] at a2
      have a3 : Complex.exp (δ φ) = (e (drift s T (P φ))).val/Complex.exp (φ*Complex.I) := by
        rw [Complex.exp_sub,a0,a1,a2]
      have n1 := Complex.exp_ne_zero (φ*Complex.I)
      have n2 := stretch_ne (bδ φ)
      have a4 := stretch_mul (δ φ)
      refine ⟨ρ*‖δ φ‖,mul_pos hρ nn,?_⟩
      rw [Complex.exp_sub,Complex.exp_sub,h,hΛ,a2]
      have d : D (0,φ) = heading (δ φ) := by simp only [D,max_eq_right hT.le]; rfl
      rw [d,heading]
      rw [a3] at a4
      change _/stretch (δ φ) = _
      push_cast
      rw [mul_assoc (ρ:ℂ),mul_div_cancel₀ _ nc,div_div,div_eq_iff (mul_ne_zero n1 n2)]
      rw [eq_sub_iff_add_eq,eq_div_iff n1] at a4
      linear_combination -ρ*a4
  have side {γ : ℝ} (hγ : γ ∈ Icc α β) (h : (∀ p, p.val.im = 0 ↔ (e p).val ∈ ray 0 γ) ∨
      ∀ p, p.val.re = 0 ↔ (e p).val ∈ ray 0 γ) : (δ γ).im = 0 := by
    have r : (e (P γ)).val ∈ ray 0 γ := ⟨1,zero_le_one,eP γ hγ⟩
    have i (t) : (F (t,γ)).im = γ := turned_ray hβ hγ (drift_ray h (nP γ) r t)
      (moved_ne e e0 (drift_ne s _ (nP _)))
    change (F (T,γ)-F (0,γ)).im = 0
    rw [Complex.sub_im,i,i,sub_self]
  have same := real (z := ⟨δ α,bδ α⟩) (w := ⟨δ β,bδ β⟩)
    (side (left_mem_Icc.mpr hab.le) (.inl eα)) (side (right_mem_Icc.mpr hab.le) (.inr eβ))
  simp at key
  linarith

/-- The turning of the field along the picture of an arc of the unit circle. The bearings
at the two edges depend only on the edges, so they cancel between adjacent sectors. -/
theorem curved_sector {s : Sector} {H v : ℂ → ℂ} {κ : ℂ × ℂ → ℝ} (b : Bearing H κ)
    (cH : Continuous H) (iH : Function.Injective H) {α β : ℝ} (hab : α < β) (hβ : β < α+2*π)
    (e : Quadrant ≃ₜ ↥(wedge 0 α β ∩ univ)) (e0 : (e corner).val = 0)
    (eα : ∀ p, p.val.im = 0 ↔ (e p).val ∈ ray 0 α)
    (eβ : ∀ p, p.val.re = 0 ↔ (e p).val ∈ ray 0 β)
    (cv : ∀ z ≠ 0, ContinuousAt v (H z)) (nv : ∀ z ≠ 0, v (H z) ≠ 0)
    (al : ∀ p ≠ corner, Along v fun t => H (e (drift s t p)).val)
    {l : ℝ → ℂ} (cl : ContinuousOn l (Icc α β))
    (hl : ∀ φ ∈ Icc α β, Complex.exp (l φ) = v (H (Complex.exp (φ*Complex.I)))) :
    ∃ μ ν, Edge κ α μ ∧ Edge κ β ν ∧ (l β).im-(l α).im = β-α+excess s+ν-μ := by
  obtain ⟨P,cP,nP,eP⟩ := arc_points hab one_pos (subset_univ _) e e0
  have d0 (p) : drift s 0 p = p := Subtype.ext (run_zero s _)
  have eP' (φ) (h : φ ∈ Icc α β) : (e (P φ)).val = Complex.exp (φ*Complex.I) := by
    simpa using eP φ h
  let B : ℝ × ℝ → ℂ := fun p => (e (drift s p.1 (P p.2))).val
  have cB : Continuous B := continuous_subtype_val.comp (e.continuous.comp (drift_cont s cP nP))
  have nB (p) : B p ≠ 0 := moved_ne e e0 (drift_ne s _ (nP _))
  have B0 (φ) : B (0,φ) = (e (P φ)).val := congrArg (fun p => (e p).val) (d0 _)
  have move {t u φ : ℝ} (h : t ≠ u) : B (t,φ) ≠ B (u,φ) := fun q => by
    have q := e.injective (Subtype.ext q)
    refine drift_moves s (sub_ne_zero.mpr h) (drift_ne s u (nP φ)) (Eq.trans ?_ q)
    have k := (run_add s (t-u) u (P φ).val).symm
    rw [sub_add_cancel] at k
    exact Subtype.ext k
  let F : ℝ × ℝ → ℂ := fun p => H (B p)
  have neF (t φ : ℝ) (ht : 0 < t) : F (t,φ) ≠ F (0,φ) := fun h => move ht.ne' (iH h)
  have cS : Continuous (secant F v) := secant_cont (cH.comp cB) (fun p => cv _ (nB p))
    (fun φ => nv _ (nB _)) (fun φ => al _ (nP φ)) neF
  obtain ⟨L,hL⟩ := Chapter01.lift_log (0:ℝ × ℝ) _ cS (secant_ne (fun φ => nv _ (nB _)) neF)
  have read {t φ : ℝ} (ht : 0 < t) : ∃ ρ : ℝ, 0 < ρ ∧
      Complex.exp (((L (t,φ)).im-κ (B (0,φ),B (t,φ)) : ℝ)*Complex.I) =
        ρ*(B (t,φ)-B (0,φ)) := by
    obtain ⟨ρ,hρ,h⟩ := exp_im (L (t,φ))
    obtain ⟨τ,hτ,g⟩ := b.turn (B (0,φ),B (t,φ)) (move ht.ne)
    simp only at g
    have n := Complex.exp_ne_zero (κ (B (0,φ),B (t,φ))*Complex.I)
    have p := norm_pos_iff.mpr (sub_ne_zero.mpr (neF t φ ht))
    rw [hL,secant,if_pos ht,heading] at h
    refine ⟨ρ*τ/‖F (t,φ)-F (0,φ)‖,div_pos (mul_pos hρ hτ) p,?_⟩
    have p' := Complex.ofReal_ne_zero.mpr p.ne'
    push_cast
    rw [sub_mul,Complex.exp_sub,h,show F (t,φ)-F (0,φ) = _ from g] at *
    field_simp
  have side {γ : ℝ} (hγ : γ ∈ Icc α β) (h : (∀ p, p.val.im = 0 ↔ (e p).val ∈ ray 0 γ) ∨
      ∀ p, p.val.re = 0 ↔ (e p).val ∈ ray 0 γ) :
      ∃ μ, Edge κ γ μ ∧ (L (1,γ)).im-κ (B (0,γ),B (1,γ)) = (L (0,γ)).im-μ := by
    have r : (e (P γ)).val ∈ ray 0 γ := ⟨1,zero_le_one,eP γ hγ⟩
    let m : ℝ → ℝ := fun t => ‖B (t,γ)‖
    have em (t) : B (t,γ) = m t*Complex.exp (γ*Complex.I) := by
      obtain ⟨ρ,hρ,h⟩ := drift_ray h (nP γ) r t
      have h : B (t,γ) = _ := h
      have n : m t = ρ := by
        change ‖B (t,γ)‖ = ρ
        rw [h,zero_add,norm_mul,Complex.norm_exp_ofReal_mul_I,Complex.norm_real,
          Real.norm_of_nonneg hρ,mul_one]
      rw [n,h,zero_add]
    have cm : Continuous m := by fun_prop
    have im : Function.Injective m := fun t u h => by
      by_contra n
      exact move n (by rw [em t,em u,h])
    have m0 : m 0 = 1 := by
      change ‖B (0,γ)‖ = 1
      rw [B0,eP' γ hγ,Complex.norm_exp_ofReal_mul_I]
    obtain ⟨μ,hμ⟩ := edge_bearing (v := v) b cH iH (θ := γ) cm im m0
      (by convert al _ (nP γ) using 2 with t; exact congrArg H (em t).symm)
      (fun t => by rw [← em]; exact cv _ (nB _)) fun t => by rw [← em]; exact nv _ (nB _)
    refine ⟨μ,hμ,?_⟩
    let f : ℝ → ℝ := fun t => (L (t,γ)).im-κ (B (0,γ),B (t,γ))
    have const {t : ℝ} (ht : 0 < t) : f t = f 1 := by
      refine steady (S := Ioi 0) (c := Complex.exp (γ*Complex.I)) isPreconnected_Ioi
        (fun t ht => ContinuousAt.continuousWithinAt ?_) (fun t ht => ?_) ht
        (show (0:ℝ) < 1 from one_pos)
      · exact ContinuousAt.sub (by fun_prop) (ContinuousAt.comp (g := κ)
          (f := fun t => (B (0,γ),B (t,γ))) (b.cont _ (move (ne_of_lt ht)))
          (Continuous.continuousAt (by fun_prop)))
      · obtain ⟨ρ,-,h⟩ := read (φ := γ) ht
        refine ⟨ρ*(m t-m 0),h.trans ?_⟩
        rw [em t,em 0]; push_cast; ring
    have pair : Tendsto (fun t => (m 0,m t)) (𝓝[>] 0) (𝓝[{p | p.1 ≠ p.2}] (1,1)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · have c : Continuous fun t => (m 0,m t) := by fun_prop
        have := c.tendsto 0
        rw [m0] at this
        rw [m0]
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact fun q => (ne_of_lt ht) (im q)
    have t1 : Tendsto f (𝓝[>] 0) (𝓝 ((L (0,γ)).im-μ)) := by
      refine Tendsto.sub ?_ ?_
      · have c : Continuous fun t : ℝ => (L (t,γ)).im := by fun_prop
        exact (c.tendsto 0).mono_left nhdsWithin_le_nhds
      · refine (hμ.comp pair).congr fun t => ?_
        change κ (m 0*_,m t*_) = _
        rw [← em,← em]
    have t2 : Tendsto f (𝓝[>] 0) (𝓝 (f 1)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (const ht).symm
    exact tendsto_nhds_unique t2 t1
  have mα : α ∈ Icc α β := left_mem_Icc.mpr hab.le
  have mβ : β ∈ Icc α β := right_mem_Icc.mpr hab.le
  obtain ⟨μ,hμ,k1⟩ := side mα (.inl eα)
  obtain ⟨ν,hν,k2⟩ := side mβ (.inr eβ)
  have turn := plane_turn (s := s) hab hβ e e0 cP nP eP eα eβ one_pos
    (A := fun φ => (L (1,φ)).im-κ (B (0,φ),B (1,φ)))
    (Continuous.continuousOn (continuous_iff_continuousAt.mpr fun φ =>
      ContinuousAt.sub (by fun_prop) (ContinuousAt.comp (g := κ)
        (f := fun φ => (B (0,φ),B (1,φ))) (b.cont _ (move (by norm_num)))
        (Continuous.continuousAt (by fun_prop))))) fun φ _ => by
      obtain ⟨ρ,hρ,h⟩ := read (t := 1) (φ := φ) one_pos
      exact ⟨ρ,hρ,by rw [h,B0]⟩
  have last : (L (0,α)).im-(l α).im = (L (0,β)).im-(l β).im := by
    refine steady (S := Icc α β) (c := 1) isPreconnected_Icc
      (f := fun φ => (L (0,φ)).im-(l φ).im)
      ((Continuous.continuousOn (by fun_prop)).sub (Complex.continuous_im.comp_continuousOn cl))
      (fun φ hφ => ?_) mα mβ
    obtain ⟨ρ,-,h⟩ := exp_im (L (0,φ))
    obtain ⟨τ,hτ,g⟩ := exp_im (l φ)
    have w : v (F (0,φ)) = Complex.exp (l φ) := by
      rw [hl φ hφ]; change v (H (B (0,φ))) = _; rw [B0,eP' φ hφ]
    rw [hL,secant,if_neg (lt_irrefl _),heading,w] at h
    refine ⟨ρ/‖Complex.exp (l φ)‖/τ,?_⟩
    have n := Complex.exp_ne_zero (l φ)
    have nt := Complex.ofReal_ne_zero.mpr hτ.ne'
    push_cast
    rw [sub_mul,Complex.exp_sub,h,g]
    field_simp
  refine ⟨μ,ν,hμ,hν,?_⟩
  linarith

end
end Kinsey.TopologyOfSurfaces.Chapter11.Phase
