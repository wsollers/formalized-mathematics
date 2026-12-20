import Lebl.TastyBitsOfSeveralComplexVariables.Chapter03.Strips

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter03
open Set Complex Filter Metric Chapter01 Chapter02
open scoped Topology ContDiff

private lemma slope_control {g : ℂ → ℝ} {t : ℂ} {D : ℂ →L[ℝ] ℝ}
    (h : HasStrictFDerivAt g D t) (v : D I ≠ 0) :
    ∃ L : ℝ, 0 < L ∧ ∃ V ∈ 𝓝 t, ∀ z ∈ V, ∀ w ∈ V, g z = g w →
      |z.im-w.im| ≤ L * |z.re-w.re| := by
  let B := |D I|/2
  have pos : 0 < B := half_pos (abs_pos.mpr v)
  have near := h.isLittleO.def pos
  rw [nhds_prod_eq] at near
  obtain ⟨U,u,V,s,k⟩ := mem_prod_iff.mp near
  refine ⟨(|D 1|+B)/B,by positivity,U ∩ V,inter_mem u s,fun z hz w hw e => ?_⟩
  have a := k (show (z,w) ∈ U ×ˢ V from ⟨hz.1,hw.2⟩)
  change ‖g z - g w - D (z-w)‖ ≤ B*‖z-w‖ at a
  rw [e,sub_self,zero_sub,norm_neg,Real.norm_eq_abs] at a
  have l := a.trans (mul_le_mul_of_nonneg_left (norm_le_abs_re_add_abs_im _) pos.le)
  have q : D (z-w) = (z.re-w.re)*D 1 + (z.im-w.im)*D I := by
    have eq : z-w = (z.re-w.re) • (1:ℂ) + (z.im-w.im) • I := by
      apply Complex.ext <;> simp [Complex.real_smul]
    rw [eq,map_add,map_smul,map_smul]; rfl
  rw [sub_re,sub_im] at l
  have b := norm_sub_le (D (z-w)) ((z.re-w.re)*D 1)
  simp only [Real.norm_eq_abs] at b
  rw [show D (z-w) - (z.re-w.re)*D 1 = (z.im-w.im)*D I by linarith,
    abs_mul,abs_mul] at b
  rw [div_mul_eq_mul_div,le_div_iff₀ pos]
  unfold B at *
  linarith

variable {n : ℕ} {U M : Set (Space n)} {f : Space n → ℂ} {r : Space n → ℝ}

private lemma transverse (o : IsOpen U) (c : ContinuousOn f U)
    (d : DifferentiableOn ℂ f (U \ M)) (m : M ∩ U = {x ∈ U | r x = 0})
    (sm : ContDiffOn ℝ ∞ r U) (a b : Space n) (t : ℂ) (ht : t • a + b ∈ U)
    (nz : fderiv ℝ r (t • a + b) (I • a) ≠ 0) :
    DifferentiableAt ℂ (fun z : ℂ => f (z • a + b)) t := by
  let A := (ContinuousLinearMap.id ℂ ℂ).smulRight a
  let l (z : ℂ) := z • a + b
  have dl : Differentiable ℂ l := by unfold l; fun_prop
  have h : HasStrictFDerivAt l (A.restrictScalars ℝ) t :=
    (A.restrictScalars ℝ).hasStrictFDerivAt.add_const b
  have e {x} (hx : x ∈ U) : x ∈ M ↔ r x = 0 := by
    have q : x ∈ M ∩ U ↔ x ∈ {y ∈ U | r y = 0} := by rw [m]
    simpa [hx] using q
  obtain ⟨L,lp,V,v,q⟩ := slope_control
    (((sm.contDiffAt (o.mem_nhds ht)).hasStrictFDerivAt (by simp)).comp t h) nz
  obtain ⟨R,hr,k⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem v ((o.preimage dl.continuous).mem_nhds (show t ∈ l ⁻¹' U from ht)))
  have maps : MapsTo l (closedBall t R) U := fun _ hx => (k hx).2
  refine Strips.remove (S := l ⁻¹' M) hr (c.comp dl.continuous.continuousOn maps) ?_ lp
    (fun z hz h w hw b =>
      q z (k hz).1 w (k hw).1 (((e (maps hz)).mp h).trans ((e (maps hw)).mp b).symm))
  intro z hz b
  have un := o.mem_nhds (maps hz)
  have rn := (sm.continuousOn.continuousAt un).eventually_ne (mt (e (maps hz)).mpr b)
  exact (d.differentiableAt ((rn.and un).mono fun _ h => ⟨h.2,mt (e h.2).mp h.1⟩)).comp z (dl z)

-- Split even a tangent direction into two transverse directions. On
-- the auxiliary bidisc both separate-variable tests are then available.
private lemma removable_line (o : IsOpen U) (c : ContinuousOn f U)
    (d : ∀ x ∈ U \ M, DifferentiableAt ℂ f x) (a b : Space n) (t : ℂ)
    (ht : t • a + b ∈ U) (h : DefiningFunction ∞ M (t • a + b) r) :
    DifferentiableAt ℂ (fun z : ℂ => f (z • a + b)) t := by
  let p := t • a + b
  let D := fderiv ℝ r p
  have ne : D.toLinearMap ≠ 0 := fun e => (local_data h).2.1
    (ContinuousLinearMap.ext fun y => DFunLike.congr_fun e y)
  obtain ⟨w,hw⟩ := LinearMap.surjective ne (|D (I • a)|+1)
  change D w = |D (I • a)|+1 at hw
  let u := -(I • w)
  let v := a-u
  have e : D (I • u) = |D (I • a)|+1 := by simp [u,J_sq,hw]
  have nu : D (I • u) ≠ 0 := by rw [e]; positivity
  have nv : D (I • v) ≠ 0 := by
    rw [show v = a-u from rfl,smul_sub,map_sub,e]
    linarith [le_abs_self (D (I • a))]
  have cont (x : Space n) : ContinuousAt (fun y => fderiv ℝ r y (I • x)) p :=
    ((local_data h).1.continuousAt_fderiv (by simp)).clm_apply continuousAt_const
  obtain ⟨_,T,hT,_,s,z⟩ := h
  obtain ⟨V,k,ov,pv⟩ := _root_.mem_nhds_iff.mp
    (inter_mem (o.mem_nhds ht) (inter_mem hT ((cont u).eventually_ne nu |>.and
      ((cont v).eventually_ne nv))))
  have sub : V ⊆ U := fun _ hx => (k hx).1
  have m : M ∩ V = {x ∈ V | r x = 0} := by
    ext x
    exact ⟨fun h => ⟨h.2,(z x (k h.2).2.1).2.mp h.1⟩,fun h =>
      ⟨(z x (k h.1).2.1).2.mpr h.2,h.1⟩⟩
  have line := transverse ov (c.mono sub)
    (show DifferentiableOn ℂ f (V \ M) from fun x hx =>
      (d x ⟨sub hx.1,hx.2⟩).differentiableWithinAt) m
    (s.mono fun _ hx => (k hx).2.1)
  let P (x : Space 2) := x 0 • u + x 1 • v + b
  let j (z : ℂ) : Space 2 := fun _ => z
  have jp (z) : P (j z) = z • a + b := by simp [P,j,v,smul_sub]
  have cp : Continuous P := by unfold P; fun_prop
  have op := ov.preimage cp
  have reg : DifferentiableOn ℂ (f ∘ P) (P ⁻¹' V) := by
    apply joint op
    refine ⟨local_of_continuous op ((c.mono sub).comp cp.continuousOn (fun _ h => h)),?_⟩
    intro x hx i
    fin_cases i
    · unfold slice
      simpa [P,Function.comp_def,add_assoc] using line u (x 1 • v + b) (x 0)
        (by simpa [P,add_assoc] using (show P x ∈ V from hx))
        (by simpa [P,add_assoc] using (k (show P x ∈ V from hx)).2.2.1)
    · have eq (z : ℂ) : z • v + (x 0 • u + b) = x 0 • u + z • v + b := by abel
      unfold slice
      simpa [P,Function.comp_def,eq] using line v (x 0 • u + b) (x 1)
        (by rw [eq]; exact hx) (by rw [eq]; exact (k (show P x ∈ V from hx)).2.2.2)
  have jt : j t ∈ P ⁻¹' V := by rw [mem_preimage,jp]; exact pv
  have dj : Differentiable ℂ j := by unfold j; fun_prop
  simpa [Function.comp_def,jp] using (reg.differentiableAt (op.mem_nhds jt)).comp t (dj t)

theorem exercise_3_4_9 (o : IsOpen U) (s : M ⊆ U) (h : Hypersurface ∞ M)
    (c : ContinuousOn f U) (d : ∀ x ∈ U \ M, DifferentiableAt ℂ f x) :
    DifferentiableOn ℂ f U := by
  apply joint o
  apply (exercise_1_1_6 o).mpr
  refine ⟨local_of_continuous o c,fun a b t ht => ?_⟩
  by_cases m : t • a + b ∈ M
  · obtain ⟨r,hr⟩ := h _ m
    exact (removable_line o c d a b t (s m) hr).differentiableWithinAt
  exact ((d _ ⟨ht,m⟩).comp t (show DifferentiableAt ℂ (fun z : ℂ => z • a + b) t by
    fun_prop)).differentiableWithinAt
abbrev ContinuousHypersurfaceRemovability := @exercise_3_4_9

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter03
