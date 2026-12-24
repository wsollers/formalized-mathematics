import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.SheetMultiplicity

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Set Filter Chapter01 SheetSelection ComponentRecovery Polynomial Metric
open scoped Topology

namespace TiltedLines

variable {n k : ℕ} {U : Set (Space n)} {D : Set ℂ}
    {P : Space n → ℂ[X]} {F : Space n × ℂ → ℂ}

def Reduced (F : Space n × ℂ → ℂ) :=
  ∀ g : Space n × ℂ → ℂ, (∀ᶠ z in 𝓝 0, DifferentiableAt ℂ g z) →
    (∀ᶠ z in 𝓝 0, F z = 0 → g z = 0) →
    ∃ h : Space n × ℂ → ℂ, (∀ᶠ z in 𝓝 0, DifferentiableAt ℂ h z) ∧
      ∀ᶠ z in 𝓝 0, g z = F z * h z

lemma central {l : ℕ} {g h : Space n × ℂ → ℂ}
    (v : ∀ w, F (0,w) = w ^ k) (a : ∀ w, g (0,w) = w ^ l)
    (d : ∀ᶠ z in 𝓝 0, DifferentiableAt ℂ h z)
    (e : ∀ᶠ z in 𝓝 0, g z = F z * h z) : k ≤ l := by
  have m : Tendsto (fun w : ℂ => ((0:Space n),w)) (𝓝 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have eq : (id : ℂ → ℂ) ^ l =ᶠ[𝓝 0] (id : ℂ → ℂ) ^ k * (fun t => h (0,t)) := by
    filter_upwards [m.eventually e] with w hw
    exact (a w).symm.trans (hw.trans (congrArg (· * h (0,w)) (v w)))
  have hol : AnalyticAt ℂ (fun w => h ((0 : Space n),w)) 0 :=
    Complex.analyticAt_iff_eventually_differentiableAt.mpr ((m.eventually d).mono fun w t =>
      t.comp w ((differentiableAt_const _).prodMk differentiableAt_id))
  have ord := analyticOrderAt_congr eq
  rw [analyticOrderAt_mul (analyticAt_id.pow k) hol,
    analyticOrderAt_pow analyticAt_id,analyticOrderAt_pow analyticAt_id,
    analyticOrderAt_id,nsmul_eq_mul,nsmul_eq_mul,mul_one,mul_one] at ord
  exact_mod_cast (show (k : ℕ∞) ≤ l by rw [ord]; exact le_self_add)

def straighten (z : Space n × ℂ) : Space n × ℂ := ((1-z.2) • z.1,z.2)

def untilt (z : Space n × ℂ) : Space n × ℂ := ((1-z.2)⁻¹ • z.1,z.2)

lemma reduced_tilt {B : Set (Space n)} (poly : WeierstrassPolynomial U k P)
    (dense : U ⊆ closure B) (simple : ∀ x ∈ B, (P x).roots.Nodup) :
    Reduced (fun z => (P (straighten z).1).eval z.2) := by
  have d : Differentiable ℂ (@straighten n) := by unfold straighten; fun_prop
  have lim : Tendsto (@straighten n) (𝓝 0) (𝓝 0) := by
    simpa only [show straighten (0 : Space n × ℂ) = 0 by ext <;> simp [straighten]] using d.continuous.tendsto 0
  have du : ∀ᶠ z in 𝓝 (0 : Space n × ℂ), DifferentiableAt ℂ untilt z := by
    filter_upwards [continuous_snd.continuousAt.eventually_ne (show (0:Space n × ℂ).2 ≠ 1 from zero_ne_one)]
      with z hz
    unfold untilt
    have ne : 1-z.2 ≠ 0 := sub_ne_zero.mpr hz.symm
    fun_prop
  have back : Tendsto (@untilt n) (𝓝 0) (𝓝 0) := by
    simpa only [show untilt (0 : Space n × ℂ) = 0 by ext <;> simp [untilt]] using du.self_of_nhds.continuousAt.tendsto
  have good := continuous_snd.continuousAt.eventually_ne (show (0:Space n × ℂ).2 ≠ 1 from zero_ne_one)
  intro g dg zero
  have hol : ∀ᶠ z in 𝓝 0, DifferentiableAt ℂ (g ∘ untilt) z :=
    ((back.eventually dg).and du).mono fun z h => h.1.comp z h.2
  have vanish : ∀ᶠ z : Space n × ℂ in 𝓝 0, (P z.1).eval z.2 = 0 → (g ∘ untilt) z = 0 := by
    filter_upwards [back.eventually zero,good] with z h ne
    have nz : 1-z.2 ≠ 0 := sub_ne_zero.mpr ne.symm
    simpa [Function.comp,straighten,untilt,smul_inv_smul₀ nz] using h
  obtain ⟨q,dq,e⟩ := ReducedProduct.divide poly dense simple hol vanish
  refine ⟨q ∘ straighten,(lim.eventually dq).mono fun z h => h.comp z (d z),?_⟩
  filter_upwards [lim.eventually e,good] with z h ne
  have nz : 1-z.2 ≠ 0 := sub_ne_zero.mpr ne.symm
  simpa [Function.comp,straighten,untilt,inv_smul_smul₀ nz] using h


/-- Reduce a prepared equation by taking each connected sheet
factor once. The new degree may be smaller. -/
lemma sheetModel (hol : ∀ᶠ z in 𝓝 0, DifferentiableAt ℂ F z)
    (order : analyticOrderAt (fun w => F (0,w)) 0 = k) :
    ∃ l : ℕ, ∃ s r : ℝ, ∃ B : Set (Space n), ∃ Q : Space n → ℂ[X],
      0 < s ∧ 0 < r ∧ IsOpen B ∧ ball 0 s ⊆ closure B ∧
      WeierstrassPolynomial (ball 0 s) l Q ∧ (∀ x ∈ B, (Q x).roots.Nodup) ∧
      ∀ z ∈ ball (0:Space n) s ×ˢ ball (0:ℂ) r, (Q z.1).eval z.2 = 0 ↔ F z = 0 := by
  obtain ⟨s,r,P,v,sp,rp,poly,confined,_,e⟩ := theorem_6_2_3 hol order
  let U := ball (0:Space n) s
  let D := ball (0:ℂ) r
  have u : Chapter00.Domain U := ⟨isOpen_ball,isConnected_ball sp⟩
  have d : Chapter00.Domain D := ⟨isOpen_ball,isConnected_ball rp⟩
  let A := fun z : Space n × ℂ => (P z.1).eval z.2
  have face : ∀ x ∈ U, ∀ t ∈ frontier D, (x,t) ∉ closure (fiberZeros U D A) := by
    intro x hx t ht
    have off : A (x,t) ≠ 0 := by
      intro zero
      have inside := confined x hx t ((mem_roots (poly.2.2.1 _ hx).1.ne_zero).mpr zero)
      exact (mem_ball.mp inside).ne (mem_sphere.mp (frontier_ball_subset_sphere ht))
    have cont : ContinuousAt A (x,t) := (weier_diff poly univ).continuousOn.continuousAt
      ((u.1.prod isOpen_univ).mem_nhds ⟨hx,trivial⟩)
    exact fun mem => (mem_closure_iff_frequently.mp mem)
      ((cont.eventually_ne off).mono fun _ ne h => ne h.2)
  obtain ⟨_,_,discr⟩ := theorem_6_3_3_corrected u d isBounded_ball (weier_diff poly D) face
  obtain ⟨variety,pure⟩ := SheetMultiplicity.regularLocus u d poly
  obtain ⟨l,Q,dist,simple,cut⟩ := ReducedProduct.reduced u d isBounded_ball poly
    variety pure (fun _ h => h.2) discr
  obtain ⟨op,dense⟩ := p041_l37 u (of_joint u.1 discr.1) discr.2.1
  let g := fun z : Space n × ℂ => (Q z.1).eval z.2
  have eq (z) (hz : z ∈ U ×ˢ D) : g z = 0 ↔ F z = 0 := by
    let y := graph (fun _ : Space n => z.2) z.1
    have h : y ∈ tube U D := ⟨by simpa [y] using hz.1,hz.2⟩
    have c := (cut y h).trans (show y ∈ SheetMultiplicity.locus U D P ↔
      (P (base y)).eval (y 0) = 0 from and_iff_right h)
    rw [(e z hz).2,mul_eq_zero,or_iff_right (e z hz).1]
    simpa [g,y] using c
  exact ⟨l,s,r,_,Q,sp,rp,op,dense,dist,simple,eq⟩

/-- A reduced germ has as many distinct roots on generic fibers
as its vertical order. Compare the reduced sheet product with the
original equation in both directions. -/
lemma generic (hol : ∀ᶠ z in 𝓝 0, DifferentiableAt ℂ F z)
    (vertical : ∀ w, F (0,w) = w ^ k) (red : Reduced F) :
    ∃ s r : ℝ, ∃ B : Set (Space n), ∃ Q : Space n → ℂ[X],
      0 < s ∧ 0 < r ∧ IsOpen B ∧ ball 0 s ⊆ closure B ∧
      WeierstrassPolynomial (ball 0 s) k Q ∧ (∀ x ∈ B, (Q x).roots.Nodup) ∧
      ∀ z ∈ ball (0:Space n) s ×ˢ ball (0:ℂ) r, (Q z.1).eval z.2 = 0 ↔ F z = 0 := by
  have order : analyticOrderAt (fun w => F (0,w)) 0 = k := by
    rw [funext vertical]
    change analyticOrderAt ((id : ℂ → ℂ) ^ k) 0 = _
    rw [analyticOrderAt_pow analyticAt_id,analyticOrderAt_id,nsmul_eq_mul,mul_one]
  obtain ⟨l,s,r,B,Q,sp,rp,op,dense,dist,simple,eq⟩ := sheetModel hol order
  let U := ball (0:Space n) s
  let D := ball (0:ℂ) r
  have u : Chapter00.Domain U := ⟨isOpen_ball,isConnected_ball sp⟩
  have d : Chapter00.Domain D := ⟨isOpen_ball,isConnected_ball rp⟩
  let g := fun z : Space n × ℂ => (Q z.1).eval z.2
  have near := (u.1.prod d.1).eventually_mem
    (show (0:Space n × ℂ) ∈ U ×ˢ D from ⟨mem_ball_self sp,mem_ball_self rp⟩)
  have dg : ∀ᶠ z in 𝓝 0, DifferentiableAt ℂ g z :=
    near.mono fun _ hz => (weier_diff dist D).differentiableAt ((u.1.prod d.1).mem_nhds hz)
  have center (w) : g (0,w) = w ^ l := by simp [g,dist.2.2.2.1]
  obtain ⟨h,dh,factor⟩ := red g dg (near.mono fun z hz => (eq z hz).mpr)
  have low := central vertical center dh factor
  obtain ⟨q,dq,div⟩ := ReducedProduct.divide dist dense simple hol
    (near.mono fun z hz => (eq z hz).mp)
  have high := central center vertical dq div
  obtain rfl := le_antisymm low high
  exact ⟨s,r,_,Q,sp,rp,op,dense,dist,simple,eq⟩


lemma genericIn (inside : D ∈ 𝓝 (0 : ℂ)) (bounded : Bornology.IsBounded D)
    (hol : ∀ᶠ z in 𝓝 0, DifferentiableAt ℂ F z)
    (cont : ∀ t ∈ closure D, ContinuousAt F (0,t)) (vertical : ∀ w, F (0,w) = w ^ k)
    (red : Reduced F) :
    ∃ r : ℝ, ∃ W : Set (Space n), 0 < r ∧ IsOpen W ∧ W ⊆ ball 0 r ∧
      ball 0 r ⊆ closure W ∧ ∀ x ∈ W, (zerosAt F D x).Finite ∧ (zerosAt F D x).ncard = k := by
  classical
  obtain ⟨s,a,B,Q,sp,ap,op,dense,dist,simple,eq⟩ := generic hol vertical red
  let K := closure D \ ball (0:ℂ) a
  have comp : IsCompact K := bounded.isCompact_closure.diff isOpen_ball
  have avoid : ∀ᶠ x in 𝓝 (0:Space n), ∀ w ∈ K, F (x,w) ≠ 0 := by
    apply comp.eventually_forall_of_forall_eventually
    intro w hw
    have ne : w ≠ 0 := fun e => hw.2 (e.symm ▸ mem_ball_self ap)
    exact (cont w hw.1).eventually_ne (by rw [vertical]; exact pow_ne_zero k ne)
  obtain ⟨b,bp,sub⟩ := Metric.mem_nhds_iff.mp (inter_mem inside (ball_mem_nhds (0:ℂ) ap))
  obtain ⟨r,rp,good⟩ := Metric.mem_nhds_iff.mp (inter_mem (ball_mem_nhds (0:Space n) sp)
    (inter_mem avoid (p170_l18 dist bp)))
  refine ⟨r,ball 0 r ∩ B,rp,isOpen_ball.inter op,inter_subset_left,?_,?_⟩
  · intro x hx
    apply mem_closure_iff_frequently.mpr
    exact ((mem_closure_iff_frequently.mp (dense (good hx).1)).and_eventually
      (isOpen_ball.eventually_mem hx)).mono fun _ h => ⟨h.2,h.1⟩
  rintro x ⟨hx,reg⟩
  obtain ⟨u,off,small⟩ := good hx
  have roots : zerosAt F D x = ((Q x).roots.toFinset : Set ℂ) := by
    ext w
    rw [Finset.mem_coe,Multiset.mem_toFinset]
    constructor
    · rintro ⟨hw,h⟩
      have v : w ∈ ball (0:ℂ) a := by
        by_contra outside
        exact off w ⟨subset_closure hw,outside⟩ h
      exact (mem_roots (dist.2.2.1 x u).1.ne_zero).mpr ((eq (x,w) ⟨u,v⟩).mpr h)
    · intro hw
      have v := sub (small w hw)
      exact ⟨v.1,(eq (x,w) ⟨u,v.2⟩).mp ((mem_roots (dist.2.2.1 x u).1.ne_zero).mp hw)⟩
  rw [roots,ncard_coe_finset,Multiset.toFinset_card_of_nodup (simple x reg),
    ← (IsAlgClosed.splits _).natDegree_eq_card_roots]
  exact ⟨Finset.finite_toSet _,(dist.2.2.1 x u).2⟩

end TiltedLines
open TiltedLines

/-- Straightening the family of lines preserves reducedness near
the origin. Compactness excludes extra intersections elsewhere in
the original bounded disc. -/
theorem exercise_6_6_7_a {n k : ℕ} {U B : Set (Space n)} {D : Set ℂ}
    {P : Space n → ℂ[X]} (poly : WeierstrassPolynomial U k P)
    (dense : U ⊆ closure B) (simple : ∀ x ∈ B, (P x).roots.Nodup)
    (inside : D ∈ 𝓝 (0 : ℂ)) (bounded : Bornology.IsBounded D) :
    ∃ r : ℝ, ∃ W : Set (Space n), 0 < r ∧ IsOpen W ∧ W ⊆ ball 0 r ∧
      ball 0 r ⊆ closure W ∧ ∀ x ∈ W,
        let Z := {w ∈ D | (P ((1-w) • x)).eval w = 0}
        Z.Finite ∧ Z.ncard = k := by
  let F := fun z : Space n × ℂ => (P (straighten z).1).eval z.2
  have d : Differentiable ℂ (@straighten n) := by unfold straighten; fun_prop
  have localDiff (z : Space n × ℂ) (h : (straighten z).1 ∈ U) : DifferentiableAt ℂ F z :=
    ((weier_diff poly univ).differentiableAt
      ((poly.1.prod isOpen_univ).mem_nhds ⟨h,trivial⟩)).comp z (d z)
  have center (t : ℂ) : (straighten ((0:Space n),t)).1 ∈ U := by simpa [straighten] using poly.2.1
  have hol : ∀ᶠ z in 𝓝 0, DifferentiableAt ℂ F z :=
    ((d.continuous.fst.continuousAt).eventually (poly.1.eventually_mem (center 0))).mono localDiff
  exact genericIn (k := k) inside bounded hol (fun t _ => (localDiff _ (center t)).continuousAt)
    (fun w => by simp [F,straighten,poly.2.2.2.1]) (reduced_tilt poly dense simple)
abbrev GenericTiltedLines := @exercise_6_6_7_a


end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
