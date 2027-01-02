import Kinsey.TopologyOfSurfaces.Chapter11.SectorRule

namespace Kinsey.TopologyOfSurfaces.Chapter11.Phase
open Set Filter
open scoped Topology Real
noncomputable section

lemma corner_iff (p : Quadrant) : p = corner ↔ p.val = 0 := Subtype.ext_iff

lemma drift_ne (s : Sector) (t : ℝ) {p : Quadrant} (h : p ≠ corner) : drift s t p ≠ corner :=
  fun e => run_ne s t (fun q => h ((corner_iff p).mpr q)) ((corner_iff _).mp e)

/-- No drawn line returns to a point it has left. -/
lemma drift_moves (s : Sector) {t : ℝ} (ht : t ≠ 0) {p : Quadrant} (h : p ≠ corner) :
    drift s t p ≠ p := by
  intro e
  obtain ⟨f,κ,hκ,-,pos,grow⟩ := run_meter s (fun q => h ((corner_iff p).mpr q)) p.2
  have g := grow t p
  rw [show run s t p = p from congrArg Subtype.val e] at g
  have o : Real.exp (κ*t) = 1 := by
    apply mul_right_cancel₀ pos.ne'; rw [one_mul]; exact g.symm
  rw [Real.exp_eq_one_iff] at o
  rcases hκ with rfl|rfl <;> exact ht (by linarith)

/-- Nearby drawn lines leave and do not come back after a fixed time. -/
lemma drift_wanders (s : Sector) {p : Quadrant} (h : p ≠ corner) :
    ∀ᶠ q : Quadrant × Quadrant in 𝓝 p ×ˢ 𝓝 p, ∀ t, 4 ≤ t → drift s t q.1 ≠ q.2 := by
  obtain ⟨f,κ,hκ,cf,pos,grow⟩ := run_meter s (fun q => h ((corner_iff p).mpr q)) p.2
  have c : Tendsto (fun q : Quadrant => f q) (𝓝 p) (𝓝 (f p)) :=
    ContinuousAt.comp (g := f) (f := Subtype.val) cf continuous_subtype_val.continuousAt
  have n : ∀ᶠ q : Quadrant in 𝓝 p, f p/2 < f q ∧ f q < 2*f p :=
    (c.eventually_const_lt (by linarith)).and (c.eventually_lt_const (by linarith))
  filter_upwards [n.prod_mk n] with q hq t ht e
  have g := grow t q.1
  rw [show run s t q.1 = q.2 from congrArg Subtype.val e] at g
  obtain ⟨⟨a1,a2⟩,b1,b2⟩ := hq
  have big := Real.add_one_le_exp t
  rcases hκ with rfl|rfl
  · rw [one_mul] at g; nlinarith
  · have i : Real.exp t*f q.2 = f q.1 := by
      rw [g,← mul_assoc,← Real.exp_add]; simp
    nlinarith

private lemma keeps {f : ℝ → ℝ} (hf : Continuous f) (h : ∀ t, 0 ≤ t → f t ≠ 0) {T : ℝ}
    (hT : 0 ≤ T) (p : 0 < f T) {t : ℝ} (ht : 0 ≤ t) : 0 < f t := by
  by_contra! n
  obtain ⟨u,hu,e⟩ := isPreconnected_Ici.intermediate_value (s := Ici (0:ℝ)) ht hT hf.continuousOn
    ⟨n,p.le⟩
  exact h u hu e

/-- The arc of radius `r` read in the quadrant. -/
lemma arc_points {x : ℂ} {α β r : ℝ} {N : Set ℂ} (hab : α < β) (hr : 0 < r)
    (hN : Metric.closedBall x r ⊆ N) (e : Quadrant ≃ₜ ↥(wedge x α β ∩ N))
    (e0 : (e corner).val = x) : ∃ P : ℝ → Quadrant, Continuous P ∧ (∀ φ, P φ ≠ corner) ∧
      ∀ φ ∈ Icc α β, (e (P φ)).val = x+r*Complex.exp (φ*Complex.I) := by
  let Q : Icc α β → Quadrant := fun φ => e.symm
    ⟨x+r*Complex.exp (φ.val*Complex.I),(wedge_closedBall x hr φ).1,hN (wedge_closedBall x hr φ).2⟩
  have cQ : Continuous Q := e.symm.continuous.comp (by fun_prop)
  have eQ (φ) : (e (Q φ)).val = x+r*Complex.exp (φ.val*Complex.I) := by simp [Q]
  refine ⟨fun φ => Q (projIcc α β hab.le φ),cQ.comp continuous_projIcc,fun φ q => ?_,
    fun φ h => by rw [eQ,projIcc_of_mem _ h]⟩
  have := eQ (projIcc α β hab.le φ)
  rw [show Q (projIcc α β hab.le φ) = corner from q,e0] at this
  have n := polar_norm x hr.le (projIcc α β hab.le φ).val
  rw [← this,sub_self,norm_zero] at n
  exact hr.ne n

lemma drift_cont (s : Sector) {P : ℝ → Quadrant} (cP : Continuous P) (nP : ∀ φ, P φ ≠ corner) :
    Continuous fun p : ℝ × ℝ => drift s p.1 (P p.2) := by
  refine Continuous.subtype_mk (ContinuousOn.comp_continuous (f := fun p : ℝ × ℝ =>
    (p.1,(P p.2).val)) (run_cont s) ?_ fun p q => nP _ ((corner_iff _).mpr q)) _
  exact continuous_fst.prodMk (continuous_subtype_val.comp (cP.comp continuous_snd))

/-- Motion of the points of an arc, in logarithmic coordinates. -/
def logMotion {x : ℂ} {α β : ℝ} {N : Set ℂ} (s : Sector) (e : Quadrant ≃ₜ ↥(wedge x α β ∩ N))
    (P : ℝ → Quadrant) (p : ℝ × ℝ) : ℂ := turned x ((α+β)/2) (e (drift s p.1 (P p.2))).val

section Chords
variable {s : Sector} {x : ℂ} {α β r : ℝ} {N : Set ℂ} (hab : α < β)
    (hβ : β < α+2*π) (hr : 0 < r) (hN : Metric.closedBall x r ⊆ N)
    (e : Quadrant ≃ₜ ↥(wedge x α β ∩ N)) (e0 : (e corner).val = x)
    {P : ℝ → Quadrant} (cP : Continuous P) (nP : ∀ φ, P φ ≠ corner)
include e0 in
lemma moved_ne {p : Quadrant} (h : p ≠ corner) : (e p).val ≠ x := fun q =>
  h (e.injective (Subtype.ext (q.trans e0.symm)))

include hβ e0 nP

lemma logMotion_exp (p) : Complex.exp (logMotion s e P p) = (e (drift s p.1 (P p.2))).val-x :=
  turned_exp hβ (e _).2.1 (moved_ne e e0 (drift_ne s _ (nP _)))

lemma logMotion_ne (t φ : ℝ) (ht : 0 < t) : logMotion s e P (t,φ) ≠ logMotion s e P (0,φ) := by
  intro h
  have := congrArg Complex.exp h
  rw [logMotion_exp hβ e e0 nP,logMotion_exp hβ e e0 nP] at this
  have k := e.injective (Subtype.ext (sub_left_injective this))
  exact drift_moves s ht.ne' (nP φ) (k.trans (Subtype.ext (run_zero s _)))

include cP
lemma logMotion_cont : Continuous (logMotion s e P) := continuous_iff_continuousAt.mpr fun _ =>
  ContinuousAt.comp (f := fun p : ℝ × ℝ => (e (drift s p.1 (P p.2))).val)
    (turned_cont hβ (e _).2.1 (moved_ne e e0 (drift_ne s _ (nP _))))
    (continuous_subtype_val.comp (e.continuous.comp (drift_cont s cP nP))).continuousAt

include hab hr hN
/-- Turning of the chords from the points of an arc to later points of their lines. The
chords are read in logarithmic coordinates, and `D` may continue them to short times. -/
theorem chord_turn (eP : ∀ φ ∈ Icc α β, (e (P φ)).val = x+r*Complex.exp (φ*Complex.I))
    (eα : ∀ p, p.val.im = 0 ↔ (e p).val ∈ ray x α)
    (eβ : ∀ p, p.val.re = 0 ↔ (e p).val ∈ ray x β)
    {D : ℝ × ℝ → ℂ} (cD : Continuous D) (nD : ∀ p, D p ≠ 0) {t₀ : ℝ} (h₀ : 0 ≤ t₀)
    (eqD : ∀ t φ, 0 < t → t₀ ≤ t →
      D (t,φ) = heading (logMotion s e P (t,φ)-logMotion s e P (0,φ)))
    (flat : ∀ t φ, t ≤ t₀ → 0 ≤ t → D (t,φ) = D (t₀,φ))
    {l : ℝ → ℂ} (cl : ContinuousOn l (Icc α β))
    (hl : ∀ φ ∈ Icc α β, ∃ ρ : ℝ, 0 < ρ ∧ Complex.exp (l φ) = ρ*D (0,φ)) :
    (l β).im - (l α).im = excess s := by
  have ex {p : Quadrant} (h : p ≠ corner) : (e p).val ≠ x := moved_ne e e0 h
  have ew (p) : (e p).val ∈ wedge x α β := (e p).2.1
  let μ := (α+β)/2
  let G : ℝ × ℝ → Quadrant := fun p => drift s p.1 (P p.2)
  have nG (p) : G p ≠ corner := drift_ne s _ (nP _)
  have G0 (φ) : G (0,φ) = P φ := Subtype.ext (run_zero s _)
  let F : ℝ × ℝ → ℂ := logMotion s e P
  have neF (t φ) (ht : 0 < t) : F (t,φ) ≠ F (0,φ) := logMotion_ne hβ e e0 nP t φ ht
  have reF (p) : (F p).re = Real.log ‖(e (G p)).val-x‖ := turned_re hβ (ew _) (ex (nG p))
  have re0 {φ} (h : φ ∈ Icc α β) : (F (0,φ)).re = Real.log r := by
    rw [reF,G0,eP φ h,polar_norm x hr.le]
  have im0 {φ} (h : φ ∈ Icc α β) : (F (0,φ)).im = φ := by
    refine turned_ray hβ h ⟨r,hr.le,?_⟩ (ex (nG _))
    exact (congrArg (fun p => (e p).val) (G0 φ)).trans (eP φ h)
  have reD {t φ} (h : φ ∈ Icc α β) (ht : 0 < t) (ht' : t₀ ≤ t) : (D (t,φ)).re =
      (Real.log ‖(e (G (t,φ))).val-x‖-Real.log r)/‖F (t,φ)-F (0,φ)‖ := by
    rw [eqD t φ ht ht',heading_re,Complex.sub_re]
    change ((F (t,φ)).re-(F (0,φ)).re)/_ = _
    rw [reF,re0 h]
  have imD {t φ} (ht : 0 < t) (ht' : t₀ ≤ t) : (D (t,φ)).im =
      ((F (t,φ)).im-(F (0,φ)).im)/‖F (t,φ)-F (0,φ)‖ := by
    rw [eqD t φ ht ht',heading_im,Complex.sub_im]
  have den {t φ} (ht : 0 < t) : 0 < ‖F (t,φ)-F (0,φ)‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (neF t φ ht))
  -- a power of comparison between the quadrant and the disc
  obtain ⟨ε,hε,fate⟩ : ∃ ε, 0 < ε ∧ ∀ a, (a = 0 ∨ a = π) → ∀ p, p ≠ corner →
      Fate a ε p.val → 0 < Real.cos a*(Real.log ‖(e p).val-x‖-Real.log r) := by
    have ce : Tendsto (fun p => ‖(e p).val-x‖) (𝓝 corner) (𝓝 0) := by
      have := ((continuous_subtype_val.comp e.continuous).sub (continuous_const (y := x))).norm.tendsto corner
      simpa [e0] using this
    obtain ⟨δ,hδ,small⟩ := Metric.eventually_nhds_iff.mp (ce.eventually_lt_const hr)
    have K : IsCompact {q : ↥(wedge x α β ∩ N) | q.val ∈ Metric.closedBall x r} := by
      rw [Subtype.isCompact_iff]
      convert wedge_closed x α β r using 1
      ext z
      constructor
      · rintro ⟨q,hq,rfl⟩; exact ⟨q.2.1,hq⟩
      · rintro ⟨a,b⟩; exact ⟨⟨z,a,hN b⟩,b,rfl⟩
    obtain ⟨M,hM⟩ := (K.image (continuous_subtype_val.comp e.symm.continuous)).isBounded.exists_norm_le
    have m1 : 0 < |M|+1 := by positivity
    refine ⟨min δ (|M|+1)⁻¹,lt_min hδ (inv_pos.mpr m1),?_⟩
    rintro a (rfl|rfl) p hp ⟨f1,f2⟩
    · have big := f2 rfl
      have i : |M|+1 ≤ (min δ (|M|+1)⁻¹)⁻¹ := by
        rw [le_inv_comm₀ m1 (lt_min hδ (inv_pos.mpr m1))]; exact min_le_right _ _
      rw [Real.cos_zero,one_mul,sub_pos]
      refine Real.log_lt_log hr ?_
      by_contra! n
      have := hM p.val ⟨e p,by rwa [mem_setOf,Metric.mem_closedBall,dist_eq_norm],by simp⟩
      linarith [le_abs_self M]
    · have := f1 rfl
      have h : ‖(e p).val-x‖ < r := small (by
        rw [Subtype.dist_eq,dist_eq_norm]
        simpa [corner] using this.trans_le (min_le_left _ _))
      rw [Real.cos_pi]
      linarith [Real.log_lt_log (norm_pos_iff.mpr (sub_ne_zero.mpr (ex hp))) h]
  have side {γ} (hγ : γ ∈ Icc α β) (h : ∀ t, (e (G (t,γ))).val ∈ ray x γ) (t : ℝ) (ht : 0 ≤ t) :
      (D (t,γ)).im = 0 := by
    have c : IsClosed {t : ℝ | (D (t,γ)).im = 0} :=
      isClosed_eq (Complex.continuous_im.comp (cD.comp (by fun_prop))) continuous_const
    have sub : Ioi t₀ ⊆ {t : ℝ | (D (t,γ)).im = 0} := fun t ht => by
      have i : (F (t,γ)).im = γ := turned_ray hβ hγ (h t) (ex (nG _))
      rw [mem_setOf,imD (h₀.trans_lt ht) (le_of_lt ht),i,im0 hγ,sub_self,zero_div]
    have := closure_minimal sub c
    rw [closure_Ioi] at this
    rcases le_total t t₀ with k|k
    · rw [flat t γ k ht]; exact this (mem_Ici.mpr le_rfl)
    · exact this k
  have mα : α ∈ Icc α β := ⟨le_rfl,hab.le⟩
  have mβ : β ∈ Icc α β := ⟨hab.le,le_rfl⟩
  have Pα : (P α).val.im = 0 := by
    rw [eα,eP _ mα]; exact ⟨r,hr.le,rfl⟩
  have Pβ : (P β).val.re = 0 := by
    rw [eβ,eP _ mβ]; exact ⟨r,hr.le,rfl⟩
  have vn (φ) : (P φ).val ≠ 0 := fun q => nP φ ((corner_iff _).mpr q)
  have bot := side mα fun t => (eα _).mp ((run_im s t (vn _)).mpr Pα)
  have top := side mβ fun t => (eβ _).mp ((run_re s t (vn _)).mpr Pβ)
  have sign {a t φ} (m : φ ∈ Icc α β) (ht : t₀ < t) (h : 0 < Real.cos a*(Real.log ‖(e (G (t,φ))).val-x‖-Real.log r)) :
      0 < Real.cos a*(D (t,φ)).re := by
    rw [reD m (h₀.trans_lt ht) ht.le,← mul_div_assoc]; exact div_pos h (den (h₀.trans_lt ht))
  have key := turn_count cD nD hab (edgeAngle_two s) (restAngle_two s) (fun t ht => ⟨bot t ht,by
      obtain ⟨T,hT,f⟩ := edge_run s (vn α) Pα hε t₀
      refine keeps (f := fun t => Real.cos (edgeAngle s)*(D (t,α)).re)
        (continuous_const.mul (Complex.continuous_re.comp (cD.comp (by fun_prop)))) (fun t ht => ?_)
        (h₀.trans hT.le) (sign mα hT (fate _ (edgeAngle_two s) _ (nG (T,α)) f)) ht
      refine mul_ne_zero ?_ fun q => nD (t,α) (Complex.ext q (bot t ht))
      rcases edgeAngle_two s with q|q <;> rw [q] <;> simp⟩) top
    (fun φ h1 h2 => by
      obtain ⟨T,hT,f⟩ := rest_run s (A := (fun ψ => (P ψ).val) '' Icc φ β)
        (isCompact_Icc.image (continuous_subtype_val.comp cP)) (by
          rintro _ ⟨ψ,hψ,rfl⟩
          refine (P _).2.2.lt_of_ne fun q => ?_
          have m : ψ ∈ Icc α β := ⟨h1.le.trans hψ.1,hψ.2⟩
          have i := turned_ray hβ mα ((eα _).mp q.symm) (ex (nP _))
          have j := im0 m
          change (turned x μ (e (G (0,ψ))).val).im = ψ at j
          rw [G0] at j
          linarith [hψ.1]) hε t₀
      exact ⟨T,h₀.trans hT.le,fun ψ hψ => sign ⟨h1.le.trans hψ.1,hψ.2⟩ hT (fate _ (restAngle_two s) _ (nG (T,ψ))
        (f _ ⟨ψ,hψ,rfl⟩))⟩)
    (by
      have n := drift_wanders s (nP α)
      obtain ⟨U,hU,V,hV,sub⟩ := Filter.eventually_prod_iff.mp n
      have cα : Tendsto (fun φ => P φ) (𝓝 α) (𝓝 (P α)) :=
        cP.tendsto α
      obtain ⟨δ,hδ,near⟩ := Metric.eventually_nhds_iff.mp ((cα.eventually hU).and (cα.eventually hV))
      refine ⟨max 4 t₀,le_max_of_le_left (by norm_num),min (α+δ) β,lt_min (by linarith) hab,fun φ h1 h2 t ht ⟨q1,q2⟩ => ?_⟩
      have t4 := (le_max_left _ _).trans ht
      have tt := (le_max_right _ _).trans ht
      have t0 : 0 < t := by linarith
      have mφ : φ ∈ Icc α β := ⟨h1.le,(h2.trans_le (min_le_right _ _)).le⟩
      have hφ := h2.trans_le (min_le_left _ _)
      rw [reD mφ t0 tt,div_eq_zero_iff,or_iff_left (den t0).ne'] at q1
      rw [imD t0 tt,div_neg_iff] at q2
      have q2 : (F (t,φ)).im < φ := by
        rw [im0 mφ] at q2
        rcases q2 with q|q
        · exact absurd q.2 (den t0).not_gt
        · linarith [q.1]
      have nr : ‖(e (G (t,φ))).val-x‖ = r :=
        Real.log_injOn_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (ex (nG _)))) hr (by linarith)
      obtain ⟨m,pol⟩ := turned_mem hβ (ew (G (t,φ))) (ex (nG _))
      rw [nr] at pol
      change (F (t,φ)).im ∈ _ at m
      have same : G (t,φ) = P ((F (t,φ)).im) := e.injective (Subtype.ext (by
        rw [eP _ m]; exact pol))
      refine sub (near (y := φ) ?_).1 (near (y := (F (t,φ)).im) ?_).2 t t4 same
      · rw [Real.dist_eq,abs_of_pos (by linarith)]; linarith
      · rw [Real.dist_eq,abs_of_nonneg (by linarith [m.1])]; linarith)
    cl hl
  rw [angle_excess] at key
  exact key

end Chords

/-- The direction of `v` along an arc around `x`, across one drawn pattern whose lines are
followed in their own direction. -/
theorem sector_turn {s : Sector} {v : ℂ → ℂ} {x : ℂ} {α β r : ℝ} {N : Set ℂ} (hab : α < β)
    (hβ : β < α+2*π) (hr : 0 < r) (hN : Metric.closedBall x r ⊆ N) (oN : IsOpen N)
    (cv : ContinuousOn v N) (nv : ∀ z ∈ N, z ≠ x → v z ≠ 0)
    (e : Quadrant ≃ₜ ↥(wedge x α β ∩ N)) (e0 : (e corner).val = x)
    (eα : ∀ p, p.val.im = 0 ↔ (e p).val ∈ ray x α)
    (eβ : ∀ p, p.val.re = 0 ↔ (e p).val ∈ ray x β)
    (al : ∀ p, p ≠ corner → Along v fun t => (e (drift s t p)).val)
    {l : ℝ → ℂ} (cl : ContinuousOn l (Icc α β))
    (hl : ∀ φ ∈ Icc α β, Complex.exp (l φ) = v (x+r*Complex.exp (φ*Complex.I))) :
    (l β).im - (l α).im = β - α + excess s := by
  have ex {p : Quadrant} (h : p ≠ corner) : (e p).val ≠ x := fun q =>
    h (e.injective (Subtype.ext (q.trans e0.symm)))
  have ew (p) : (e p).val ∈ wedge x α β := (e p).2.1
  let w := logField v x
  obtain ⟨P,cP,nP,eP⟩ := arc_points hab hr hN e e0
  let G : ℝ × ℝ → Quadrant := fun p => drift s p.1 (P p.2)
  have nG (p) : G p ≠ corner := drift_ne s _ (nP _)
  let F : ℝ × ℝ → ℂ := logMotion s e P
  have cF : Continuous F := logMotion_cont hβ e e0 cP nP
  have expF (p) : Complex.exp (F p) = (e (G p)).val-x := logMotion_exp hβ e e0 nP p
  have wF (p) : w (F p) = v (e (G p)).val/((e (G p)).val-x) :=
    logField_turned hβ v (ew _) (ex (nG p))
  have cw (p) : ContinuousAt w (F p) := by
    have i : ContinuousAt (fun ζ : ℂ => x+Complex.exp ζ) (F p) := by fun_prop
    have h : ContinuousAt v (x+Complex.exp (F p)) := by
      rw [expF,add_sub_cancel]
      exact cv.continuousAt (oN.mem_nhds (e (G p)).2.2)
    exact (ContinuousAt.comp (f := fun ζ : ℂ => x+Complex.exp ζ) h i).div (by fun_prop)
      (Complex.exp_ne_zero _)
  have nw (φ) : w (F (0,φ)) ≠ 0 := by
    rw [wF]
    exact div_ne_zero (nv _ (e _).2.2 (ex (nG _))) (sub_ne_zero.mpr (ex (nG _)))
  have alF (φ) : Along w fun t => F (t,φ) :=
    along_log hβ (al _ (nP φ)) (fun _ => ew _) fun t => ex (nG (t,φ))
  have neF (t φ) (ht : 0 < t) : F (t,φ) ≠ F (0,φ) := logMotion_ne hβ e e0 nP t φ ht
  let D := secant F w
  have cD : Continuous D := secant_cont cF cw nw alF neF
  have nD (p) : D p ≠ 0 := by
    by_cases h : 0 < p.1
    · simp only [D,secant,if_pos h]
      exact heading_ne (sub_ne_zero.mpr (neF p.1 p.2 h))
    · simp only [D,secant,if_neg h]
      exact heading_ne (nw _)
  have key := chord_turn hab hβ hr hN e e0 cP nP eP eα eβ cD nD le_rfl
    (fun t φ ht _ => by simp only [D,secant,if_pos ht]; rfl)
    (fun t φ a b => by rw [le_antisymm a b])
    (l := fun φ => l φ-φ*Complex.I) (cl.sub (by fun_prop)) (fun φ hφ => by
      refine ⟨r*‖w (F (0,φ))‖,mul_pos hr (norm_pos_iff.mpr (nw φ)),?_⟩
      have d : D (0,φ) = heading (w (F (0,φ))) := by simp [D,secant]
      have nn : ((‖w (F (0,φ))‖ : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (nw φ))
      have g : G (0,φ) = P φ := Subtype.ext (run_zero s _)
      rw [d,heading,Complex.ofReal_mul,mul_assoc,mul_div_cancel₀ _ nn,wF,g,eP φ hφ,
        Complex.exp_sub,hl φ hφ,add_sub_cancel_left]
      have : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
      have := Complex.exp_ne_zero (φ*Complex.I)
      field_simp)
  simp at key
  linarith

end
end Kinsey.TopologyOfSurfaces.Chapter11.Phase
