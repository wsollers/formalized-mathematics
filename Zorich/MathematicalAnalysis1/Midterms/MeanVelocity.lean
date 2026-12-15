import Zorich.MathematicalAnalysis1.Chapter05.Mean
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.HahnBanach

namespace Zorich.MathematicalAnalysis1.Midterms
noncomputable section
open Set Filter Topology Real
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ}

-- 568:4-9 A smooth revolution refutes the vector identity; every constant velocity satisfies it.
theorem midterm_2_13_a :
    let r := fun t => (cos t,sin t)
    ContDiff ℝ 1 r ∧ ¬ (∃ t ∈ Icc 0 (2*π), r (2*π)-r 0 = (2*π-0) • deriv r t) ∧
    ∀ v : E, ∀ s t u : ℝ, t • v-s • v = (t-s) • deriv (fun x : ℝ => x • v) u := by
  intro r
  refine ⟨by unfold r; fun_prop,?_,fun v s t u => ?_⟩
  · rintro ⟨x,_,h⟩
    obtain ⟨p,q,k⟩ := Chapter05.p235_l31 x
    unfold r at h
    rw [p,sub_self,q.deriv] at h
    have z := (smul_eq_zero.mp h.symm).resolve_left (by linarith [pi_pos])
    change (-sin x,cos x) = (0,0) at z
    rw [Prod.mk.injEq] at z
    rw [z.1,z.2] at k; norm_num at k
  rw [((hasDerivAt_id' u).smul_const v).deriv,one_smul,sub_smul]
abbrev RevolutionVersusTranslation := @midterm_2_13_a

-- Proper separation in the span is needed for velocities that are not continuous.
private lemma support [FiniteDimensional ℝ E] {S : Set E} (hs : Convex ℝ S) (ne : S.Nonempty)
    (h : (0:E) ∉ S) :
    ∃ L : E →L[ℝ] ℝ, (∀ x ∈ S, L x ≤ 0) ∧ ∃ x ∈ S, L x < 0 := by
  by_cases c : (0:E) ∈ closure S
  · let V := Submodule.span ℝ S
    let A := (V.subtype) ⁻¹' S
    have p : Convex ℝ A := hs.linear_preimage V.subtype
    have q : (0:V) ∈ closure A := by
      rw [closure_subtype]
      exact closure_mono (show S ⊆ ((↑) : V → E) '' A from fun x hx =>
        ⟨⟨x,Submodule.subset_span hx⟩,hx,rfl⟩) c
    have z : (0:V) ∈ affineSpan ℝ A := closure_minimal (subset_affineSpan ℝ A)
      (affineSpan ℝ A).closed_of_finiteDimensional q
    have full : affineSpan ℝ A = ⊤ := by
      apply top_unique
      have e := affineSpan_insert_zero (k := ℝ) A
      rw [show Submodule.span ℝ A = ⊤ from Submodule.span_span_coe_preimage] at e
      intro x _
      have l : affineSpan ℝ (insert 0 A) ≤ affineSpan ℝ A :=
        affineSpan_le.mpr (insert_subset z (subset_affineSpan ℝ A))
      apply l
      change x ∈ (affineSpan ℝ (insert 0 A) : Set V)
      rw [e]; trivial
    obtain ⟨f,n,g⟩ := geometric_hahn_banach_of_nonempty_interior_point p
      (x := (0:V)) (fun t => h (show (0:V) ∈ A from interior_subset t))
      (p.interior_nonempty_iff_affineSpan_eq_top.mpr full)
    obtain ⟨L,k,_⟩ := exists_extension_norm_eq V f
    have b (x) (hx : x ∈ S) : L x ≤ 0 := by
      let v : V := ⟨x,Submodule.subset_span hx⟩
      simpa [← k v,v] using g v hx
    refine ⟨L,b,?_⟩
    by_contra! r
    apply n
    ext v
    rw [← k]
    exact show L v = 0 from Submodule.span_induction
      (p := fun x _ => L x = 0) (fun x hx => le_antisymm (b x hx) (r x hx))
      (map_zero L) (fun x y _ _ u v => by rw [map_add,u,v,zero_add])
      (fun a x _ u => by rw [map_smul,u,smul_zero]) v.property
  obtain ⟨L,u,g,k⟩ := geometric_hahn_banach_closed_point hs.closure isClosed_closure c
  rw [map_zero] at k
  have l (x) (hx : x ∈ S) := (g x (subset_closure hx)).trans k
  obtain ⟨x,hx⟩ := ne
  exact ⟨L,fun x hx => (l x hx).le,x,hx,l _ hx⟩

-- 568:10-11 Subtract the chord velocity. Every supporting projection would have equal ends and one sign of derivative.
theorem midterm_2_13_b [FiniteDimensional ℝ E] (r v : ℝ → E) (hab : a ≤ b)
    (c : ContinuousOn r (Icc a b)) (d : ∀ t ∈ Ioo a b, HasDerivAt r (v t) t) :
    ∃ w ∈ convexHull ℝ (v '' Icc a b), r b-r a = (b-a) • w := by
  rcases hab.eq_or_lt with rfl|l
  · exact ⟨v a,subset_convexHull _ _ ⟨a,by simp,rfl⟩,by simp⟩
  let w := (b-a)⁻¹ • (r b-r a)
  have e : (b-a) • w = r b-r a := smul_inv_smul₀ (sub_ne_zero.mpr l.ne') _
  let u := fun t => v t-w
  let C := convexHull ℝ (u '' Ioo a b)
  have hc : (0:E) ∈ C := by
    by_contra h
    have ne : C.Nonempty := ((nonempty_Ioo.mpr l).image u).mono (subset_convexHull ℝ _)
    obtain ⟨L,k,y,hy,m⟩ := support (convex_convexHull ℝ _) ne h
    let F := fun t => L (r t-t • w)
    have p (t) (ht : t ∈ Ioo a b) : HasDerivAt F (L (u t)) t := by
      simpa [F,u,Function.comp_def] using L.hasFDerivAt.comp_hasDerivAt t
        ((d t ht).sub ((hasDerivAt_id' t).smul_const w))
    have M : AntitoneOn F (Icc a b) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (L.continuous.comp_continuousOn (c.sub (continuousOn_id.smul continuousOn_const)))
      · rw [interior_Icc]; exact fun t ht => (p t ht).differentiableAt.differentiableWithinAt
      rw [interior_Icc]; intro t ht; change deriv F t ≤ 0; rw [(p t ht).deriv]
      exact k _ (subset_convexHull ℝ _ ⟨t,ht,rfl⟩)
    have ends : F a = F b := by
      unfold F; congr 1
      rw [sub_smul] at e
      rw [← sub_eq_zero,show r a-a • w-(r b-b • w) = (b • w-a • w)-(r b-r a) by abel,e,sub_self]
    have z : u '' Ioo a b ⊆ (L.ker : Set E) := by
      rintro _ ⟨t,ht,rfl⟩
      have bnd : F =ᶠ[𝓝 t] fun _ => F a := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
        exact le_antisymm (M (left_mem_Icc.mpr l.le) (Ioo_subset_Icc_self hx) hx.1.le)
          (ends.le.trans (M (Ioo_subset_Icc_self hx) (right_mem_Icc.mpr l.le) hx.2.le))
      exact (p t ht).unique ((hasDerivAt_const t (F a)).congr_of_eventuallyEq bnd)
    exact m.ne (show L y = 0 from convexHull_min z L.ker.convex hy)
  have p : C ⊆ {x | x+w ∈ convexHull ℝ (v '' Icc a b)} := by
    refine convexHull_min ?_ ?_
    · rintro _ ⟨t,ht,rfl⟩
      simpa [u] using subset_convexHull ℝ (v '' Icc a b) (mem_image_of_mem v (Ioo_subset_Icc_self ht))
    intro x hx y hy α β ha hb s
    change α • x+β • y+w ∈ convexHull ℝ (v '' Icc a b)
    have t := convex_convexHull ℝ (v '' Icc a b) hx hy ha hb s
    rw [smul_add,smul_add,add_add_add_comm,← add_smul,s,one_smul] at t
    exact t
  exact ⟨w,by simpa using p hc,e.symm⟩
abbrev ExactConvexMeanVelocity := @midterm_2_13_b

-- 568:12-15 Straight-line displacement cannot exceed peak speed times elapsed time.
theorem midterm_2_13_c (r v : ℝ → E) (hab : a ≤ b) (c : ContinuousOn r (Icc a b))
    (d : ∀ t ∈ Ioo a b, HasDerivAt r (v t) t) (cv : ContinuousOn v (Icc a b)) :
    ‖r b-r a‖ ≤ sSup ((fun t => ‖v t‖) '' Icc a b)*|b-a| := by
  rcases hab.eq_or_lt with rfl|l
  · simp
  rw [abs_of_pos (sub_pos.mpr l)]
  apply Chapter05.p236_l09 l c (fun t ht => (d t ht).differentiableAt.differentiableWithinAt)
  intro t ht
  rw [(d t ht).deriv]
  exact le_csSup (isCompact_Icc.image_of_continuousOn cv.norm).bddAbove
    ⟨t,Ioo_subset_Icc_self ht,rfl⟩
abbrev PeakSpeedBound := @midterm_2_13_c

end
end Zorich.MathematicalAnalysis1.Midterms
