import Kinsey.TopologyOfSurfaces.Chapter10.Jordan

/-!
An addition to Theorem 10.14, which the book does not state: an embedded circle
is the whole boundary of each of its two sides. If a side missed a point of the
curve, its boundary would lie in an arc, and an arc does not separate the plane.
-/
namespace Kinsey.TopologyOfSurfaces.Chapter10
open Set Metric Bornology Complex Topology PlaneLogs
noncomputable section

/-- The complement of an injective image of a closed interval is connected. -/
theorem arc_complement {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℂ} (hg : Continuous g)
    (hi : InjOn g (Icc a b)) : IsPreconnected (g '' Icc a b)ᶜ := by
  have cK : IsCompact (g '' Icc a b) := isCompact_Icc.image hg
  let j : Icc a b → ℂ := fun t => g t
  have hj : Continuous j := hg.comp continuous_subtype_val
  let e : Icc a b ≃ₜ range j :=
    (hj.isClosedEmbedding (fun x y h => Subtype.ext (hi x.2 y.2 h))).isEmbedding.toHomeomorph
  have hr : g '' Icc a b = range j := by rw [image_eq_range]
  obtain ⟨x,hx,ux,only⟩ := one_unbounded cK
  have free (p) (hp : p ∈ (g '' Icc a b)ᶜ) :
      ¬ IsBounded (connectedComponentIn (g '' Icc a b)ᶜ p) := by
    intro bp
    have hq : x ∉ connectedComponentIn (g '' Icc a b)ᶜ p := fun h =>
      ux (connectedComponentIn_eq h ▸ bp)
    refine one_ne_zero (independent cK.isClosed hp hx bp hq (m := 1) (n := 0) ?_)
    obtain ⟨L,hL⟩ := Chapter01.lift_log (X := ℝ) 0 (fun t => g (projIcc a b hab t)-p)
      ((hg.comp (continuous_subtype_val.comp continuous_projIcc)).sub continuous_const)
      (fun t h => hp ⟨_,(projIcc a b hab t).2,sub_eq_zero.mp h⟩)
    let back : C(↥(g '' Icc a b),ℝ) :=
      ⟨fun z => (e.symm ⟨z.1,hr ▸ z.2⟩ : Icc a b),
        continuous_subtype_val.comp (e.symm.continuous.comp (continuous_subtype_val.subtype_mk _))⟩
    refine ⟨L.comp back,fun z => ?_⟩
    have ev : g (e.symm ⟨z.1,hr ▸ z.2⟩ : Icc a b) = z :=
      congrArg Subtype.val (e.apply_symm_apply ⟨z.1,hr ▸ z.2⟩)
    change exp (L (e.symm ⟨z.1,hr ▸ z.2⟩ : Icc a b)) = _
    rw [hL,projIcc_val,ev]
    simp
  have : connectedComponentIn (g '' Icc a b)ᶜ x = (g '' Icc a b)ᶜ :=
    Subset.antisymm (connectedComponentIn_subset _ _) fun y hy =>
      only y hy (free y hy) ▸ mem_connectedComponentIn hy
  rw [← this]
  exact isPreconnected_connectedComponentIn

private lemma whole_frontier {h : Circle → ℂ} (hc : Continuous h) (hi : Function.Injective h)
    {D E : Set ℂ} (split : (range h)ᶜ = D ∪ E) (d : Disjoint D E) (oD : IsOpen D) (oE : IsOpen E)
    (nD : D.Nonempty) (nE : E.Nonempty) : frontier D = range h := by
  have away : E ⊆ (closure D)ᶜ := fun z hz hw =>
    (d.closure_left oE).le_bot ⟨hw,hz⟩
  apply Subset.antisymm
  · intro z hz
    by_contra k
    rcases split.le k with q | q
    · exact (oD.frontier_eq ▸ hz).2 q
    · exact away q (frontier_subset_closure hz)
  rintro _ ⟨u,rfl⟩
  by_contra k
  let g : ℝ → ℂ := fun t => h (u*Circle.exp t)
  have hg : Continuous g := by fun_prop
  obtain ⟨δ,δ0,hδ⟩ : ∃ δ > 0, ∀ t, |t| < δ → g t ∉ frontier D := by
    have o : IsOpen {t | g t ∉ frontier D} := (isClosed_frontier.preimage hg).isOpen_compl
    obtain ⟨δ,δ0,hδ⟩ := Metric.isOpen_iff.mp o 0 (by simpa [g] using k)
    exact ⟨δ,δ0,fun t ht => hδ (by simpa [Real.dist_eq] using ht)⟩
  let η := min δ 1
  have η0 : 0 < η := lt_min δ0 one_pos
  have η1 : η ≤ 1 := min_le_right _ _
  have ηδ : η ≤ δ := min_le_left _ _
  have pi := Real.two_le_pi
  have inj : InjOn g (Icc η (2*Real.pi-η)) := by
    intro s hs t ht e
    obtain ⟨m,hm⟩ := Circle.exp_eq_exp.mp (mul_left_cancel (hi e))
    have : m = 0 := by
      have l : (m:ℝ) < 1 := by nlinarith [hs.1,hs.2,ht.1,ht.2]
      have l' : (-1:ℝ) < m := by nlinarith [hs.1,hs.2,ht.1,ht.2]
      have : m < 1 := by exact_mod_cast l
      have : -1 < m := by exact_mod_cast l'
      omega
    simpa [this] using hm
  have c := arc_complement (by linarith : η ≤ 2*Real.pi-η) hg inj
  have sub : g '' Icc η (2*Real.pi-η) ⊆ range h := by rintro _ ⟨t,-,rfl⟩; exact ⟨_,rfl⟩
  have inside : frontier D ∩ range h ⊆ g '' Icc η (2*Real.pi-η) := by
    rintro _ ⟨hz,v,rfl⟩
    have ev (t : ℝ) (ht : Circle.exp t = u⁻¹*v) : g t = h v := by
      change h (u*Circle.exp t) = h v
      rw [ht,mul_inv_cancel_left]
    have arg := Circle.exp_arg (u⁻¹*v)
    have a1 := Complex.neg_pi_lt_arg ((u⁻¹*v : Circle) : ℂ)
    have a2 := Complex.arg_le_pi ((u⁻¹*v : Circle) : ℂ)
    set θ := Complex.arg ((u⁻¹*v : Circle) : ℂ)
    by_cases near : |θ| < η
    · exact absurd (ev θ arg ▸ hz) (hδ θ (near.trans_le ηδ))
    · rcases le_or_gt 0 θ with pos | neg
      · rw [abs_of_nonneg pos,not_lt] at near
        exact ⟨θ,⟨near,by linarith⟩,ev θ arg⟩
      · rw [abs_of_neg neg,not_lt] at near
        refine ⟨θ+2*Real.pi,⟨by linarith,by linarith⟩,ev _ ?_⟩
        rw [← arg]
        exact Circle.exp_eq_exp.mpr ⟨1,by simp⟩
  have front : frontier D ⊆ range h := by
    intro z hz
    by_contra k
    rcases split.le k with q | q
    · exact (oD.frontier_eq ▸ hz).2 q
    · exact away q (frontier_subset_closure hz)
  have off {z} (hz : z ∈ D ∪ E) : z ∈ (g '' Icc η (2*Real.pi-η))ᶜ := fun w =>
    (split.ge hz) (sub w)
  obtain ⟨z,-,zD,zE⟩ := c D (closure D)ᶜ oD isClosed_closure.isOpen_compl
    (fun z hz => by
      by_cases w : z ∈ closure D
      · left
        by_contra n
        have f : z ∈ frontier D := oD.frontier_eq ▸ ⟨w,n⟩
        exact hz (inside ⟨f,front f⟩)
      · exact Or.inr w)
    (nD.imp fun z hz => ⟨off (Or.inl hz),hz⟩) (nE.imp fun z hz => ⟨off (Or.inr hz),away hz⟩)
  exact zE (subset_closure zD)

/-- An embedded circle is the boundary of its outside and of its inside. -/
theorem jordan_boundary {C A B : Set ℂ} (circle : Nonempty (Circle ≃ₜ C))
    (s : separates C A B) : frontier A = C ∧ frontier B = C := by
  obtain ⟨f⟩ := circle
  let h (u : Circle) : ℂ := f u
  have hc : Continuous h := continuous_subtype_val.comp f.continuous
  have hi : Function.Injective h := Subtype.val_injective.comp f.injective
  have hr : range h = C := by
    change range (Subtype.val ∘ f) = C
    rw [f.surjective.range_comp,Subtype.range_coe]
  have op : IsOpen Cᶜ := (hr ▸ isCompact_range hc : IsCompact C).isClosed.isOpen_compl
  obtain ⟨split,d,nA,nB,-,-,cA,cB⟩ := s
  have oA : IsOpen A := by
    obtain ⟨x,hx⟩ := nA
    exact cA x hx ▸ op.connectedComponentIn
  have oB : IsOpen B := by
    obtain ⟨x,hx⟩ := nB
    exact cB x hx ▸ op.connectedComponentIn
  have cut : (range h)ᶜ = A ∪ B := by rw [hr]; exact split
  exact ⟨(whole_frontier hc hi cut d oA oB nA nB).trans hr,
    (whole_frontier hc hi (cut.trans (union_comm _ _)) d.symm oB oA nB nA).trans hr⟩

end
end Kinsey.TopologyOfSurfaces.Chapter10
