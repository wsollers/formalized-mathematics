import Kinsey.TopologyOfSurfaces.Chapter04.Domain
import Kinsey.TopologyOfSurfaces.Chapter04.DiscMoves

/-!
Homeomorphisms of a circle. Each one, or its composite with a reflection, lifts to an
increasing function on the line, and then it is turned into the identity across a ring
of the plane. Hence a homeomorphism of the boundary of a disc in a surface which keeps
the direction of travel extends to the surface.
-/
namespace Kinsey.TopologyOfSurfaces.Chapter04
open Set Topology Function Metric
noncomputable section

/-- The map carries the circle round once in the positive direction. -/
def Turning (θ : Circle → Circle) : Prop :=
  ∃ f : ℝ → ℝ, Continuous f ∧ StrictMono f ∧ (∀ x, Circle.exp (f x) = θ (Circle.exp x)) ∧
    ∀ x, f (x+2*Real.pi) = f x+2*Real.pi

lemma turn_many {f : ℝ → ℝ} (h : ∀ x, f (x+2*Real.pi) = f x+2*Real.pi) (k : ℤ) (x : ℝ) :
    f (x+k*(2*Real.pi)) = f x+k*(2*Real.pi) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [show x+((n:ℤ)+1:ℤ)*(2*Real.pi) = (x+(n:ℤ)*(2*Real.pi))+2*Real.pi by push_cast; ring,h,ih]
    push_cast; ring
  | pred n ih =>
    have := h (x+(-(n:ℤ)-1:ℤ)*(2*Real.pi))
    rw [show x+(-(n:ℤ)-1:ℤ)*(2*Real.pi)+2*Real.pi = x+(-(n:ℤ):ℤ)*(2*Real.pi) by push_cast; ring,ih] at this
    push_cast at this ⊢
    linarith

lemma turn_onto {f : ℝ → ℝ} (c : Continuous f) (h : ∀ x, f (x+2*Real.pi) = f x+2*Real.pi) :
    Surjective f := by
  intro y
  have pp := Real.two_pi_pos
  obtain ⟨a,ha⟩ := exists_int_lt ((y-f 0)/(2*Real.pi))
  obtain ⟨b,hb⟩ := exists_int_gt ((y-f 0)/(2*Real.pi))
  rw [lt_div_iff₀ pp] at ha
  rw [div_lt_iff₀ pp] at hb
  have fa := turn_many h a 0
  have fb := turn_many h b 0
  exact mem_range_of_exists_le_of_exists_ge c ⟨_,(by rw [fa]; linarith)⟩ ⟨_,(by rw [fb]; linarith)⟩

lemma Turning.comp {θ φ : Circle → Circle} : Turning θ → Turning φ → Turning (θ ∘ φ) := by
  rintro ⟨f,cf,mf,ef,pf⟩ ⟨g,cg,mg,eg,pg⟩
  exact ⟨f ∘ g,cf.comp cg,mf.comp mg,fun x => by
    change Circle.exp (f (g x)) = θ (φ _)
    rw [ef,eg],fun x => by
    change f (g _) = f (g x)+_
    rw [pg,pf]⟩

lemma Turning.symm {θ : Circle ≃ₜ Circle} : Turning θ → Turning θ.symm := by
  rintro ⟨f,cf,mf,ef,pf⟩
  let e := mf.orderIsoOfSurjective f (turn_onto cf pf)
  have he (x : ℝ) : f (e.symm x) = x := e.apply_symm_apply x
  refine ⟨e.symm,e.symm.continuous,e.symm.strictMono,fun x => ?_,fun x => ?_⟩
  · refine (θ.toEquiv.eq_symm_apply).mpr ?_
    change θ (Circle.exp (e.symm x)) = _
    rw [← ef,he]
  · apply mf.injective
    rw [he,pf,he]

lemma Turning.mirror {θ : Circle → Circle} : Turning θ → Turning fun z => (θ z⁻¹)⁻¹ := by
  rintro ⟨f,cf,mf,ef,pf⟩
  refine ⟨fun x => -f (-x),(cf.comp continuous_neg).neg,fun x y h =>
    neg_lt_neg (mf (neg_lt_neg h)),fun x => ?_,fun x => ?_⟩
  · rw [Circle.exp_neg,ef,Circle.exp_neg]
  · have := pf (-(x+2*Real.pi))
    rw [show -(x+2*Real.pi)+2*Real.pi = -x by ring] at this
    change -f (-(x+2*Real.pi)) = -f (-x)+_
    linarith

private lemma small_turn {s : ℝ} (h0 : 0 < s) (h1 : s < 2*Real.pi) (x : ℝ) :
    Circle.exp (x+s) ≠ Circle.exp x := by
  intro h
  obtain ⟨m,hm⟩ := Circle.exp_eq_exp.mp h
  have e : s = m*(2*Real.pi) := by linarith
  have pp := Real.two_pi_pos
  have m0 : (0:ℝ) < m := by
    by_contra n
    exact absurd h0 (by rw [e]; exact not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp n) pp.le))
  have m1 : (m:ℝ) < 1 := by
    by_contra n
    have := mul_le_mul_of_nonneg_right (not_lt.mp n) pp.le
    linarith
  have a : 0 < m := by exact_mod_cast m0
  have b : m < 1 := by exact_mod_cast m1
  omega

/-- A homeomorphism of the circle, or its reflection, turns once. -/
theorem turning_or (θ : Circle ≃ₜ Circle) : Turning θ ∨ Turning fun z => (θ z)⁻¹ := by
  obtain ⟨F,⟨-,hF⟩,-⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (⟨fun x : ℝ => θ (Circle.exp x),by fun_prop⟩ : C(ℝ,Circle)) 0
    (Complex.arg (θ (Circle.exp 0))) (Circle.exp_arg _)
  have ef (x : ℝ) : Circle.exp (F x) = θ (Circle.exp x) := congrFun hF x
  have pp := Real.two_pi_pos
  let G : ℝ × ℝ → ℝ := fun p => F (p.1+p.2)-F p.1
  have cG : Continuous G := by fun_prop
  have con : IsPreconnected (univ ×ˢ Ioo 0 (2*Real.pi) : Set (ℝ × ℝ)) :=
    isPreconnected_univ.prod isPreconnected_Ioo
  have nz : ∀ p ∈ (univ ×ˢ Ioo 0 (2*Real.pi) : Set (ℝ × ℝ)), G p ≠ 0 := by
    intro p hp h
    refine small_turn hp.2.1 hp.2.2 p.1 (θ.injective ?_)
    rw [← ef,← ef,sub_eq_zero.mp h]
  have key (f : ℝ → ℝ) (η : Circle → Circle) (i : Injective η) (c : Continuous f)
      (e : ∀ x, Circle.exp (f x) = η (Circle.exp x))
      (up : ∀ x, ∀ s ∈ Ioo 0 (2*Real.pi), f x < f (x+s)) : Turning η := by
    have lt (x : ℝ) : f x < f (x+2*Real.pi) := by
      have a := up x Real.pi ⟨Real.pi_pos,by linarith⟩
      have b := up (x+Real.pi) Real.pi ⟨Real.pi_pos,by linarith⟩
      rw [add_assoc,← two_mul] at b
      exact a.trans b
    have per (x : ℝ) : f (x+2*Real.pi) = f x+2*Real.pi := by
      obtain ⟨m,hm⟩ := Circle.exp_eq_exp.mp (show Circle.exp (f (x+2*Real.pi)) = Circle.exp (f x) by
        rw [e,e,Circle.exp_add_two_pi])
      have m0 : 0 < m := by
        by_contra n
        have : (m:ℝ) ≤ 0 := by exact_mod_cast not_lt.mp n
        have := mul_nonpos_of_nonpos_of_nonneg this pp.le
        linarith [lt x]
      have m1 : m < 2 := by
        by_contra n
        have h2 : (2:ℝ) ≤ m := by exact_mod_cast not_lt.mp n
        have h2 := mul_le_mul_of_nonneg_right h2 pp.le
        obtain ⟨y,hy,ey⟩ := intermediate_value_Icc (show x ≤ x+2*Real.pi by linarith) c.continuousOn
          (show f x+2*Real.pi ∈ Icc (f x) (f (x+2*Real.pi)) from ⟨by linarith,by linarith⟩)
        have y0 : x < y := hy.1.lt_of_ne (by rintro rfl; linarith)
        have y1 : y < x+2*Real.pi := hy.2.lt_of_ne (by rintro rfl; linarith)
        refine small_turn (sub_pos.mpr y0) (show y-x < 2*Real.pi by linarith) x (i ?_)
        rw [← e,← e,add_sub_cancel,ey,Circle.exp_add_two_pi]
      have : m = 1 := by omega
      rw [hm,this,Int.cast_one,one_mul]
    refine ⟨f,c,fun x y h => ?_,e,per⟩
    obtain ⟨n,hn⟩ := exists_nat_gt ((y-x)/(2*Real.pi))
    rw [div_lt_iff₀ pp] at hn
    have all (n : ℕ) : ∀ x y, x < y → y-x < n*(2*Real.pi) → f x < f y := by
      induction n with
      | zero => intro x y h k; simp at k; linarith
      | succ n ih =>
        intro x y h k
        push_cast at k
        rcases lt_trichotomy (y-x) (2*Real.pi) with l | l | l
        · simpa using up x (y-x) ⟨by linarith,l⟩
        · rw [show y = x+2*Real.pi by linarith]; exact lt x
        · exact (lt x).trans (ih _ _ (by linarith) (by linarith))
    exact all n x y h hn
  by_cases pos : ∀ p ∈ (univ ×ˢ Ioo 0 (2*Real.pi) : Set (ℝ × ℝ)), 0 < G p
  · exact Or.inl (key F θ θ.injective F.continuous ef fun x s hs => sub_pos.mp (pos (x,s) ⟨trivial,hs⟩))
  · push Not at pos
    obtain ⟨p,hp,n⟩ := pos
    have neg : ∀ q ∈ (univ ×ˢ Ioo 0 (2*Real.pi) : Set (ℝ × ℝ)), G q < 0 := by
      intro q hq
      by_contra k
      obtain ⟨r,hr,z⟩ := con.intermediate_value hp hq cG.continuousOn ⟨n,not_lt.mp k⟩
      exact nz r hr z
    refine Or.inr (key (fun x => -F x) _ (inv_injective.comp θ.injective) F.continuous.neg
      (fun x => by rw [Circle.exp_neg,ef]) fun x s hs => neg_lt_neg (sub_neg.mp (neg (x,s) ⟨trivial,hs⟩)))

/-- A turning homeomorphism of the unit circle extends to the plane, keeping the unit
disc and every point of norm at least two. -/
theorem turning_extends {θ : Circle → Circle} (h : Turning θ) :
    ∃ g : ℂ ≃ₜ ℂ, (∀ z : Circle, g z = θ z) ∧ (∀ z, ‖g z‖ = ‖z‖) ∧ ∀ z, 2 ≤ ‖z‖ → g z = z := by
  obtain ⟨f,cf,mf,ef,pf⟩ := h
  let c : ℝ → ℝ := fun r => max 0 (min 1 (2-r))
  have cc : Continuous c := by fun_prop
  have c0 (r : ℝ) : 0 ≤ c r := le_max_left _ _
  have c1 (r : ℝ) : c r ≤ 1 := max_le zero_le_one (min_le_left _ _)
  let D : ℂ → ℝ := fun z => f (Complex.arg z)-Complex.arg z
  let g : ℂ → ℂ := fun z => z*(Circle.exp (c ‖z‖*D z) : ℂ)
  have gn (z : ℂ) : ‖g z‖ = ‖z‖ := by
    change ‖z*_‖ = _
    rw [norm_mul,Circle.norm_coe,mul_one]
  have shift {x y : ℝ} (e : Circle.exp x = Circle.exp y) : f x-x = f y-y := by
    obtain ⟨m,rfl⟩ := Circle.exp_eq_exp.mp e
    rw [turn_many pf]; ring
  have dir {z : ℂ} (hz : z ≠ 0) : (Circle.exp (Complex.arg z) : ℂ) = z/‖z‖ := by
    rw [Circle.coe_exp,eq_div_iff (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)),mul_comm]
    exact Complex.norm_mul_exp_arg_mul_I z
  have form (z : ℂ) : z = ‖z‖*(Circle.exp (Complex.arg z) : ℂ) := by
    rw [Circle.coe_exp]; exact (Complex.norm_mul_exp_arg_mul_I z).symm
  have at' {r : ℝ} (r0 : 0 < r) (x : ℝ) : g (r*(Circle.exp x : ℂ)) =
      r*(Circle.exp ((1-c r)*x+c r*f x) : ℂ) := by
    have n : ‖(r:ℂ)*(Circle.exp x : ℂ)‖ = r := by
      rw [norm_mul,Circle.norm_coe,mul_one,Complex.norm_real,Real.norm_of_nonneg r0.le]
    have ne : (r:ℂ)*(Circle.exp x : ℂ) ≠ 0 := norm_ne_zero_iff.mp (by rw [n]; exact r0.ne')
    have a : Circle.exp (Complex.arg (r*(Circle.exp x : ℂ))) = Circle.exp x := Circle.ext (by
      rw [dir ne,n,mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr r0.ne')])
    change (r:ℂ)*(Circle.exp x : ℂ)*(Circle.exp (c ‖(r:ℂ)*(Circle.exp x : ℂ)‖*(f _-_)) : ℂ) = _
    rw [n,shift a,mul_assoc,← Circle.coe_mul,← Circle.exp_add,
      show x+c r*(f x-x) = (1-c r)*x+c r*f x by ring]
  have strict (r : ℝ) : StrictMono fun x => (1-c r)*x+c r*f x := by
    intro x y l
    have l' := mf l
    change (1-c r)*x+c r*f x < (1-c r)*y+c r*f y
    rcases (c0 r).eq_or_lt with e | e
    · rw [← e]; linarith
    · have := mul_lt_mul_of_pos_left l' e
      have := mul_le_mul_of_nonneg_left l.le (sub_nonneg.mpr (c1 r))
      linarith
  have period (r x : ℝ) : (1-c r)*(x+2*Real.pi)+c r*f (x+2*Real.pi) =
      (1-c r)*x+c r*f x+2*Real.pi := by rw [pf]; ring
  have gc : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z = 0
    · subst hz
      have g0 : g 0 = 0 := zero_mul _
      rw [ContinuousAt,g0]
      refine squeeze_zero_norm (fun z => (gn z).le) ?_
      simpa using (continuous_norm (E := ℂ)).tendsto 0
    · let d : Circle → ℝ := fun u => f (Complex.arg u)-Complex.arg u
      have dc : Continuous d := by
        have q : IsQuotientMap Circle.exp :=
          Circle.isCoveringMap_exp.isQuotientMap Circle.exp_surjective
        rw [q.continuous_iff]
        have : d ∘ Circle.exp = fun x => f x-x := funext fun x => shift (Circle.exp_arg _)
        rw [this]; exact cf.sub continuous_id
      let a : ({0}ᶜ : Set ℂ) → Circle := fun z => Circle.exp (Complex.arg z)
      have ac : Continuous a := by
        refine IsInducing.subtypeVal.continuous_iff.mpr ?_
        have q : Continuous fun z : ({0}ᶜ : Set ℂ) => z.val/(‖z.val‖:ℂ) :=
          continuous_subtype_val.div (by fun_prop) fun z =>
            Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr z.2)
        exact q.congr fun z => (dir z.2).symm
      have k : ContinuousOn g {0}ᶜ := by
        rw [continuousOn_iff_continuous_restrict]
        have : ({0}ᶜ : Set ℂ).restrict g = fun z => z.val*(Circle.exp (c ‖z.val‖*d (a z)) : ℂ) :=
          funext fun z => by
            change z.val*(Circle.exp (c ‖z.val‖*(f _-_)) : ℂ) = z.val*(Circle.exp (c ‖z.val‖*(f _-_)) : ℂ)
            rw [shift (Circle.exp_arg (a z)).symm]
        rw [this]
        have := (dc.comp ac)
        exact continuous_subtype_val.mul (continuous_subtype_val.comp (Circle.exp.continuous.comp
          ((cc.comp (continuous_norm.comp continuous_subtype_val)).mul this)))
      exact k.continuousAt (isOpen_compl_singleton.mem_nhds hz)
  have gi : Injective g := by
    intro z w e
    have n : ‖z‖ = ‖w‖ := by rw [← gn z,e,gn]
    by_cases hz : z = 0
    · subst hz; rw [norm_zero] at n; exact (norm_eq_zero.mp n.symm).symm
    have r0 : 0 < ‖z‖ := norm_pos_iff.mpr hz
    rw [form z,form w,← n,at' r0,at' r0] at e
    obtain ⟨m,hm⟩ := Circle.exp_eq_exp.mp (Circle.ext (mul_left_cancel₀
      (Complex.ofReal_ne_zero.mpr r0.ne') e))
    rw [← turn_many (f := fun x => (1-c ‖z‖)*x+c ‖z‖*f x) (period ‖z‖) m] at hm
    have := (strict ‖z‖).injective hm
    rw [form z,form w,← n,this,(Circle.exp_eq_exp.mpr ⟨m,rfl⟩ : Circle.exp _ = _)]
  have gs : Surjective g := by
    intro w
    by_cases hw : w = 0
    · exact ⟨0,by rw [hw]; exact zero_mul _⟩
    have r0 : 0 < ‖w‖ := norm_pos_iff.mpr hw
    obtain ⟨x,hx⟩ := turn_onto (f := fun x => (1-c ‖w‖)*x+c ‖w‖*f x) (by fun_prop) (period ‖w‖)
      (Complex.arg w)
    refine ⟨‖w‖*(Circle.exp x : ℂ),?_⟩
    rw [at' r0]
    change (‖w‖:ℂ)*(Circle.exp ((fun x => (1-c ‖w‖)*x+c ‖w‖*f x) x) : ℂ) = w
    rw [hx]; exact (form w).symm
  have go : IsOpenMap g := fun U oU => Nets.domain (X := ℂ) Chapter10.Tiling.plane_flat oU
    gc.continuousOn gi.injOn
  refine ⟨(Equiv.ofBijective g ⟨gi,gs⟩).toHomeomorphOfContinuousOpen gc go,fun z => ?_,gn,fun z hz => ?_⟩
  · have e := at' zero_lt_one (Complex.arg z)
    have c' : c 1 = 1 := by norm_num [c]
    rw [Circle.exp_arg,Complex.ofReal_one,one_mul,one_mul,c',sub_self,zero_mul,zero_add,one_mul,ef,
      Circle.exp_arg] at e
    exact e
  · change z*(Circle.exp (c ‖z‖*D z) : ℂ) = z
    have : c ‖z‖ = 0 := max_eq_left ((min_le_right _ _).trans (by linarith))
    rw [this,zero_mul,Circle.exp_zero,Circle.coe_one,mul_one]

/-- A homeomorphism of the boundary of a disc which keeps the direction of travel extends
to the whole surface, keeping the disc. -/
theorem twist_edge {X : Type} [TopologicalSpace X] (hX : Surface X) (q : Patch X)
    {θ : Circle → Circle} (h : Turning θ) : ∃ e : X ≃ₜ X, e '' q.core = q.core ∧
      ∀ z, e (q.map (Chapter01.rim z)) = q.map (Chapter01.rim (θ z)) := by
  letI : T2Space X := hX.1
  obtain ⟨F,hF,rF,cF⟩ := plane_patch q fun x _ => hX.2 x
  obtain ⟨g,gr,gn,gf⟩ := turning_extends h
  obtain ⟨e,he,-⟩ := spread_fixing hF g (isCompact_closedBall (0:ℂ) 2) fun z hz =>
    gf z (not_le.mp fun k => hz (mem_closedBall_zero_iff.mpr k)).le
  refine ⟨e,?_,fun z => by rw [← rF,he,gr,rF]⟩
  rw [← cF,image_image]
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    rw [mem_ball_zero_iff] at hz
    exact ⟨g z,by rwa [mem_ball_zero_iff,gn],(he z).symm⟩
  · rintro ⟨z,hz,rfl⟩
    rw [mem_ball_zero_iff] at hz
    exact ⟨g.symm z,by rwa [mem_ball_zero_iff,← gn,g.apply_symm_apply],by
      change e (F _) = _
      rw [he,g.apply_symm_apply]⟩

end
end Kinsey.TopologyOfSurfaces.Chapter04
