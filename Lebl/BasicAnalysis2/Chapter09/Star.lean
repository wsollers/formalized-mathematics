import Lebl.BasicAnalysis2.Chapter09.Potential
import Lebl.BasicAnalysis2.Chapter09.Leibniz

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter09
open Set Filter Chapter08 Lebl.BasicAnalysis1.Chapter05
open scoped Topology
variable {n : ℕ} {U V : Set (E n)} {ω : Form n} {p x : E n} {f g : E n → ℝ}

def definition_9_3_5 (p : E n) (U : Set (E n)) := IsOpen U ∧ p ∈ U ∧ StarConvex ℝ p U
abbrev StarAt := @definition_9_3_5 -- 86:36-43 An open set with designated member from which every radial segment stays in the set.
def p086_l38 (U : Set (E n)) := ∃ p, StarAt p U
abbrev StarDomain := @p086_l38 -- 86:38-39 A star domain has at least one such center.

theorem p087_l03 (o : IsOpen U) (c : Convex ℝ U) (m : p ∈ U) : StarAt p U :=
  ⟨o,m,c.starConvex m⟩
abbrev EveryPointIsCenter := @p087_l03 -- 87:3-4 Every member of a convex open set is a star center.

theorem exercise_9_3_4 (s : StarDomain U) : Joined U := by
  obtain ⟨p,o,h,k⟩ := s
  intro x hx y hy
  have X := starConvex_iff_segment_subset.mp k hx
  rw [segment_symm] at X
  rcases (viaSegment X).trans (viaSegment (starConvex_iff_segment_subset.mp k hy)) with
    e|⟨_,γ,a,b,j,m,l,r,_⟩
  · exact .inl e
  exact .inr ⟨γ,a,b,j,m,l,r⟩
abbrev ViaCenter := @exercise_9_3_4 -- 89:11-11 Join points by the two radial segments through the center, omitting any stationary piece.

def slit := {z : E 2 | z 0 ≤ 0 ∧ z 1 = 0}ᶜ
theorem slitOpen : IsOpen slit :=
  ((isClosed_le (coord (0 : Fin 2)).continuous continuous_const).inter
    (isClosed_eq (coord (1 : Fin 2)).continuous continuous_const)).isOpen_compl

theorem exercise_9_3_5 : StarDomain slit ∧ ∀ p, StarAt p slit ↔ 0 < p 0 ∧ p 1 = 0 := by
  suffices h : ∀ p, StarAt p slit ↔ 0 < p 0 ∧ p 1 = 0 from
    ⟨⟨plane 1 0,(h _).mpr ⟨zero_lt_one,rfl⟩⟩,h⟩
  intro p
  constructor
  · rintro ⟨_,m,k⟩
    have z : p 1 = 0 := by
      by_contra t
      have q : -p ∈ slit := fun h => t (neg_eq_zero.mp h.2)
      have l := k q (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
      exact l (by simp)
    exact ⟨lt_of_not_ge fun h => m ⟨h,z⟩,z⟩
  rintro ⟨i,e⟩
  refine ⟨slitOpen,fun h => i.not_ge h.1,?_⟩
  intro q h a b A B t z
  have Z : a*p 0+b*q 0 ≤ 0 := z.1
  have Y : a*p 1+b*q 1 = 0 := z.2
  rcases B.eq_or_lt with rfl|j
  · nlinarith
  have y : q 1 = 0 := (mul_eq_zero.mp (by simpa [e] using Y : b*q 1 = 0)).resolve_left j.ne'
  exact h ⟨le_of_not_gt fun w => (add_pos_of_nonneg_of_pos (mul_nonneg A i.le)
    (mul_pos j w)).not_ge Z,y⟩
abbrev SlitPlaneCenters := exercise_9_3_5 -- 89:12-13 The allowed centers are exactly the positive horizontal axis; every other candidate sees its antipode across zero.

theorem p087_l04 : StarDomain slit ∧ ¬Convex ℝ slit := by
  refine ⟨exercise_9_3_5.1,fun h => ?_⟩
  have z := (exercise_9_3_5.2 (plane 0 1)).mp
    (p087_l03 slitOpen h (by simp [slit,plane]))
  exact lt_irrefl (0:ℝ) z.1
abbrev NonconvexStar := p087_l04 -- 87:3-4 The slit plane is star-shaped but not convex.

def COneForm (ω : Form n) (U : Set (E n)) := ∀ i, ContDiffOn ℝ 1 (fun z => ω z i) U
def cross (ω : Form n) (x : E n) (i j : Fin n) := part (fun z => ω z i) x j
def p087_l06 (ω : Form n) (U : Set (E n)) :=
  COneForm ω U ∧ ∀ x ∈ U, ∀ i j, cross ω x i j = cross ω x j i
abbrev ClosedForm := @p087_l06 -- 87:5-14 The C¹ coefficient array has a symmetric matrix of first partials.

theorem p087_l15 (o : IsOpen U) (h : ContDiffOn ℝ 2 f U) (e : EqOn (Differential f) ω U) :
    ClosedForm ω U := by
  have C : CoordinateSmooth U 2 f := (p060_l51 o 2).mpr (by simpa using h)
  refine ⟨fun i => ((p060_l51 o 1).mp (C i).2).congr fun _ hz => congrFun (e hz).symm i,?_⟩
  intro x hx i j
  have E (u v) : cross ω x u v = Mixed f v u x := by
    have l : (fun t : ℝ => ω (x+t • axis v) u) =ᶠ[𝓝 0]
        (fun t => part f (x+t • axis v) u) := by
      have M : ∀ᶠ t : ℝ in 𝓝 0, x+t • axis v ∈ U :=
        (show Continuous (fun t : ℝ => x+t • axis v) by fun_prop).continuousAt.eventually
          (o.eventually_mem (by simpa using hx))
      exact M.mono fun _ m => congrFun (e m).symm u
    exact l.deriv_eq
  rw [E,E]; exact proposition_8_6_2 o C hx j i
abbrev NecessarySymmetry := @p087_l15 -- 87:15-29 Commutation of the mixed second derivatives forces the coefficient condition on any open set.

def radialKernel (ω : Form n) (p : E n) (t : ℝ) (x : E n) :=
  pairing ω (chord p x t) (x-p)
def p087_l30 (ω : Form n) (p : E n) := SliceIntegral 0 1 (radialKernel ω p)
abbrev RadialPrimitive := @p087_l30 -- 87:30-47 Integrate along the segment from a fixed center to a variable endpoint.

def radialD (ω : Form n) (p : E n) (i : Fin n) (t : ℝ) (x : E n) :=
  (∑ j, t*cross ω (chord p x t) j i*(x-p) j)+ω (chord p x t) i

theorem starMaps (s : StarAt p U) (m : x ∈ U) : MapsTo (chord p x) (Icc 0 1) U :=
  fun _ ht => s.2.2 m (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)

theorem p087_l34 (s : StarAt p U) (w : OneFormOn ω U) (m : x ∈ U) :
    RadialPrimitive ω p x = Work ω (chord p x) 0 1 := by
  have V : Velocity (chord p x) (fun _ => x-p) 0 1 :=
    ⟨fun t _ => (chordD p x t).hasDerivWithinAt,continuousOn_const⟩
  exact (p077_l53 zero_le_one V (workOn w _ _ _ _ (starMaps s m) V)).2.symm
abbrev RadialWorkFormula := @p087_l34 -- 87:31-47 The kernel integral is the work along the center-to-endpoint chord, including the zero chord at the center.

theorem p087_l48 (s : StarAt p U) (h : COneForm ω U) :
    ContDiffOn ℝ 1 (RadialPrimitive ω p) U ∧ ∀ i x, x ∈ U →
      HasPartial (RadialPrimitive ω p) (SliceIntegral 0 1 (radialD ω p i) x) x i := by
  let T := fun z : ℝ × E n => chord p z.2 z.1
  have C : ContinuousOn T (Icc 0 1 ×ˢ U) := by unfold T chord; fun_prop
  have M : MapsTo T (Icc 0 1 ×ˢ U) U := fun _ hz => starMaps s hz.2 hz.1
  apply exercise_9_1_5 s.1
  · unfold Function.uncurry radialKernel pairing
    exact continuousOn_finsetSum _ fun i _ => ((h i).continuousOn.comp C M).mul
      ((coord i).continuous.comp_continuousOn (continuous_snd.sub continuous_const).continuousOn)
  · intro i t ht x hx
    let q := chord p x t
    have L : HasDerivAt (fun u : ℝ => chord p (x+u • axis i) t) (t • axis i) 0 := by
      convert! ((((hasDerivAt_id' (0:ℝ)).smul_const (axis i)).const_add x).const_smul t).const_add
        ((1-t) • p) using 1
      simp [one_smul]
    have D (j) : HasDerivAt (fun u : ℝ => ω (chord p (x+u • axis i) t) j)
        (t*cross ω q j i) 0 := by
      have d := ((h j).differentiableOn one_ne_zero).differentiableAt (s.1.mem_nhds (starMaps s hx ht))
      have g := d.hasFDerivAt.comp_hasDerivAt_of_eq 0 L (by simp [q])
      simpa [q,cross,part,(d.hasFDerivAt.hasLineDerivAt (axis i)).lineDeriv] using! g
    have R (j) : HasDerivAt (fun u : ℝ => (x+u • axis i-p) j) (axis i j) 0 := by
      simpa only [one_smul,zero_smul,add_zero,Function.comp_def] using! (coord j).hasFDerivAt.comp_hasDerivAt 0
        ((((hasDerivAt_id' (0:ℝ)).smul_const (axis i)).const_add x).sub_const p)
    have J := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => (D j).mul (R j))
    simpa [HasPartial,definition_8_3_8,HasLineDerivAt,radialKernel,pairing,radialD,
      Finset.sum_add_distrib,axis,EuclideanSpace.single_apply,q] using! J
  intro i
  refine ContinuousOn.add (continuousOn_finsetSum _ fun j _ => ?_) ((h i).continuousOn.comp C M)
  exact (continuousOn_fst.mul ((((scalarCriterion s.1).mp (h j) i).2).comp C M)).mul
    ((coord j).continuous.comp_continuousOn (continuous_snd.sub continuous_const).continuousOn)
abbrev RadialDifferentiation := @p087_l48 -- 87:48-66 Apply coordinate Leibniz to the moving endpoint and displacement factors of the radial integral.

theorem p087_l67 (s : StarAt p U) (h : ClosedForm ω U) (hx : x ∈ U) (i : Fin n) :
    SliceIntegral 0 1 (radialD ω p i) x = ω x i := by
  let G := fun t => t*ω (chord p x t) i
  have D (t) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt G (radialD ω p i t x) t := by
    have m := starMaps s hx ht
    have d := ((h.1 i).differentiableOn one_ne_zero).differentiableAt (s.1.mem_nhds m)
    have E := (hasDerivAt_id' t).mul (d.hasFDerivAt.comp_hasDerivAt t (chordD p x t))
    rw [p040_l11 d.hasFDerivAt,one_mul,add_comm,Finset.mul_sum] at E
    have A : (∑ j, t*((x-p) j • part (fun z => ω z i) (chord p x t) j)) =
        ∑ j, t*cross ω (chord p x t) j i*(x-p) j := by
      apply Finset.sum_congr rfl; intro j _
      rw [h.2 _ m j i,smul_eq_mul]; unfold cross; ring
    rw [A] at E
    exact E
  have C : ContinuousOn (chord p x) (Icc 0 1) := by unfold chord; fun_prop
  have c : ContinuousOn (fun t => radialD ω p i t x) (Icc 0 1) :=
    (continuousOn_finsetSum _ fun j _ => (continuousOn_id.mul
      ((((scalarCriterion s.1).mp (h.1 j) i).2).comp C (starMaps s hx))).mul
      continuousOn_const).add ((h.1 i).continuousOn.comp C (starMaps s hx))
  simpa [G,chord,SliceIntegral,p065_l07] using primitive zero_le_one c D
abbrev RadialCancellation := @p087_l67 -- 87:66-96 Symmetry turns the partial integrand into the time derivative of time times one coefficient.

theorem theorem_9_3_6 (s : StarDomain U) (h : ClosedForm ω U) :
    ∃ f, ContDiffOn ℝ 2 f U ∧ EqOn (Differential f) ω U := by
  obtain ⟨p,k⟩ := s
  have J (i) (x) (hx : x ∈ U) : HasPartial (RadialPrimitive ω p) (ω x i) x i := by
    rw [← p087_l67 k h hx i]; exact (p087_l48 k h.1).2 i x hx
  refine ⟨RadialPrimitive ω p,?_,fun _ hx => funext fun i => (J i _ hx).lineDeriv⟩
  have H : CoordinateSmooth U 2 (RadialPrimitive ω p) := by
    intro i
    refine ⟨fun x hx => ?_,(p060_l51 k.1 1).mpr ?_⟩
    · rw [part,(J i x hx).lineDeriv]; exact J i x hx
    simpa using (h.1 i).congr (f₁ := fun x => part (RadialPrimitive ω p) x i)
      (fun x hx => (J i x hx).lineDeriv)
  simpa using (p060_l51 k.1 2).mp H
abbrev StarPoincare := @theorem_9_3_6 -- 87:5-96 The radial primitive of a closed C¹ form on a star domain is a C² potential.

theorem p086_l35 (o : IsOpen U) (h : ClosedForm ω U) (hx : x ∈ U) :
    ∃ r > 0, Metric.ball x r ⊆ U ∧ ∃ f, ContDiffOn ℝ 2 f (Metric.ball x r) ∧
      EqOn (Differential f) ω (Metric.ball x r) := by
  obtain ⟨r,l,m⟩ := Metric.isOpen_iff.mp o x hx
  exact ⟨r,l,m,theorem_9_3_6 ⟨x,p087_l03 Metric.isOpen_ball (convex_ball x r)
    (Metric.mem_ball_self l)⟩ ⟨fun i => (h.1 i).mono m,fun _ hz => h.2 _ (m hz)⟩⟩
abbrev LocalPoincare := @p086_l35 -- 86:33-35 A sufficiently small open ball gives a local potential around every point.

end Lebl.BasicAnalysis2.Chapter09
