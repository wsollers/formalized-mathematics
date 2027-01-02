import Kinsey.TopologyOfSurfaces.Chapter11.HandleSurgery
import Kinsey.TopologyOfSurfaces.Chapter07.Bottle

/-! Smooth tori and Klein bottles to which the surgery applies. -/

namespace Kinsey.TopologyOfSurfaces.Chapter11
open Chapter02 Chapter03 Chapter04 Metric Set Filter Topology Real
open scoped ContDiff
noncomputable section

variable {N : ℕ} {M : Set (Point N)}

private def inPlane (p : Square) : Point 2 := !₂[p.2.val,p.1.val]

private lemma inPlane_cont : Continuous inPlane := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact continuous_subtype_val.comp continuous_snd
  · exact continuous_subtype_val.comp continuous_fst

private lemma inPlane_onto {ε : ℝ} {q : Point 2 → M} (S : Seamed ε q) :
    Function.Surjective (q ∘ inPlane) := fun p => by
  obtain ⟨y,hy,rfl⟩ := S.box_onto.ge (mem_univ p)
  refine ⟨(⟨y 1,hy 1⟩,⟨y 0,hy 0⟩),congrArg q ?_⟩
  ext i
  fin_cases i <;> rfl

private lemma ends_iff (s t : unitInterval) : ends s t ↔ ∃ l : ℤ, t.val = s.val+l :=
  (loop_ker s t).symm.trans (p059_l08 s.val t.val)

/-- A surface rolled up as a torus is the torus of chapter 3. -/
theorem RolledTorus.torus {q : Point 2 → M} (Q : RolledTorus q) : Nonempty (M ≃ₜ Torus) := by
  have hf : IsQuotientMap (q ∘ inPlane) := IsQuotientMap.of_surjective_continuous
    (inPlane_onto Q.seamed) (Q.immersed.cont.comp inPlane_cont)
  have hg : IsQuotientMap torusMap := IsQuotientMap.of_surjective_continuous torus_surj
    (loop_cont.prodMap loop_cont)
  refine p078_l02 hf hg fun x y => ?_
  rw [figure_4_13.1,ends_iff,ends_iff]
  refine (Q.same _ _).trans ?_
  exact ⟨fun ⟨k,l,a,b⟩ => ⟨⟨l,b⟩,k,a⟩,fun ⟨⟨l,b⟩,k,a⟩ => ⟨k,l,a,b⟩⟩

/-- A surface rolled up as a Klein bottle is the Klein bottle of Figure 4.21. -/
theorem RolledKlein.klein {q : Point 2 → M} (Q : RolledKlein q) : Nonempty (M ≃ₜ KleinBottle) := by
  have fiber (x y : Square) : (q ∘ inPlane) x = (q ∘ inPlane) y ↔ KleinSeams x y := by
    refine (Q.same _ _).trans ?_
    rcases x with ⟨a,b⟩
    rcases y with ⟨c,d⟩
    simp only [KleinSeams,p073_l06]
    rw [ends_iff,ends_iff]
    have b0 := b.2; have d0 := d.2
    constructor
    · rintro (⟨k,l,e,f⟩ | ⟨k,l,e,f⟩)
      · change d.val = b.val+2*k at e
        have k0 : k = 0 := by
          have u : (k:ℝ) < 1 := by linarith [b0.1,d0.2]
          have v : (-1:ℝ) < k := by linarith [b0.2,d0.1]
          have u : k < 1 := by exact_mod_cast u
          have v : -1 < k := by exact_mod_cast v
          omega
        refine .inl ⟨⟨l,f⟩,Subtype.ext ?_⟩
        rw [e,k0]; simp
      · change d.val = b.val+2*k+1 at e
        have k0 : k = 0 ∨ k = -1 := by
          have u : (k:ℝ) < 1 := by linarith [b0.1,d0.2]
          have v : (-2:ℝ) < k := by linarith [b0.2,d0.1]
          have u : k < 1 := by exact_mod_cast u
          have v : -2 < k := by exact_mod_cast v
          omega
        refine .inr ⟨?_,l-1,?_⟩
        · rcases k0 with rfl | rfl
          · push_cast at e
            exact .inl ⟨Subtype.ext (show b.val = 0 by linarith [b0.1,d0.2]),
              Subtype.ext (show d.val = 1 by linarith [b0.1,d0.2])⟩
          · push_cast at e
            exact .inr ⟨Subtype.ext (show b.val = 1 by linarith [b0.2,d0.1]),
              Subtype.ext (show d.val = 0 by linarith [b0.2,d0.1])⟩
        · change c.val = -a.val+l at f
          rw [unitInterval.coe_symm_eq,f]; push_cast; ring
    · rintro (⟨⟨l,f⟩,rfl⟩ | ⟨e,l,f⟩)
      · exact .inl ⟨0,l,by change b.val = b.val+2*((0:ℤ):ℝ); simp,f⟩
      · rw [unitInterval.coe_symm_eq] at f
        rcases e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · refine .inr ⟨0,l+1,?_,?_⟩
          · change (1:ℝ) = 0+2*((0:ℤ):ℝ)+1; norm_num
          · change c.val = -a.val+((l+1:ℤ):ℝ)
            rw [f]; push_cast; ring
        · refine .inr ⟨-1,l+1,?_,?_⟩
          · change (0:ℝ) = 1+2*((-1:ℤ):ℝ)+1; norm_num
          · change c.val = -a.val+((l+1:ℤ):ℝ)
            rw [f]; push_cast; ring
  have e : Relation.EqvGen.setoid KleinSeams = Setoid.ker (q ∘ inPlane) := by
    refine le_antisymm (Setoid.eqvGen_le fun x y h => (fiber x y).mpr h) ?_
    exact fun x y h => Relation.EqvGen.rel x y ((fiber x y).mp h)
  unfold KleinBottle figure_4_21
  rw [e]
  exact ⟨(compactModel (Q.immersed.cont.comp inPlane_cont) (inPlane_onto Q.seamed)).symm⟩

/-- A rolled-up plane is a smooth surface once its identifications come from a
family of continuous maps of the plane. -/
private lemma rolled_smooth {ε : ℝ} {q : Point 2 → M} (S : Seamed ε q) {ι : Type}
    (D : ι → Point 2 → Point 2) (hD : ∀ i, Continuous (D i))
    (rel : ∀ x y, q x = q y ↔ ∃ i, x = D i y) : SmoothSubmanifold 2 M := by
  have op : IsOpenMap q := fun U hU => by
    have pre : IsOpen (q ⁻¹' (q '' U)) := by
      have : q ⁻¹' (q '' U) = ⋃ i, D i ⁻¹' U := by
        ext y
        rw [mem_iUnion]
        constructor
        · rintro ⟨x,hx,e⟩
          obtain ⟨i,rfl⟩ := (rel x y).mp e
          exact ⟨i,hx⟩
        · rintro ⟨i,hi⟩
          exact ⟨D i y,hi,(rel _ _).mpr ⟨i,rfl⟩⟩
      rw [this]
      exact isOpen_iUnion fun i => hU.preimage (hD i)
    have e : (q '' U)ᶜ = q '' (box ∩ (q ⁻¹' (q '' U))ᶜ) := by
      ext p
      constructor
      · intro hp
        obtain ⟨y,hy,rfl⟩ := S.box_onto.ge (mem_univ p)
        exact ⟨y,⟨hy,hp⟩,rfl⟩
      · rintro ⟨y,⟨-,hy⟩,rfl⟩
        exact hy
    rw [← isClosed_compl_iff,e]
    exact ((box_compact.inter_right pre.isClosed_compl).image S.immersed.cont).isClosed
  refine smooth_of_windows fun p => ?_
  obtain ⟨y,rfl⟩ := S.onto p
  obtain ⟨r,hr,inj⟩ := S.immersed.local_inj y
  obtain ⟨τ,e⟩ := S.immersed.window op y hr inj
  exact ⟨τ,0,(e 0).trans (congrArg q (blow_zero y r))⟩

/-- A circle carried once around, turning by the angle `θ` in all about one of its
diameters. -/
private def bend (θ : ℝ) (y : Point 2) : Point 5 :=
  !₂[cos (2*π*y 0),sin (2*π*y 0),cos (2*π*y 1),sin (2*π*y 1)*cos (θ*y 0),sin (2*π*y 1)*sin (θ*y 0)]

private def Bent (θ : ℝ) : Set (Point 5) := range (bend θ)

private def wrapped (θ : ℝ) (y : Point 2) : Bent θ := ⟨bend θ y,y,rfl⟩

private lemma along_line (c : ℝ) (y a : Point 2) (i : Fin 2) :
    HasDerivAt (fun r : ℝ => c*(y+r•a) i) (c*a i) 0 := by
  have := (((hasDerivAt_id (0:ℝ)).mul_const (a i)).const_add (y i)).const_mul c
  simpa using this

private lemma bend_smooth (θ : ℝ) : ContDiff ℝ ∞ (bend θ) := contDiff_euclidean.mpr fun i => by
  have c (c : ℝ) (i : Fin 2) : ContDiff ℝ ∞ fun y : Point 2 => c*y i :=
    contDiff_const.mul (contDiff_euclidean.mp contDiff_id i)
  fin_cases i
  · exact (c (2*π) 0).cos
  · exact (c (2*π) 0).sin
  · exact (c (2*π) 1).cos
  · exact (c (2*π) 1).sin.mul (c θ 0).cos
  · exact (c (2*π) 1).sin.mul (c θ 0).sin

private lemma bend_steep (θ : ℝ) (y a : Point 2) : steep (wrapped θ) y a =
    !₂[-sin (2*π*y 0)*(2*π*a 0),cos (2*π*y 0)*(2*π*a 0),-sin (2*π*y 1)*(2*π*a 1),
      cos (2*π*y 1)*(2*π*a 1)*cos (θ*y 0)+sin (2*π*y 1)*(-sin (θ*y 0)*(θ*a 0)),
      cos (2*π*y 1)*(2*π*a 1)*sin (θ*y 0)+sin (2*π*y 1)*(cos (θ*y 0)*(θ*a 0))] := by
  refine steep_line (bend_smooth θ) fun i => ?_
  have s := along_line (2*π) y a 0
  have t := along_line (2*π) y a 1
  have u := along_line θ y a 0
  have z : y+(0:ℝ)•a = y := by rw [zero_smul,add_zero]
  fin_cases i
  · have k := s.cos
    rw [z] at k
    exact k
  · have k := s.sin
    rw [z] at k
    exact k
  · have k := t.cos
    rw [z] at k
    exact k
  · have k := t.sin.mul u.cos
    rw [z] at k
    exact k
  · have k := t.sin.mul u.sin
    rw [z] at k
    exact k

private lemma unit_zero {s c a : ℝ} (e : s^2+c^2 = 1) (h : s*a = 0) (k : c*a = 0) : a = 0 := by
  linear_combination s*h+c*k-a*e

private lemma bend_immersed (θ : ℝ) : Immersed (wrapped θ) where
  smooth := bend_smooth θ
  inj y := (injective_iff_map_eq_zero _).mpr fun a e => by
    rw [bend_steep] at e
    have k (i) := congrArg (fun p : Point 5 => p i) e
    have k0 : -sin (2*π*y 0)*(2*π*a 0) = 0 := k 0
    have k1 : cos (2*π*y 0)*(2*π*a 0) = 0 := k 1
    have k2 : -sin (2*π*y 1)*(2*π*a 1) = 0 := k 2
    have k3 : cos (2*π*y 1)*(2*π*a 1)*cos (θ*y 0)+sin (2*π*y 1)*(-sin (θ*y 0)*(θ*a 0)) = 0 := k 3
    have k4 : cos (2*π*y 1)*(2*π*a 1)*sin (θ*y 0)+sin (2*π*y 1)*(cos (θ*y 0)*(θ*a 0)) = 0 := k 4
    have p : 2*π ≠ 0 := by positivity
    have a0 : a 0 = 0 := by
      refine (mul_eq_zero.mp (unit_zero ?_ k0 k1)).resolve_left p
      rw [neg_sq]; exact sin_sq_add_cos_sq _
    rw [a0,mul_zero,mul_zero,mul_zero,add_zero] at k3 k4
    have c : cos (2*π*y 1)*(2*π*a 1) = 0 :=
      unit_zero (sin_sq_add_cos_sq (θ*y 0)) (by linarith) (by linarith)
    have a1 : a 1 = 0 := by
      refine (mul_eq_zero.mp (unit_zero ?_ k2 c)).resolve_left p
      rw [neg_sq]; exact sin_sq_add_cos_sq _
    ext i
    fin_cases i
    exacts [a0,a1]

private lemma turns (s t : ℝ) : (cos (2*π*s) = cos (2*π*t) ∧ sin (2*π*s) = sin (2*π*t)) ↔
    ∃ k : ℤ, t = s+k := by
  rw [← p059_l08]
  have c (t : ℝ) : ((Wrap t : Circle) : ℂ).re = cos (2*π*t) ∧ ((Wrap t : Circle) : ℂ).im = sin (2*π*t) := by
    rw [(p057_l17 t).1]
    simp
    have e : 2*(π:ℂ)*(t:ℂ) = ((2*π*t:ℝ):ℂ) := by push_cast; rfl
    rw [e,Complex.cos_ofReal_re,Complex.cos_ofReal_im,Complex.sin_ofReal_re,
      Complex.sin_ofReal_im]
    simp
  constructor
  · rintro ⟨a,b⟩
    refine Circle.ext (Complex.ext ?_ ?_)
    · rw [(c s).1,(c t).1,a]
    · rw [(c s).2,(c t).2,b]
  · intro e
    rw [← (c s).1,← (c s).2,e]
    exact c t

private lemma bend_eq (θ : ℝ) (x y : Point 2) : wrapped θ x = wrapped θ y ↔
    (∃ k : ℤ, y 0 = x 0+k) ∧ cos (2*π*x 1) = cos (2*π*y 1) ∧
      sin (2*π*x 1)*cos (θ*x 0) = sin (2*π*y 1)*cos (θ*y 0) ∧
      sin (2*π*x 1)*sin (θ*x 0) = sin (2*π*y 1)*sin (θ*y 0) := by
  rw [← turns,Subtype.ext_iff]
  constructor
  · intro e
    have k (i) := congrArg (fun p : Point 5 => p i) e
    exact ⟨⟨k 0,k 1⟩,k 2,k 3,k 4⟩
  · rintro ⟨⟨a,b⟩,c,d,e⟩
    change bend θ x = bend θ y
    ext i
    fin_cases i
    exacts [a,b,c,d,e]

private lemma cancel_turn {a b u : ℝ} (c : a*cos u = b*cos u) (s : a*sin u = b*sin u) : a = b := by
  linear_combination cos u*c+sin u*s-(a-b)*(sin_sq_add_cos_sq u)

private lemma torus_rolled : RolledTorus (wrapped 0) where
  immersed := bend_immersed 0
  onto := by
    rintro ⟨_,y,rfl⟩
    exact ⟨y,rfl⟩
  same x y := by
    rw [bend_eq]
    simp only [zero_mul,cos_zero,sin_zero,mul_one,mul_zero,and_true]
    rw [turns]
    exact ⟨fun ⟨⟨k,a⟩,l,b⟩ => ⟨k,l,a,b⟩,fun ⟨k,l,a,b⟩ => ⟨⟨k,a⟩,l,b⟩⟩

private lemma klein_rolled : RolledKlein (wrapped π) where
  immersed := bend_immersed π
  onto := by
    rintro ⟨_,y,rfl⟩
    exact ⟨y,rfl⟩
  same x y := by
    rw [bend_eq]
    have even (k : ℤ) (e : y 0 = x 0+2*k) : cos (π*y 0) = cos (π*x 0) ∧ sin (π*y 0) = sin (π*x 0) := by
      rw [e,show π*(x 0+2*k) = π*x 0+k*(2*π) by ring]
      exact ⟨cos_add_int_mul_two_pi _ _,sin_add_int_mul_two_pi _ _⟩
    have odd (k : ℤ) (e : y 0 = x 0+2*k+1) :
        cos (π*y 0) = -cos (π*x 0) ∧ sin (π*y 0) = -sin (π*x 0) := by
      rw [e,show π*(x 0+2*k+1) = (π*x 0+k*(2*π))+π by ring,cos_add_pi,sin_add_pi,
        cos_add_int_mul_two_pi,sin_add_int_mul_two_pi]
      exact ⟨rfl,rfl⟩
    have neg : cos (2*π*(-x 1)) = cos (2*π*x 1) ∧ sin (2*π*(-x 1)) = -sin (2*π*x 1) := by
      rw [mul_neg,cos_neg,sin_neg]
      exact ⟨rfl,rfl⟩
    constructor
    · rintro ⟨⟨k,a⟩,c,d,e⟩
      obtain ⟨m,rfl | rfl⟩ := Int.even_or_odd' k
      · push_cast at a
        obtain ⟨u,v⟩ := even m a
        rw [u] at d
        rw [v] at e
        obtain ⟨l,b⟩ := (turns (x 1) (y 1)).mp ⟨c,cancel_turn d e⟩
        exact .inl ⟨m,l,a,b⟩
      · push_cast at a
        have a : y 0 = x 0+2*m+1 := by rw [a]; ring
        obtain ⟨u,v⟩ := odd m a
        rw [u] at d
        rw [v] at e
        have s : -sin (2*π*x 1) = sin (2*π*y 1) :=
          cancel_turn (u := π*x 0) (by linarith) (by linarith)
        obtain ⟨l,b⟩ := (turns (-x 1) (y 1)).mp ⟨neg.1.trans c,neg.2.trans s⟩
        exact .inr ⟨m,l,a,b⟩
    · rintro (⟨k,l,a,b⟩ | ⟨k,l,a,b⟩)
      · obtain ⟨u,v⟩ := even k a
        obtain ⟨c,s⟩ := (turns (x 1) (y 1)).mpr ⟨l,b⟩
        exact ⟨⟨2*k,by rw [a]; push_cast; ring⟩,c,by rw [s,u],by rw [s,v]⟩
      · obtain ⟨u,v⟩ := odd k a
        obtain ⟨c,s⟩ := (turns (-x 1) (y 1)).mpr ⟨l,b⟩
        rw [neg.1] at c
        rw [neg.2] at s
        exact ⟨⟨2*k+1,by rw [a]; push_cast; ring⟩,c,by rw [← s,u]; ring,by rw [← s,v]; ring⟩

private def move (ε c d : ℝ) (y : Point 2) : Point 2 := !₂[y 0+c,ε*y 1+d]

private lemma move_cont (ε c d : ℝ) : Continuous (move ε c d) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · change Continuous fun y : Point 2 => y 0+c
    fun_prop
  · change Continuous fun y : Point 2 => ε*y 1+d
    fun_prop

private lemma move_eq {ε c d : ℝ} {x y : Point 2} :
    x = move ε c d y ↔ x 0 = y 0+c ∧ x 1 = ε*y 1+d := by
  constructor
  · rintro rfl
    exact ⟨rfl,rfl⟩
  · rintro ⟨a,b⟩
    ext i
    fin_cases i
    exacts [a,b]

/-- There is a smooth torus in space of five dimensions with the plane rolled up
onto it, so Figures 11.23 and 11.24 are not about nothing. -/
theorem torus_smooth : ∃ M : Set (Point 5), SmoothSubmanifold 2 M ∧
    ∃ q : Point 2 → M, RolledTorus q := by
  refine ⟨Bent 0,rolled_smooth torus_rolled.seamed (ι := ℤ × ℤ) (fun i => move 1 i.1 i.2)
    (fun i => move_cont _ _ _) fun x y => ?_,wrapped 0,torus_rolled⟩
  rw [eq_comm,torus_rolled.same]
  constructor
  · rintro ⟨k,l,a,b⟩
    exact ⟨(k,l),move_eq.mpr ⟨a,by rw [one_mul]; exact b⟩⟩
  · rintro ⟨⟨k,l⟩,e⟩
    obtain ⟨a,b⟩ := move_eq.mp e
    exact ⟨k,l,a,by rwa [one_mul] at b⟩

/-- There is a smooth Klein bottle in space of five dimensions with the plane
rolled up onto it, so Figure 11.25 is not about nothing. -/
theorem klein_smooth : ∃ M : Set (Point 5), SmoothSubmanifold 2 M ∧
    ∃ q : Point 2 → M, RolledKlein q := by
  refine ⟨Bent π,rolled_smooth klein_rolled.seamed (ι := Bool × ℤ × ℤ)
    (fun i => if i.1 then move 1 (2*i.2.1) i.2.2 else move (-1) (2*i.2.1+1) i.2.2)
    (fun i => by split_ifs <;> exact move_cont _ _ _) fun x y => ?_,wrapped π,klein_rolled⟩
  rw [eq_comm,klein_rolled.same]
  constructor
  · rintro (⟨k,l,a,b⟩ | ⟨k,l,a,b⟩)
    · exact ⟨(true,k,l),move_eq.mpr ⟨a,by rw [one_mul]; exact b⟩⟩
    · exact ⟨(false,k,l),move_eq.mpr ⟨by rw [a]; ring,by rw [b]; ring⟩⟩
  · rintro ⟨⟨_ | _,k,l⟩,e⟩
    · obtain ⟨a,b⟩ := move_eq.mp e
      exact .inr ⟨k,l,by rw [a]; ring,by rw [b]; ring⟩
    · obtain ⟨a,b⟩ := move_eq.mp e
      exact .inl ⟨k,l,a,by rwa [one_mul] at b⟩

end
end Kinsey.TopologyOfSurfaces.Chapter11
