import Laures.ABasicCourseInTopology.Chapter07.Patches

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter07
open Chapter02 Chapter06 ContinuousMap Topology Set
open scoped unitInterval

def shrink : C(PlaneDisk,PlaneDisk) :=
  ⟨fun z => ⟨z.val/2,by
    rw [mem_closedBall_zero_iff,norm_div]
    have := mem_closedBall_zero_iff.mp z.property
    norm_num
    linarith⟩,by
    exact (by fun_prop : Continuous fun z : PlaneDisk => z.val/2).subtype_mk _⟩

lemma wrap_conj {s t : ℝ} (h : s + t = 1) : starRingEnd ℂ (Wrap t : ℂ) = Wrap s := by
  rw [← Circle.coe_inv_eq_conj]
  refine congrArg (fun z : Circle => (z:ℂ)) (Eq.symm (eq_inv_iff_mul_eq_one.mpr ?_))
  rw [← wrap_add,h,wrap_one]

lemma shrink_middle : shrink middle = middle := Subtype.ext (zero_div (2:ℂ))

lemma wave_shrink : Function.Injective (wave ∘ shrink) := by
  intro z w h
  have a : 1/2 + (z.val/2).im/4 = (1/2 + (w.val/2).im/4 : ℝ) :=
    congrArg (fun q : I × Circle => q.1.val) h
  have b : Wrap ((1 - (z.val/2).re)/2) = Wrap ((1 - (w.val/2).re)/2) := congrArg Prod.snd h
  obtain ⟨n,hn⟩ := (p125_l36 _ _).mp b
  have hz := reBound z
  have hw := reBound w
  have i (v : ℂ) : (v/2).im = v.im/2 := Complex.div_ofNat_im v 2
  have r (v : ℂ) : (v/2).re = v.re/2 := Complex.div_ofNat_re v 2
  rw [i,i] at a
  rw [r,r] at hn
  have l : (-1:ℝ) < n := by linarith
  have u : (n:ℝ) < 1 := by linarith
  have n0 : n = 0 := by
    have l' : -1 < n := by exact_mod_cast l
    have u' : n < 1 := by exact_mod_cast u
    omega
  rw [n0,Int.cast_zero] at hn
  exact Subtype.ext (Complex.ext (by linarith) (by linarith))

section
variable {X Y N : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace N]
variable {e : C(PlaneDisk,X)} {d : C(PlaneDisk,Y)} (J : Joined e d N)
  (i : Function.Injective e) (j : Function.Injective d)
namespace Joined

lemma toY_tube {n : N} {r : I} {z : Circle} (i : Function.Injective e)
    (j : Function.Injective d) (h : 0 < r) (q : J.toX n = e (spot (r,z))) (k : J.toY n ≠ d middle) :
    r < 1 ∧ J.toY n = d (spot (unitInterval.symm r,z)) := by
  have x : J.toX n ≠ e middle := q ▸ fun k => spot_middle h (i k)
  obtain ⟨s,w,h0,h1,p⟩ := J.overlap n x k
  obtain ⟨rfl,rfl⟩ := spot_injective h (i (q.symm.trans p))
  have y : d (spot (unitInterval.symm r,z)) ≠ d middle :=
    fun k => spot_middle (show (0:ℝ) < 1 - r.val from sub_pos.mpr h1) (j k)
  have t := J.neck r z h0 h1 (q ▸ x) y
  have n' : n = J.b ⟨_,y⟩ := by
    rw [← t]
    exact (J.a_toX n x).symm.trans (congrArg J.a (Subtype.ext q))
  exact ⟨h1,(congrArg J.toY n').trans (J.backY _)⟩

lemma onlyPuncture (i : Function.Injective e) (j : Function.Injective d) {n p : N}
    (hp : J.toX p = e (spot (mid,-1)))
    (x : J.toX n ∈ Slit e) (y : J.toY n ∈ Slit d) (c : J.toX n ≠ e middle) : n = p := by
  obtain ⟨r,hr,qx⟩ := x
  have rp : 0 < r := by
    refine lt_of_le_of_ne r.property.1 fun k => c ?_
    have : r = 0 := k.symm
    rw [← qx,this,spot_zero]
  by_cases k : J.toY n = d middle
  · refine (J.rangeA n c).elim fun u hu => ?_
    have t : d (spot (unitInterval.symm r,-1)) ≠ d middle := fun k =>
      spot_middle (show (0:ℝ) < 1 - r.val from by
        have : r.val ≤ 1/2 := hr
        linarith) (j k)
    have v := J.neck r (-1) rp (lt_of_le_of_lt hr (by change (1/2:ℝ) < 1; norm_num))
      (qx ▸ c) t
    have n' : n = J.b ⟨_,t⟩ := by
      rw [← v]
      exact (J.a_toX n c).symm.trans (congrArg J.a (Subtype.ext qx.symm))
    exact (t ((J.backY _).symm.trans ((congrArg J.toY n').symm.trans k))).elim
  · obtain ⟨r1,ht⟩ := J.toY_tube i j rp qx.symm k
    obtain ⟨s,hs,qy⟩ := y
    have u := (spot_injective (show (0:ℝ) < 1 - r.val from sub_pos.mpr r1)
      (j (ht.symm.trans qy.symm))).1
    have m : r = mid := by
      refine le_antisymm hr ?_
      have a : 1 - r.val = s.val := congrArg Subtype.val u
      have b : s.val ≤ 1/2 := hs
      change (1/2:ℝ) ≤ r.val
      linarith
    exact J.toX_inj c (by rw [hp,← qx,m])

/-- The part of the neck off the slits is contractible. -/
theorem overlapContractible [T2Space X] (i : Function.Injective e) (j : Function.Injective d)
    {p : N} (hp : J.toX p = e (spot (mid,-1))) :
    ContractibleSpace ↥(J.Side p ∩ (J.symm j).Side p) := by
  let Z := ↥(J.Side p ∩ (J.symm j).Side p)
  have nx (n : Z) : J.toX n.val.val ≠ e middle := fun k => n.property.1 (k ▸ middleSlit e)
  have ny (n : Z) : J.toY n.val.val ≠ d middle := fun k => n.property.2 (by
    change J.toY n.val.val ∈ Slit d; exact k ▸ middleSlit d)
  have em : IsClosedEmbedding e := e.continuous.isClosedEmbedding i
  let B := em.isEmbedding.toHomeomorph
  have inr (n : Z) : J.toX n.val.val ∈ range e := by
    obtain ⟨r,z,_,_,q⟩ := J.overlap _ (nx n) (ny n)
    exact ⟨_,q.symm⟩
  let c : Z → PlaneDisk := fun n => B.symm ⟨J.toX n.val.val,inr n⟩
  have cc : Continuous c := B.symm.continuous.comp ((J.toX.continuous.comp
    (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _)
  have ec (n : Z) : e (c n) = J.toX n.val.val :=
    congrArg Subtype.val (B.apply_symm_apply ⟨J.toX n.val.val,inr n⟩)
  have cm (n : Z) : c n ≠ middle := fun k => nx n (by rw [← ec,k])
  have polar (n : Z) : e (spot (size (c n),aim ⟨c n,cm n⟩)) = J.toX n.val.val := by
    rw [spot_aim ⟨c n,cm n⟩,ec]
  have sp (n : Z) := size_pos (cm n)
  have tube (n : Z) := J.toY_tube i j (sp n) (polar n).symm (ny n)
  have off (n : Z) : aim ⟨c n,cm n⟩ ≠ -1 := by
    intro k
    rcases le_total (size (c n)) mid with h|h
    · exact n.property.1 ⟨_,h,by rw [← k]; exact polar n⟩
    · refine n.property.2 ⟨unitInterval.symm (size (c n)),?_,?_⟩
      · have : (1/2:ℝ) ≤ (size (c n)).val := h
        change 1 - (size (c n)).val ≤ 1/2
        linarith
      · rw [← k]; exact (tube n).2.symm
  let C := ↥(Ioo (0:ℝ) 1) × Without (-1 : Circle)
  letI : ContractibleSpace ↥(Ioo (0:ℝ) 1) :=
    (convex_Ioo _ _).contractibleSpace ⟨1/2,by constructor <;> norm_num⟩
  let f : C(Z,C) := ⟨fun n => (⟨(size (c n)).val,sp n,(tube n).1⟩,⟨aim ⟨c n,cm n⟩,off n⟩),by
    exact ((continuous_subtype_val.comp (size_continuous.comp cc)).subtype_mk _).prodMk
      ((aim.continuous.comp (cc.subtype_mk _)).subtype_mk _)⟩
  let u (w : C) : I := ⟨w.1.val,w.1.property.1.le,w.1.property.2.le⟩
  have uc : Continuous u := (continuous_subtype_val.comp continuous_fst).subtype_mk _
  have up (w : C) : 0 < u w := w.1.property.1
  have ux (w : C) : e (spot (u w,w.2.val)) ≠ e middle := fun k => spot_middle (up w) (i k)
  have uy (w : C) : d (spot (unitInterval.symm (u w),w.2.val)) ≠ d middle := fun k =>
    spot_middle (show (0:ℝ) < 1 - w.1.val from sub_pos.mpr w.1.property.2) (j k)
  let m (w : C) : N := J.a ⟨e (spot (u w,w.2.val)),ux w⟩
  have mx (w : C) : J.toX (m w) ∉ Slit e := by
    rw [show J.toX (m w) = _ from J.backX _,slitPolar i (up w)]
    exact fun k => w.2.property k.2
  have my (w : C) : J.toY (m w) ∉ Slit d := by
    rw [show m w = _ from J.neck _ _ (up w) w.1.property.2 (ux w) (uy w),J.backY,
      slitPolar j (show (0:ℝ) < 1 - w.1.val from sub_pos.mpr w.1.property.2)]
    exact fun k => w.2.property k.2
  let g : C(C,Z) := ⟨fun w => ⟨⟨m w,fun k => mx w (by
      rw [k,hp]; exact ⟨mid,le_rfl,rfl⟩)⟩,mx w,my w⟩,by
    refine Continuous.subtype_mk (Continuous.subtype_mk (J.a.continuous.comp
      (Continuous.subtype_mk ?_ _)) _) _
    exact e.continuous.comp (spot.continuous.comp
      (uc.prodMk (continuous_subtype_val.comp continuous_snd)))⟩
  refine contractRetract f g fun n => Subtype.ext (Subtype.ext ?_)
  refine J.toX_inj ?_ ?_
  · exact (J.backX _).trans_ne (ux (f n))
  · exact (J.backX _).trans (polar n)

include J in
/-- Removing a point of the neck: the word on the rim is the product of the two words. -/
theorem puncture [T2Space X] [T2Space Y] {F G : Type} [Group F] [Group G] {w : F} {v : G}
    (s : Charted X) (t : Charted Y)
    (i : Function.Injective e) (j : Function.Injective d)
    [PathConnectedSpace (Without (e middle))] [PathConnectedSpace (Without (d middle))]
    (R : Reads (rimAt e i rfl : C(Circle,Without (e middle))) w)
    (S : Reads (rimAt d j rfl : C(Circle,Without (d middle))) v) :
    ∃ (D : C(PlaneDisk,N)) (k : Function.Injective D),
      PathConnectedSpace (Without (D middle)) ∧
      Reads (rimAt D k rfl : C(Circle,Without (D middle)))
        (Monoid.Coprod.inr v⁻¹ * Monoid.Coprod.inl w : Monoid.Coprod F G) := by
  let c := J.patch i
  let D : C(PlaneDisk,N) := c.comp shrink
  have cX (z) : J.toX (c z) = e (spot (wave z)) := J.patch_toX i z
  have same {z z' : PlaneDisk} (h : c z = c z') : wave z = wave z' := by
    obtain ⟨a,b⟩ := spot_injective (wave_pos z) (i ((cX z).symm.trans
      ((congrArg J.toX h).trans (cX z'))))
    exact Prod.ext a b
  have k : Function.Injective D := fun z z' h => wave_shrink (same h)
  let p := D middle
  have pm : p = c middle := congrArg c shrink_middle
  have hp : J.toX p = e (spot (mid,-1)) := by rw [pm,cX,wave_middle]
  have mm : mirror middle = middle := Subtype.ext (map_zero (starRingEnd ℂ))
  have hq : (J.symm j).toX p = d (spot (mid,-1)) := by
    have : p = (J.symm j).patch j middle := by rw [J.patch_symm i j,mm,pm]
    rw [this,patch_toX,wave_middle]
  let U := J.Side p
  let V := (J.symm j).Side p
  have o : TwoOpen U V := by
    refine ⟨?_,?_,?_⟩
    · exact (slitClosed e).isOpen_compl.preimage (J.toX.continuous.comp continuous_subtype_val)
    · exact (slitClosed d).isOpen_compl.preimage (J.toY.continuous.comp continuous_subtype_val)
    · refine eq_univ_of_forall fun n => ?_
      by_contra h
      have hx : J.toX n.val ∈ Slit e := by
        by_contra g; exact h (.inl g)
      have hy : J.toY n.val ∈ Slit d := by
        by_contra g; exact h (.inr g)
      rcases J.either n.val with g|g
      · exact n.property (J.onlyPuncture i j hp hx hy g)
      · exact n.property ((J.symm j).onlyPuncture j i hq hy hx g)
  letI := J.overlapContractible i j hp
  letI : SimplyConnectedSpace ↥(U ∩ V) := inferInstance
  let one := boundaryIn 1
  have oX : J.toX (c one) = e (spot (mid,1)) := by rw [cX,wave_one]
  have m1 : mirror one = one := Subtype.ext (by
    change starRingEnd ℂ (1:ℂ) = 1; exact map_one _)
  have oY : (J.symm j).toX (c one) = d (spot (mid,1)) := by
    have : c one = (J.symm j).patch j one := by rw [J.patch_symm i j,m1]
    rw [this,patch_toX,wave_one]
  have ne1 : (1:Circle) ≠ -1 := by
    intro h
    have := congrArg (fun z : Circle => (z:ℂ).re) h
    norm_num at this
  have mp : 0 < mid := by change (0:ℝ) < 1/2; norm_num
  have bp : c one ≠ p := by
    intro h
    rw [pm] at h
    have := congrArg Prod.snd (same h)
    rw [wave_one,wave_middle] at this
    exact ne1 this
  let x : ↥(U ∩ V) := ⟨⟨c one,bp⟩,by
    change J.toX (c one) ∉ Slit e
    rw [oX,slitPolar i mp]; exact fun h => ne1 h.2,by
    change (J.symm j).toX (c one) ∉ Slit d
    rw [oY,slitPolar j mp]; exact fun h => ne1 h.2⟩
  obtain ⟨γ,hγ,Wγ⟩ := J.sideWord i s p hp (inc inter_subset_left x) oX R
  obtain ⟨δ,hδ,Wδ⟩ := (J.symm j).sideWord j t p hq (inc inter_subset_right x) oY S
  have W := meetWords o x Wγ Wδ.symm
  have zero (z : PlaneDisk) (h : c z = p) : z = middle := by
    rw [pm] at h
    have q := same h
    rw [wave_middle] at q
    have a : 1/2 + z.val.im/4 = (1/2:ℝ) := congrArg (fun q : I × Circle => q.1.val) q
    have b := (wave_neg z).mp (congrArg Prod.snd q)
    exact Subtype.ext (Complex.ext b (by change z.val.im = 0; linarith))
  let H0 : C(I × I,PlaneDisk) := ⟨fun q => ⟨((1 - q.1.val/2:ℝ):ℂ) * turn q.2,by
      have a := q.1.property
      rw [mem_closedBall_zero_iff,norm_mul,Circle.norm_coe,mul_one,Complex.norm_real,
        Real.norm_eq_abs,abs_le]
      constructor <;> linarith [a.1,a.2]⟩,by
    have tc : Continuous fun q : I × I => turn q.2 := around.continuous.comp continuous_snd
    exact (by fun_prop : Continuous fun q : I × I =>
      ((1 - q.1.val/2:ℝ):ℂ) * turn q.2).subtype_mk _⟩
  have Hp (q : I × I) : c (H0 q) ≠ p := by
    intro h
    have := congrArg Subtype.val (zero _ h)
    change ((1 - q.1.val/2:ℝ):ℂ) * turn q.2 = 0 at this
    rcases mul_eq_zero.mp this with g|g
    · have g' := Complex.ofReal_eq_zero.mp g
      linarith [q.1.property.2]
    · exact Circle.coe_ne_zero _ g
  let H : C(I × I,Without p) := ⟨fun q => ⟨c (H0 q),Hp q⟩,
    (c.continuous.comp H0.continuous).subtype_mk _⟩
  have H00 (r : I) : H0 (0,r) = boundaryIn (turn r) := Subtype.ext (by
    change ((1 - (0:ℝ)/2:ℝ):ℂ) * turn r = turn r
    norm_num)
  refine ⟨D,k,?_,?_⟩
  · obtain ⟨A,_⟩ := J.sideEquiv s i p ⟨mid,le_rfl,hp.symm⟩
    obtain ⟨B,_⟩ := (J.symm j).sideEquiv t j p ⟨mid,le_rfl,hq.symm⟩
    letI : PathConnectedSpace ↥U := joinedAcross A
    letI : PathConnectedSpace ↥V := joinedAcross B
    exact unionJoined o x
  · refine W.slide H (fun r => Subtype.ext ?_) (fun r => Subtype.ext ?_) fun r => ?_
    · change c (H0 (0,r)) = _
      rw [H00,Path.trans_apply]
      split_ifs with h
      · refine Eq.trans ?_ (hγ _).symm
        refine congrArg (fun q => c (boundaryIn q)) ?_
        change Wrap r.val = Wrap (2*r.val/2)
        congr 1; ring
      · refine Eq.trans ?_ (hδ _).symm
        rw [J.patch_symm i j]
        refine congrArg c (Subtype.ext ?_)
        change (Wrap r.val : ℂ) = starRingEnd ℂ (Wrap ((1 - (2*r.val-1))/2) : ℂ)
        exact (wrap_conj (by ring)).symm
    · change c (H0 (1,r)) = c (shrink (boundaryIn (turn r)))
      refine congrArg c (Subtype.ext ?_)
      change ((1 - (1:ℝ)/2:ℝ):ℂ) * turn r = (turn r:ℂ)/2
      push_cast; ring
    · refine Subtype.ext (congrArg c (Subtype.ext ?_))
      change _ * (turn 0:ℂ) = _ * (turn 1:ℂ)
      rw [turn_ends]

end Joined
end
end Laures.ABasicCourseInTopology.Chapter07
