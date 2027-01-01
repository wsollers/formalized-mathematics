import Laures.ABasicCourseInTopology.Chapter07.Joined
import Laures.ABasicCourseInTopology.Chapter07.Surgery
import Laures.ABasicCourseInTopology.Chapter07.Boundary

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter07
open Chapter02 Chapter06 ContinuousMap Topology Set
open scoped unitInterval

section
variable {X Y N : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]
  [TopologicalSpace N]

abbrev Trimmed (e : C(PlaneDisk,X)) := {x : X // x ∉ e '' {z | ‖z.val‖ < 1}}

omit [T2Space X] in
lemma rimTrimmed (e : C(PlaneDisk,X)) (i : Function.Injective e) (z : Circle) :
    e (boundaryIn z) ∉ e '' {z | ‖z.val‖ < 1} := by
  rintro ⟨w,hw,q⟩
  rw [i q] at hw
  exact (Circle.norm_coe z).not_lt hw

omit [T2Space X] in
lemma trimmedOff {e : C(PlaneDisk,X)} (x : Trimmed e) : x.val ≠ e middle := by
  intro h
  exact x.property ⟨middle,by change ‖(0:ℂ)‖ < 1; simp,h.symm⟩

omit [T2Space X] in
/-- A point off the centre is outside the open disk or has polar coordinates. -/
lemma trimCases {e : C(PlaneDisk,X)} (x : Without (e middle)) :
    x.val ∉ e '' {z | ‖z.val‖ < 1} ∨ ∃ r z, 0 < r ∧ e (spot (r,z)) = x.val := by
  by_cases h : x.val ∈ e '' {z | ‖z.val‖ < 1}
  · obtain ⟨w,_,q⟩ := h
    obtain ⟨r,z,rfl⟩ := spot_onto w
    refine .inr ⟨r,z,lt_of_le_of_ne r.property.1 fun k => x.property ?_,q⟩
    have : r = 0 := k.symm
    rw [← q,this,spot_zero]
  · exact .inl h

/-- Fill a trimmed side with half of a tube. -/
theorem halfMap (s : Charted X) (e : C(PlaneDisk,X)) (i : Function.Injective e)
    (P : C(Trimmed e,N)) (tube : C(I × Circle,N))
    (one : ∀ z, tube (1,z) = P ⟨e (boundaryIn z),rimTrimmed e i z⟩) :
    ∃ a : C(Without (e middle),N), (∀ x : Trimmed e, a ⟨x.val,trimmedOff x⟩ = P x) ∧
      ∀ (r : I) (z : Circle), 0 < r → ∀ p, a ⟨e (spot (r,z)),p⟩ = tube (r,z) := by
  classical
  let f (x : Without (e middle)) : N :=
    if h : x.val ∉ e '' {z | ‖z.val‖ < 1} then P ⟨x.val,h⟩
    else tube (size (not_not.mp h).choose,
      aim ⟨(not_not.mp h).choose,fun k => x.property
        (by rw [← (not_not.mp h).choose_spec.2,k])⟩)
  have out (x : Trimmed e) : f ⟨x.val,trimmedOff x⟩ = P x := dif_pos x.property
  have on (r : I) (z : Circle) (rp : 0 < r) (p) : f ⟨e (spot (r,z)),p⟩ = tube (r,z) := by
    by_cases h : e (spot (r,z)) ∉ e '' {z | ‖z.val‖ < 1}
    · have r1 : r = 1 := by
        by_contra k
        refine h ⟨_,?_,rfl⟩
        change ‖(spot (r,z)).val‖ < 1
        rw [spot_norm]
        exact lt_of_le_of_ne r.property.2 fun q => k (Subtype.ext q)
      subst r1
      refine (show f _ = P ⟨_,h⟩ from dif_pos h).trans ((congrArg P (Subtype.ext ?_)).trans
        (one z).symm)
      exact congrArg e (spot_one z)
    · refine (show f _ = _ from dif_neg h).trans ?_
      have c := i (not_not.mp h).choose_spec.2
      have q := spot_aim ⟨(not_not.mp h).choose,fun k => p (by rw [← c,k])⟩
      have := spot_injective rp (c.symm.trans q.symm)
      exact congrArg tube (Prod.ext this.1.symm this.2.symm)
  have cf : Continuous f := by
    refine glueClosed (holedClosed e i) (A := {x | x.val ∉ e '' {z | ‖z.val‖ < 1}}) ?_
      (holedCover e i) ?_ ?_
    · exact ((diskOpen s e i).preimage continuous_subtype_val).isClosed_compl
    · rw [continuousOn_iff_continuous_restrict]
      refine (P.continuous.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk
        fun x => x.property)).congr fun x => (out ⟨x.val.val,x.property⟩).symm
    · refine (tube.continuous.comp
        ((size_continuous.comp continuous_subtype_val).prodMk aim.continuous)).congr fun w => ?_
      have q := spot_aim w
      refine (on (size w.val) (aim w) (size_pos w.property) ?_).symm.trans (congrArg f ?_)
      · rw [q]; exact fun k => w.property (i k)
      · exact Subtype.ext (congrArg e q)
  exact ⟨⟨f,cf⟩,out,on⟩

/-- Two trimmed sides and a tube assemble into a joined surface. -/
theorem assemble (s : Charted X) (t : Charted Y)
    (e : C(PlaneDisk,X)) (i : Function.Injective e)
    (d : C(PlaneDisk,Y)) (j : Function.Injective d)
    (P : C(Trimmed e,N)) (Q : C(Trimmed d,N)) (tube : C(I × Circle,N))
    (one : ∀ z, tube (1,z) = P ⟨e (boundaryIn z),rimTrimmed e i z⟩)
    (zero : ∀ z, tube (0,z) = Q ⟨d (boundaryIn z),rimTrimmed d j z⟩)
    (every : ∀ n, (∃ x, P x = n) ∨ (∃ y, Q y = n) ∨ ∃ w, tube w = n)
    (toX : C(N,X)) (toY : C(N,Y))
    (PX : ∀ x, toX (P x) = x.val) (QX : ∀ y, toX (Q y) = e middle)
    (TX : ∀ r z, toX (tube (r,z)) = e (spot (r,z)))
    (PY : ∀ x, toY (P x) = d middle) (QY : ∀ y, toY (Q y) = y.val)
    (TY : ∀ r z, toY (tube (r,z)) = d (spot (unitInterval.symm r,z))) :
    Nonempty (Joined e d N) := by
  obtain ⟨a,aP,aT⟩ := halfMap s e i P tube one
  obtain ⟨b,bQ,bT⟩ := halfMap t d j Q
    (tube.comp ⟨fun w => (unitInterval.symm w.1,w.2),by fun_prop⟩)
    (fun z => (congrArg (fun r => tube (r,z)) unitInterval.symm_one).trans (zero z))
  have e0 (r : I) (z : Circle) (h : e (spot (r,z)) ≠ e middle) : 0 < r := by
    refine lt_of_le_of_ne r.property.1 fun k => h ?_
    have : r = 0 := k.symm
    rw [this,spot_zero]
  have d0 (r : I) (z : Circle) (h : d (spot (unitInterval.symm r,z)) ≠ d middle) : r < 1 := by
    refine lt_of_le_of_ne r.property.2 fun k => h ?_
    have : r = 1 := k
    rw [this,unitInterval.symm_one,spot_zero]
  have b' (r : I) (z : Circle) (h : r < 1) (p) :
      b ⟨d (spot (unitInterval.symm r,z)),p⟩ = tube (r,z) := by
    refine (bT _ z ?_ p).trans (congrArg (fun r => tube (r,z)) (unitInterval.symm_symm r))
    change (0:ℝ) < 1 - r.val
    exact sub_pos.mpr h
  have trimY (x : Without (d middle)) : x.val ∉ d '' {z | ‖z.val‖ < 1} ∨
      ∃ r z, r < 1 ∧ d (spot (unitInterval.symm r,z)) = x.val := by
    by_cases h : x.val ∈ d '' {z | ‖z.val‖ < 1}
    · obtain ⟨w,_,q⟩ := h
      obtain ⟨r,z,rfl⟩ := spot_onto w
      refine .inr ⟨unitInterval.symm r,z,d0 _ z ?_,?_⟩ <;> rw [unitInterval.symm_symm]
      · exact q.trans_ne x.property
      · exact q
    · exact .inl h
  refine ⟨⟨a,b,toX,toY,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro x
    rcases trimCases x with h|⟨r,z,rp,q⟩
    · exact (congrArg toX (aP ⟨x.val,h⟩)).trans (PX _)
    · have q' : x = ⟨e (spot (r,z)),q.trans_ne x.property⟩ := Subtype.ext q.symm
      rw [q',aT r z rp,TX]
  · intro x
    rcases trimY x with h|⟨r,z,rp,q⟩
    · exact (congrArg toY (bQ ⟨x.val,h⟩)).trans (QY _)
    · have q' : x = ⟨d (spot (unitInterval.symm r,z)),q.trans_ne x.property⟩ := Subtype.ext q.symm
      rw [q',b' r z rp,TY]
  · intro n h
    rcases every n with ⟨x,rfl⟩|⟨y,rfl⟩|⟨⟨r,z⟩,rfl⟩
    · exact ⟨_,aP x⟩
    · exact (h (QX y)).elim
    · rw [TX] at h
      exact ⟨_,aT r z (e0 r z h) h⟩
  · intro n h
    rcases every n with ⟨x,rfl⟩|⟨y,rfl⟩|⟨⟨r,z⟩,rfl⟩
    · exact (h (PY x)).elim
    · exact ⟨_,bQ y⟩
    · rw [TY] at h
      exact ⟨_,b' r z (d0 r z h) h⟩
  · intro n
    rcases every n with ⟨x,rfl⟩|⟨y,rfl⟩|⟨⟨r,z⟩,rfl⟩
    · exact .inl ((PX x).trans_ne (trimmedOff x))
    · exact .inr ((QY y).trans_ne (trimmedOff y))
    · by_cases h : 0 < r
      · exact .inl (by rw [TX]; exact fun k => spot_middle h (i k))
      · have r0 : r = 0 := le_antisymm (not_lt.mp h) r.property.1
        refine .inr ?_
        rw [TY,r0,unitInterval.symm_zero]
        exact fun k => spot_middle zero_lt_one (j k)
  · intro r z h0 h1 p q
    exact (aT r z h0 p).trans (b' r z h1 q).symm
  · intro n hx hy
    rcases every n with ⟨x,rfl⟩|⟨y,rfl⟩|⟨⟨r,z⟩,rfl⟩
    · exact (hy (PY x)).elim
    · exact (hx (QX y)).elim
    · rw [TX] at hx
      rw [TY] at hy
      exact ⟨r,z,e0 r z hx,d0 r z hy,TX r z⟩

end

section
/-- The plane disk as the unit disk of Euclidean two-space. -/
def planeDisk : PlaneDisk ≃ₜ ↥(Disk 2) :=
  Complex.orthonormalBasisOneI.repr.toHomeomorph.subtype fun z => by
    rw [mem_closedBall_zero_iff,disk_norm]
    change _ ↔ ‖Complex.orthonormalBasisOneI.repr z‖ ≤ 1
    rw [Complex.orthonormalBasisOneI.repr.norm_map]

lemma planeDisk_norm (z : PlaneDisk) : ‖(planeDisk z).val‖ = ‖z.val‖ :=
  Complex.orthonormalBasisOneI.repr.norm_map z.val

lemma planeDisk_rim (z : Circle) : planeDisk (boundaryIn z) = rimIn 2 (planeRim z) := rfl

/-- The oriented segment as the one-dimensional disk. -/
def pole : C(I,↥(Disk 1)) :=
  ⟨fun r => ⟨EuclideanSpace.single 0 (1 - 2*r.val),by
    rw [disk_norm,PiLp.norm_single,Real.norm_eq_abs,abs_le]
    constructor <;> linarith [r.property.1,r.property.2]⟩,by
    have h : Continuous fun r : I => (EuclideanSpace.single 0 (1 - 2*r.val) : Rn 1) :=
      (PiLp.continuous_toLp 2 _).comp ((continuous_single (A := fun _ : Fin 1 => ℝ) 0).comp
        (by fun_prop : Continuous fun r : I => 1 - 2*r.val))
    exact h.subtype_mk _⟩

def leftEnd : ↥(Rim 1) := ⟨EuclideanSpace.single 0 (-1),by
  rw [rim_norm,PiLp.norm_single]; norm_num⟩
def rightEnd : ↥(Rim 1) := ⟨EuclideanSpace.single 0 1,by
  rw [rim_norm,PiLp.norm_single]; norm_num⟩

lemma pole_zero : pole 0 = rimIn 1 rightEnd := by
  refine Subtype.ext ?_
  change EuclideanSpace.single 0 (1 - 2*(0:ℝ)) = EuclideanSpace.single 0 (1:ℝ)
  norm_num
lemma pole_one : pole 1 = rimIn 1 leftEnd := by
  refine Subtype.ext ?_
  change EuclideanSpace.single 0 (1 - 2*(1:ℝ)) = EuclideanSpace.single 0 (-1:ℝ)
  norm_num

lemma coordinateBound (s : ↥(Disk 1)) : |s.val 0| ≤ 1 :=
  (PiLp.norm_apply_le s.val 0).trans (disk_norm.mp s.property)

/-- The inverse coordinate of the segment. -/
def poleBack : C(↥(Disk 1),I) :=
  ⟨fun s => ⟨(1 - s.val 0)/2,by
    have := abs_le.mp (coordinateBound s)
    constructor <;> linarith⟩,by
    exact (by fun_prop : Continuous fun s : ↥(Disk 1) => (1 - s.val 0)/2).subtype_mk _⟩

lemma poleBack_pole (r : I) : poleBack (pole r) = r := by
  refine Subtype.ext ?_
  change (1 - (EuclideanSpace.single (0 : Fin 1) (1 - 2*r.val) : Rn 1) 0)/2 = r.val
  rw [PiLp.single_apply,if_pos rfl]
  ring
lemma pole_poleBack (s : ↥(Disk 1)) : pole (poleBack s) = s := by
  refine Subtype.ext ?_
  ext k
  fin_cases k
  change (EuclideanSpace.single (0 : Fin 1) (1 - 2*((1 - s.val 0)/2)) : Rn 1) 0 = s.val 0
  rw [PiLp.single_apply,if_pos rfl]
  ring

lemma ends (s : ↥(Rim 1)) : s = leftEnd ∨ s = rightEnd := by
  have h := rim_norm.mp s.property
  rw [EuclideanSpace.norm_eq,Real.sqrt_eq_one,Fin.sum_univ_one,Real.norm_eq_abs,sq_abs] at h
  rcases (sq_eq_sq_iff_eq_or_eq_neg.mp (h.trans (one_pow 2).symm)) with k|k
  · right
    refine Subtype.ext ?_
    ext m
    fin_cases m
    exact k.trans (by simp [rightEnd])
  · left
    refine Subtype.ext ?_
    ext m
    fin_cases m
    exact k.trans (by simp [leftEnd])
end

variable {X Y : Type} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]

theorem neckJoined (s : Charted X) (t : Charted Y) (n : Neck X Y) :
    ∃ (e : C(PlaneDisk,X)) (_ : Function.Injective e) (d : C(PlaneDisk,Y))
      (_ : Function.Injective d), Nonempty (Joined e d (neckSum n)) := by
  have hl (z : PlaneDisk) : ∃ x, n.disks (leftEnd,planeDisk z) = .inl x := by
    have := n.sides leftEnd (planeDisk z)
    have k : (leftEnd.val 0) < 0 := by
      change (EuclideanSpace.single (0 : Fin 1) (-1:ℝ) : Rn 1) 0 < 0
      rw [PiLp.single_apply,if_pos rfl]; norm_num
    rw [decide_eq_true k] at this
    exact Sum.isLeft_iff.mp this
  have hr (z : PlaneDisk) : ∃ x, n.disks (rightEnd,planeDisk z) = .inr x := by
    have := n.sides rightEnd (planeDisk z)
    have k : ¬(rightEnd.val 0) < 0 := by
      change ¬(EuclideanSpace.single (0 : Fin 1) (1:ℝ) : Rn 1) 0 < 0
      rw [PiLp.single_apply,if_pos rfl]; norm_num
    rw [decide_eq_false k] at this
    exact Sum.isRight_iff.mp (by simpa using this)
  choose e0 he0 using hl
  choose d0 hd0 using hr
  let e : C(PlaneDisk,X) := ⟨e0,IsEmbedding.inl.continuous_iff.mpr (by
    exact (n.emb.continuous.comp (by fun_prop : Continuous fun z => (leftEnd,planeDisk z))).congr
      he0)⟩
  let d : C(PlaneDisk,Y) := ⟨d0,IsEmbedding.inr.continuous_iff.mpr (by
    exact (n.emb.continuous.comp (by fun_prop : Continuous fun z => (rightEnd,planeDisk z))).congr
      hd0)⟩
  have he (z) : n.disks (leftEnd,planeDisk z) = .inl (e z) := he0 z
  have hd (z) : n.disks (rightEnd,planeDisk z) = .inr (d z) := hd0 z
  have i : Function.Injective e := fun z w q => planeDisk.injective (congrArg Prod.snd
    (n.emb.injective ((he z).trans ((congrArg Sum.inl q).trans (he w).symm))))
  have j : Function.Injective d := fun z w q => planeDisk.injective (congrArg Prod.snd
    (n.emb.injective ((hd z).trans ((congrArg Sum.inr q).trans (hd w).symm))))
  let R := surgeryRemainder n.disks
  have rl (x : X) (h : x ∉ e '' {z | ‖z.val‖ < 1}) : Sum.inl x ∈ R := by
    rintro ⟨⟨a,b⟩,hb,q⟩
    obtain ⟨z,rfl⟩ := planeDisk.surjective b
    rcases ends a with rfl|rfl
    · refine h ⟨z,?_,Sum.inl_injective ((he z).symm.trans q)⟩
      rw [mem_setOf_eq,← planeDisk_norm]; exact hb
    · exact Sum.inr_ne_inl ((hd z).symm.trans q)
  have rr (x : Y) (h : x ∉ d '' {z | ‖z.val‖ < 1}) : Sum.inr x ∈ R := by
    rintro ⟨⟨a,b⟩,hb,q⟩
    obtain ⟨z,rfl⟩ := planeDisk.surjective b
    rcases ends a with rfl|rfl
    · exact Sum.inl_ne_inr ((he z).symm.trans q)
    · refine h ⟨z,?_,Sum.inr_injective ((hd z).symm.trans q)⟩
      rw [mem_setOf_eq,← planeDisk_norm]; exact hb
  have lr (x : X) (h : Sum.inl x ∈ R) : x ∉ e '' {z | ‖z.val‖ < 1} := by
    rintro ⟨z,hz,rfl⟩
    exact h ⟨(leftEnd,planeDisk z),by rw [mem_setOf_eq,planeDisk_norm]; exact hz,he z⟩
  have lr' (x : Y) (h : Sum.inr x ∈ R) : x ∉ d '' {z | ‖z.val‖ < 1} := by
    rintro ⟨z,hz,rfl⟩
    exact h ⟨(rightEnd,planeDisk z),by rw [mem_setOf_eq,planeDisk_norm]; exact hz,hd z⟩
  let F := retainedSeam n.disks n.emb
  let G := fun z : ↥(Rim 1) × ↥(Rim 2) => (rimIn 1 z.1,z.2)
  let PL : C(R,neckSum n) := pushLeft F G
  let PR : C(↥(Disk 1) × ↥(Rim 2),neckSum n) := pushRight F G
  let P : C(Trimmed e,neckSum n) := PL.comp ⟨fun x => ⟨.inl x.val,rl _ x.property⟩,
    (continuous_inl.comp continuous_subtype_val).subtype_mk _⟩
  let Q : C(Trimmed d,neckSum n) := PL.comp ⟨fun x => ⟨.inr x.val,rr _ x.property⟩,
    (continuous_inr.comp continuous_subtype_val).subtype_mk _⟩
  let tube : C(I × Circle,neckSum n) := PR.comp ⟨fun w => (pole w.1,planeRim w.2),by fun_prop⟩
  let u : C(↥(Disk 1) × ↥(Rim 2),I × Circle) :=
    ⟨fun w => (poleBack w.1,planeRim.symm w.2),by fun_prop⟩
  have ut (w) : u (pole w.1,planeRim w.2) = w :=
    Prod.ext (poleBack_pole _) (planeRim.symm_apply_apply _)
  have uL (t) : u (rimIn 1 leftEnd,t) = (1,planeRim.symm t) :=
    Prod.ext (by change poleBack _ = 1; rw [← pole_one,poleBack_pole]) rfl
  have uR (t) : u (rimIn 1 rightEnd,t) = (0,planeRim.symm t) :=
    Prod.ext (by change poleBack _ = 0; rw [← pole_zero,poleBack_pole]) rfl
  have seamL (z : Circle) : (F (leftEnd,planeRim z)).val = .inl (e (boundaryIn z)) :=
    (congrArg (fun q => n.disks (leftEnd,q)) (planeDisk_rim z).symm).trans (he _)
  have seamR (z : Circle) : (F (rightEnd,planeRim z)).val = .inr (d (boundaryIn z)) :=
    (congrArg (fun q => n.disks (rightEnd,q)) (planeDisk_rim z).symm).trans (hd _)
  let toX : C(neckSum n,X) := pushDesc F G
    ⟨fun w => Sum.elim id (fun _ => e middle) w.val,
      (continuous_id.sumElim continuous_const).comp continuous_subtype_val⟩
    (e.comp (spot.comp u)) (by
      funext ⟨a,t⟩
      obtain ⟨z,rfl⟩ := planeRim.surjective t
      rcases ends a with rfl|rfl
      · change Sum.elim id _ (F (leftEnd,planeRim z)).val = e (spot (u _))
        rw [seamL,uL,planeRim.symm_apply_apply,spot_one]; rfl
      · change Sum.elim id _ (F (rightEnd,planeRim z)).val = e (spot (u _))
        rw [seamR,uR,spot_zero]; rfl)
  let toY : C(neckSum n,Y) := pushDesc F G
    ⟨fun w => Sum.elim (fun _ => d middle) id w.val,
      (continuous_const.sumElim continuous_id).comp continuous_subtype_val⟩
    (d.comp (spot.comp ((⟨fun w => (unitInterval.symm w.1,w.2),by fun_prop⟩ :
      C(I × Circle,I × Circle)).comp u))) (by
      funext ⟨a,t⟩
      obtain ⟨z,rfl⟩ := planeRim.surjective t
      rcases ends a with rfl|rfl
      · change Sum.elim _ id (F (leftEnd,planeRim z)).val =
          d (spot (unitInterval.symm (u (rimIn 1 leftEnd,planeRim z)).1,
            (u (rimIn 1 leftEnd,planeRim z)).2))
        rw [seamL,uL,unitInterval.symm_one,spot_zero]; rfl
      · change Sum.elim _ id (F (rightEnd,planeRim z)).val =
          d (spot (unitInterval.symm (u (rimIn 1 rightEnd,planeRim z)).1,
            (u (rimIn 1 rightEnd,planeRim z)).2))
        rw [seamR,uR,unitInterval.symm_zero,planeRim.symm_apply_apply,spot_one]; rfl)
  refine ⟨e,i,d,j,assemble s t e i d j P Q tube (fun z => ?_) (fun z => ?_) ?_ toX toY
    (fun _ => rfl) (fun _ => rfl) (fun r z => congrArg (fun w => e (spot w)) (ut (r,z)))
    (fun _ => rfl) (fun _ => rfl)
    (fun r z => congrArg (fun w : I × Circle => d (spot (unitInterval.symm w.1,w.2)))
      (ut (r,z)))⟩
  · refine (congrArg (fun a => PR (a,planeRim z)) pole_one).trans ?_
    exact (pushCommutes F G (leftEnd,planeRim z)).symm.trans
      (congrArg PL (Subtype.ext (seamL z)))
  · refine (congrArg (fun a => PR (a,planeRim z)) pole_zero).trans ?_
    exact (pushCommutes F G (rightEnd,planeRim z)).symm.trans
      (congrArg PL (Subtype.ext (seamR z)))
  · intro m
    induction m using Quot.ind with
    | _ m =>
      rcases m with ⟨x|y,h⟩|⟨a,t⟩
      · exact .inl ⟨⟨x,lr x h⟩,rfl⟩
      · exact .inr (.inl ⟨⟨y,lr' y h⟩,rfl⟩)
      · refine .inr (.inr ⟨(poleBack a,planeRim.symm t),?_⟩)
        exact congrArg PR (Prod.ext (pole_poleBack a) (planeRim.apply_symm_apply t))

end Laures.ABasicCourseInTopology.Chapter07
