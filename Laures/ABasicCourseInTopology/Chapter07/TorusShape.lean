import Laures.ABasicCourseInTopology.Chapter07.Shape
import Laures.ABasicCourseInTopology.Chapter07.Patches

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter07
open Chapter02 Chapter06 ContinuousMap Topology Set
open scoped unitInterval

/-- Free groups on two alphabets combine to the free group on the joint alphabet. -/
def joinFree {α β γ : Type} (e : α ⊕ β ≃ γ) :
    Monoid.Coprod (FreeGroup α) (FreeGroup β) ≃* FreeGroup γ := by
  let f := Monoid.Coprod.lift (FreeGroup.map (fun a => e (.inl a)))
    (FreeGroup.map (fun b => e (.inr b)))
  let g : FreeGroup γ →* Monoid.Coprod (FreeGroup α) (FreeGroup β) :=
    FreeGroup.lift fun c => Sum.elim (fun a => Monoid.Coprod.inl (FreeGroup.of a))
      (fun b => Monoid.Coprod.inr (FreeGroup.of b)) (e.symm c)
  have l : g.comp f = MonoidHom.id _ := Monoid.Coprod.hom_ext
    (FreeGroup.ext_hom _ _ fun i => by simp [f,g]) (FreeGroup.ext_hom _ _ fun i => by simp [f,g])
  have r : f.comp g = MonoidHom.id _ := FreeGroup.ext_hom _ _ fun i => by
    obtain ⟨i,rfl⟩ := e.surjective i
    cases i <;> simp [f,g]
  exact f.toMulEquiv g l r

lemma joinFree_inl {α β γ : Type} (e : α ⊕ β ≃ γ) (w : FreeGroup α) :
    joinFree e (Monoid.Coprod.inl w) = FreeGroup.map (fun a => e (.inl a)) w :=
  rfl

lemma joinFree_inr {α β γ : Type} (e : α ⊕ β ≃ γ) (w : FreeGroup β) :
    joinFree e (Monoid.Coprod.inr w) = FreeGroup.map (fun b => e (.inr b)) w :=
  rfl

/-- One turn reads the generator of the free group on one letter. -/
theorem circleReads : Reads (ContinuousMap.id Circle) (FreeGroup.of () : FreeGroup Unit) := by
  refine ⟨(exercise_7_1_111 1).symm.trans (FreeGroup.mulEquivIntOfUnique (α := Unit)).symm,?_⟩
  have : (⟦rope (ContinuousMap.id Circle)⟧ : FundamentalGroup Circle 1) =
      exercise_7_1_111 1 (Multiplicative.ofAdd 1) := by
    rw [exercise_7_1_111_generator]
    change (⟦_⟧ : FundamentalGroup Circle 1) = ⟦_⟧
    congr 1
    exact Path.ext (funext fun t => (mul_one _).symm)
  refine (congrArg (fun q => (FreeGroup.mulEquivIntOfUnique (α := Unit)).symm
    ((exercise_7_1_111 1).symm q)) this).trans ?_
  rw [MulEquiv.symm_apply_apply,MulEquiv.symm_apply_eq]
  rfl

/-- A surjective local homeomorphism from the plane supplies plane charts. -/
theorem chartedBy {X : Type*} [TopologicalSpace X] (f : C(ℂ,X)) (h : IsLocalHomeomorph f)
    (s : Function.Surjective f) : Charted X := by
  intro x
  obtain ⟨z,rfl⟩ := s x
  obtain ⟨e,hz,fe⟩ := h z
  obtain ⟨r,rp,hr⟩ := Metric.isOpen_iff.mp e.open_source z hz
  let b := OpenPartialHomeomorph.univBall z r
  have hb : IsOpenEmbedding b := b.to_isOpenEmbedding (OpenPartialHomeomorph.univBall_source z r)
  have inb (u : ℂ) : b u ∈ Metric.ball z r := by
    rw [← OpenPartialHomeomorph.univBall_target z rp]
    exact b.map_source (by rw [OpenPartialHomeomorph.univBall_source]; exact mem_univ u)
  refine ⟨f.comp ⟨b,hb.continuous⟩,?_,congrArg f (OpenPartialHomeomorph.univBall_apply_zero z r)⟩
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap (f.continuous.comp hb.continuous)
    (fun u v q => hb.injective ?_) (h.isOpenMap.comp hb.isOpenMap)
  refine e.injOn (hr (inb u)) (hr (inb v)) ?_
  rw [← fe]; exact q

theorem wrapLocal : IsLocalHomeomorph Wrap := by
  have : (Wrap : ℝ → Circle) = Circle.exp ∘ Homeomorph.mulLeft₀ (2*Real.pi) (by positivity) :=
    funext fun x => wrap_exp x
  rw [this]
  exact isLocalHomeomorph_circleExp.comp (Homeomorph.isLocalHomeomorph _)

def planeTorus : C(ℂ,Torus) := ⟨fun z => (Wrap z.re,Wrap z.im),by fun_prop⟩

theorem torusCharts : Charted Torus := by
  refine chartedBy planeTorus ?_ fun p => ?_
  · intro z
    obtain ⟨e,he,fe⟩ := wrapLocal z.re
    obtain ⟨d,hd,fd⟩ := wrapLocal z.im
    refine ⟨Complex.equivRealProdCLM.toHomeomorph.toOpenPartialHomeomorph.trans (e.prod d),
      ?_,?_⟩
    · simp [he,hd]
    · funext w
      change (Wrap w.re,Wrap w.im) = (e w.re,d w.im)
      rw [← fe,← fd]
  · obtain ⟨a,ha⟩ := wrap_surj p.1
    obtain ⟨b,hb⟩ := wrap_surj p.2
    exact ⟨⟨a,b⟩,Prod.ext ha hb⟩

def dropLeft (C Y : Type) [TopologicalSpace C] [TopologicalSpace Y] [ContractibleSpace C] :
    (C × Y) ≃ₕ Y :=
  ((ContractibleSpace.hequiv C Unit).some.prodCongr (.refl Y)).trans
    (Homeomorph.punitProd Y).toHomotopyEquiv

lemma dropLeft_apply (C Y : Type) [TopologicalSpace C] [TopologicalSpace Y] [ContractibleSpace C]
    (z : C × Y) : dropLeft C Y z = z.2 := rfl

def sq1 (t : ℝ) : ℝ := max 0 (1-4*t) + max 0 (min 1 (4*t-2))
def sq2 (t : ℝ) : ℝ := min 1 (max 0 (2-4*t)) + max 0 (4*t-3)

lemma sq_a {t : ℝ} (k : t ≤ 1/4) : sq1 t = 1-4*t ∧ sq2 t = 1 := by
  constructor
  · rw [sq1,max_eq_right (by linarith),max_eq_left ((min_le_right _ _).trans (by linarith)),
      add_zero]
  · rw [sq2,max_eq_right (by linarith),max_eq_left (by linarith),min_eq_left (by linarith),
      add_zero]

lemma sq_b {t : ℝ} (h : 1/4 ≤ t) (k : t ≤ 1/2) : sq1 t = 0 ∧ sq2 t = 2-4*t := by
  constructor
  · rw [sq1,max_eq_left (by linarith),max_eq_left ((min_le_right _ _).trans (by linarith)),
      add_zero]
  · rw [sq2,max_eq_right (by linarith),max_eq_left (by linarith),min_eq_right (by linarith),
      add_zero]

lemma sq_c {t : ℝ} (h : 1/2 ≤ t) (k : t ≤ 3/4) : sq1 t = 4*t-2 ∧ sq2 t = 0 := by
  constructor
  · rw [sq1,max_eq_left (by linarith),min_eq_right (by linarith),max_eq_right (by linarith),
      zero_add]
  · rw [sq2,max_eq_left (by linarith),max_eq_left (by linarith),min_eq_right (by linarith),
      add_zero]

lemma sq_d {t : ℝ} (h : 3/4 ≤ t) : sq1 t = 1 ∧ sq2 t = 4*t-3 := by
  constructor
  · rw [sq1,max_eq_left (by linarith),min_eq_left (by linarith),max_eq_right (by linarith),
      zero_add]
  · rw [sq2,max_eq_left (by linarith),max_eq_right (by linarith),min_eq_right (by linarith),
      zero_add]

lemma mix_lt {s a b c : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (ha : c < a) (hb : c < b) :
    c < s*a + (1-s)*b := by
  rcases h0.eq_or_lt with rfl|h
  · linarith
  · nlinarith [mul_pos h (sub_pos.mpr ha),mul_nonneg (sub_nonneg.mpr h1) (sub_pos.mpr hb).le]

lemma mix_gt {s a b c : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (ha : a < c) (hb : b < c) :
    s*a + (1-s)*b < c := by
  rcases h0.eq_or_lt with rfl|h
  · linarith
  · nlinarith [mul_pos h (sub_pos.mpr ha),mul_nonneg (sub_nonneg.mpr h1) (sub_pos.mpr hb).le]

lemma half_only {u : ℝ} (h0 : -(1/2) < u) (h1 : u < 3/2) (h : Wrap u = Wrap (1/2)) :
    u = 1/2 := by
  obtain ⟨n,hn⟩ := (p125_l36 _ _).mp h
  have l : (-1:ℝ) < n := by linarith
  have r : (n:ℝ) < 1 := by linarith
  have n0 : n = 0 := by
    have l' : -1 < n := by exact_mod_cast l
    have r' : n < 1 := by exact_mod_cast r
    omega
  rw [n0,Int.cast_zero] at hn
  linarith

def around1 (x y : ℝ) : ℝ := 1/2 + (x-y)/8
def around2 (x y : ℝ) : ℝ := 1/2 + (x+y)/8

/-- A small disk in the torus centred at the point `(-1,-1)`. -/
def torusDisk : C(PlaneDisk,Torus) :=
  ⟨fun z => (Wrap (around1 z.val.re z.val.im),Wrap (around2 z.val.re z.val.im)),by
    unfold around1 around2; fun_prop⟩

lemma torusDisk_injective : Function.Injective torusDisk := by
  intro z w h
  obtain ⟨n,hn⟩ := (p125_l36 _ _).mp (congrArg Prod.fst h)
  obtain ⟨m,hm⟩ := (p125_l36 _ _).mp (congrArg Prod.snd h)
  have a := reBound z
  have b := imBound z
  have c := reBound w
  have d := imBound w
  unfold around1 at hn
  unfold around2 at hm
  have small {n : ℤ} (l : (-1:ℝ) < n) (u : (n:ℝ) < 1) : (n:ℝ) = 0 := by
    have l' : -1 < n := by exact_mod_cast l
    have u' : n < 1 := by exact_mod_cast u
    exact_mod_cast (show n = 0 by omega)
  have n0 : (n:ℝ) = 0 := small (by linarith) (by linarith)
  have m0 : (m:ℝ) = 0 := small (by linarith) (by linarith)
  exact Subtype.ext (Complex.ext (by linarith) (by linarith))

abbrev TorusHole := Without (torusDisk middle)
def torusLeft : Set TorusHole := {q | q.val.1 ≠ -1}
def torusRight : Set TorusHole := {q | q.val.2 ≠ -1}

lemma torusDisk_middle : torusDisk middle = (Wrap (1/2),Wrap (1/2)) := by
  change (Wrap (1/2 + ((0:ℂ).re-(0:ℂ).im)/8),Wrap (1/2 + ((0:ℂ).re+(0:ℂ).im)/8)) = _
  simp

lemma hole_iff {p : Torus} : p ≠ torusDisk middle ↔ p.1 ≠ -1 ∨ p.2 ≠ -1 := by
  rw [torusDisk_middle,wrap_half,ne_eq,Prod.ext_iff,not_and_or]

theorem torusOpen : TwoOpen torusLeft torusRight :=
  ⟨isOpen_ne.preimage (continuous_fst.comp continuous_subtype_val),
    isOpen_ne.preimage (continuous_snd.comp continuous_subtype_val),
    eq_univ_of_forall fun q => hole_iff.mp q.property⟩

def leftProduct : ↥torusLeft ≃ₜ Without (-1 : Circle) × Circle where
  toFun q := (⟨q.val.val.1,q.property⟩,q.val.val.2)
  invFun q := ⟨⟨(q.1.val,q.2),hole_iff.mpr (.inl q.1.property)⟩,q.1.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def rightProduct : ↥torusRight ≃ₜ Without (-1 : Circle) × Circle where
  toFun q := (⟨q.val.val.2,q.property⟩,q.val.val.1)
  invFun q := ⟨⟨(q.2,q.1.val),hole_iff.mpr (.inr q.1.property)⟩,q.1.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def overlapProduct : ↥(torusLeft ∩ torusRight) ≃ₜ
    Without (-1 : Circle) × Without (-1 : Circle) where
  toFun q := (⟨q.val.val.1,q.property.1⟩,⟨q.val.val.2,q.property.2⟩)
  invFun q := ⟨⟨(q.1.val,q.2.val),hole_iff.mpr (.inl q.1.property)⟩,q.1.property,q.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def leftCore : ↥torusLeft ≃ₕ Circle := leftProduct.toHomotopyEquiv.trans (dropLeft _ _)
def rightCore : ↥torusRight ≃ₕ Circle := rightProduct.toHomotopyEquiv.trans (dropLeft _ _)

lemma one_off : (1:Circle) ≠ -1 := fun h => by
  have := congrArg (fun z : Circle => (z:ℂ).re) h
  norm_num at this

def crossing : ↥(torusLeft ∩ torusRight) :=
  ⟨⟨(1,1),hole_iff.mpr (.inl one_off)⟩,one_off,one_off⟩

lemma turn_cont : Continuous (turn : I → Circle) := around.continuous

def upLoop : Path (inc inter_subset_left crossing) (inc inter_subset_left crossing) where
  toFun t := ⟨⟨(1,turn t),hole_iff.mpr (.inl one_off)⟩,one_off⟩
  continuous_toFun := ((continuous_const.prodMk turn_cont).subtype_mk _).subtype_mk _
  source' := Subtype.ext (Subtype.ext (Prod.ext rfl p041_l30.1))
  target' := Subtype.ext (Subtype.ext (Prod.ext rfl p041_l30.2))

def acrossLoop : Path (inc inter_subset_right crossing) (inc inter_subset_right crossing) where
  toFun t := ⟨⟨(turn t,1),hole_iff.mpr (.inr one_off)⟩,one_off⟩
  continuous_toFun := ((turn_cont.prodMk continuous_const).subtype_mk _).subtype_mk _
  source' := Subtype.ext (Subtype.ext (Prod.ext p041_l30.1 rfl))
  target' := Subtype.ext (Subtype.ext (Prod.ext p041_l30.2 rfl))

theorem torusPunctured : PathConnectedSpace TorusHole := by
  letI : PathConnectedSpace ↥torusLeft := joinedAcross leftCore
  letI : PathConnectedSpace ↥torusRight := joinedAcross rightCore
  exact unionJoined torusOpen crossing

def squarePath : Path crossing.val crossing.val :=
  let a : Path crossing.val crossing.val := acrossLoop.map (into torusRight).continuous
  let b : Path crossing.val crossing.val := upLoop.map (into torusLeft).continuous
  Path.trans (Path.trans a.symm b.symm) (Path.trans a b)

theorem squareSpells : Spells squarePath (BoundaryWord (FreeGroup.of false) (FreeGroup.of true)) := by
  letI : ContractibleSpace ↥(torusLeft ∩ torusRight) := overlapProduct.contractibleSpace
  letI : SimplyConnectedSpace ↥(torusLeft ∩ torusRight) := inferInstance
  obtain ⟨φ,hφ⟩ : Spells upLoop (FreeGroup.of () : FreeGroup Unit) :=
    Spells.back leftCore.toFun circleReads (corollary_7_1_17 leftCore _).bijective
  obtain ⟨ψ,hψ⟩ : Spells acrossLoop (FreeGroup.of () : FreeGroup Unit) :=
    Spells.back rightCore.toFun circleReads (corollary_7_1_17 rightCore _).bijective
  obtain ⟨E,El,Er⟩ := meetIso torusOpen crossing φ ψ
  let K := joinFree (α := Unit) (β := Unit) (γ := Bool)
    ⟨Sum.elim (fun _ => false) (fun _ => true),fun b => cond b (.inr ()) (.inl ()),
      by rintro (_|_) <;> rfl,by rintro (_|_) <;> rfl⟩
  let g : FundamentalGroup ↥torusLeft (inc inter_subset_left crossing) := ⟦upLoop⟧
  let h : FundamentalGroup ↥torusRight (inc inter_subset_right crossing) := ⟦acrossLoop⟧
  let b : FundamentalGroup TorusHole crossing.val := FundamentalGroup.map (into torusLeft) _ g
  let a : FundamentalGroup TorusHole crossing.val := FundamentalGroup.map (into torusRight) _ h
  have q : (⟦squarePath⟧ : FundamentalGroup TorusHole crossing.val) = (b * a) * (b⁻¹ * a⁻¹) := rfl
  refine ⟨E.trans K,?_⟩
  have kb : (E.trans K) b = FreeGroup.of false := by
    refine (congrArg K ((El g).trans (congrArg Monoid.Coprod.inl hφ))).trans ?_
    exact (joinFree_inl _ _).trans (by simp)
  have ka : (E.trans K) a = FreeGroup.of true := by
    refine (congrArg K ((Er h).trans (congrArg Monoid.Coprod.inr hψ))).trans ?_
    exact (joinFree_inr _ _).trans (by simp)
  refine (congrArg (E.trans K) q).trans ?_
  rw [map_mul,map_mul,map_mul,map_inv,map_inv,kb,ka]
  simp only [BoundaryWord,p155_l25,mul_assoc]

lemma squarePath_apply (t : I) : (squarePath t).val = (Wrap (sq1 t),Wrap (sq2 t)) := by
  rw [squarePath,Path.trans_apply]
  split_ifs with h
  · rw [Path.trans_apply]
    split_ifs with k
    · have k' : 2*t.val ≤ 1/2 := k
      rw [(sq_a (by linarith)).1,(sq_a (by linarith)).2]
      refine Prod.ext ?_ wrap_one.symm
      change Wrap (1 - 2*(2*t.val)) = Wrap (1-4*t.val)
      congr 1; ring
    · have k' : ¬ 2*t.val ≤ 1/2 := k
      rw [(sq_b (by linarith) h).1,(sq_b (by linarith) h).2]
      refine Prod.ext wrap_zero.symm ?_
      change Wrap (1 - (2*(2*t.val)-1)) = Wrap (2-4*t.val)
      congr 1; ring
  · rw [Path.trans_apply]
    split_ifs with k
    · have k' : 2*t.val-1 ≤ 1/2 := k
      rw [(sq_c (by linarith) (by linarith)).1,(sq_c (by linarith) (by linarith)).2]
      refine Prod.ext ?_ wrap_zero.symm
      change Wrap (2*(2*t.val-1)) = Wrap (4*t.val-2)
      congr 1; ring
    · have k' : ¬ 2*t.val-1 ≤ 1/2 := k
      rw [(sq_d (by linarith)).1,(sq_d (by linarith)).2]
      refine Prod.ext wrap_one.symm ?_
      change Wrap (2*(2*t.val-1)-1) = Wrap (4*t.val-3)
      congr 1; ring

lemma rimTurn (t : I) : (turn t : ℂ).re = Real.cos (2*Real.pi*t.val) ∧
    (turn t : ℂ).im = Real.sin (2*Real.pi*t.val) := ⟨wrap_re t.val,wrap_im t.val⟩

lemma cos_off {t : ℝ} (h : 1/4 ≤ t) (k : t ≤ 3/4) : Real.cos (2*Real.pi*t) ≤ 0 :=
  Real.cos_nonpos_of_pi_div_two_le_of_le (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])

/-- The rim of the small disk never points against the boundary of the square. -/
lemma corners (t : I) :
    (1/2 < around2 (turn t : ℂ).re (turn t : ℂ).im ∧ 1/2 < sq2 t) ∨
    (around1 (turn t : ℂ).re (turn t : ℂ).im < 1/2 ∧ sq1 t < 1/2) ∨
    (around2 (turn t : ℂ).re (turn t : ℂ).im < 1/2 ∧ sq2 t < 1/2) ∨
    (1/2 < around1 (turn t : ℂ).re (turn t : ℂ).im ∧ 1/2 < sq1 t) := by
  have h0 := t.property.1
  have h1 := t.property.2
  have unit := Real.sin_sq_add_cos_sq (2*Real.pi*t.val)
  rw [(rimTurn t).1,(rimTurn t).2]
  set c := Real.cos (2*Real.pi*t.val) with hc
  set d := Real.sin (2*Real.pi*t.val) with hd
  have pp := Real.pi_pos
  unfold around1 around2
  rcases le_total t.val (1/4) with h|h
  · left
    have c0 : 0 ≤ c := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by nlinarith) (by nlinarith)
    have d0 : 0 ≤ d := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith)
    rw [(sq_a h).2]
    constructor
    · nlinarith
    · norm_num
  rcases le_total t.val (1/2) with k|k
  · right; left
    have c0 : c ≤ 0 := cos_off h (by linarith)
    have d0 : 0 ≤ d := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith)
    rw [(sq_b h k).1]
    constructor
    · nlinarith
    · norm_num
  have d0 : d ≤ 0 := by
    have := Real.sin_nonneg_of_nonneg_of_le_pi (x := 2*Real.pi*t.val - Real.pi)
      (by nlinarith) (by nlinarith)
    rw [Real.sin_sub_pi] at this
    linarith
  rcases le_total t.val (3/4) with l|l
  · right; right; left
    have c0 : c ≤ 0 := cos_off h l
    rw [(sq_c k l).2]
    constructor
    · nlinarith
    · norm_num
  · right; right; right
    have c0 : 0 ≤ c := by
      have := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (x := 2*Real.pi*t.val - 2*Real.pi)
        (by nlinarith) (by nlinarith)
      rwa [Real.cos_sub_two_pi] at this
    rw [(sq_d l).1]
    constructor
    · nlinarith
    · norm_num

lemma sq_range (t : I) : (0 ≤ sq1 t ∧ sq1 t ≤ 1) ∧ 0 ≤ sq2 t ∧ sq2 t ≤ 1 := by
  have h0 := t.property.1
  have h1 := t.property.2
  rcases le_total t.val (1/4) with h|h
  · rw [(sq_a h).1,(sq_a h).2]
    constructor <;> constructor <;> linarith
  rcases le_total t.val (1/2) with k|k
  · rw [(sq_b h k).1,(sq_b h k).2]
    constructor <;> constructor <;> linarith
  rcases le_total t.val (3/4) with l|l
  · rw [(sq_c k l).1,(sq_c k l).2]
    constructor <;> constructor <;> linarith
  · rw [(sq_d l).1,(sq_d l).2]
    constructor <;> constructor <;> linarith

lemma around_range (z : PlaneDisk) :
    (-(1/2) < around1 z.val.re z.val.im ∧ around1 z.val.re z.val.im < 3/2) ∧
      -(1/2) < around2 z.val.re z.val.im ∧ around2 z.val.re z.val.im < 3/2 := by
  have a := reBound z
  have b := imBound z
  unfold around1 around2
  constructor <;> constructor <;> linarith

def mix1 (w : I × I) : ℝ :=
  w.1.val * around1 (turn w.2 : ℂ).re (turn w.2 : ℂ).im + (1-w.1.val) * sq1 w.2
def mix2 (w : I × I) : ℝ :=
  w.1.val * around2 (turn w.2 : ℂ).re (turn w.2 : ℂ).im + (1-w.1.val) * sq2 w.2

lemma mix_hole (w : I × I) : ((Wrap (mix1 w),Wrap (mix2 w)) : Torus) ≠ torusDisk middle := by
  intro h
  rw [torusDisk_middle] at h
  have s0 := w.1.property.1
  have s1 := w.1.property.2
  have q := sq_range w.2
  have a := around_range (boundaryIn (turn w.2))
  have m1 : mix1 w = 1/2 := half_only (mix_lt s0 s1 a.1.1 (by linarith [q.1.1]))
    (mix_gt s0 s1 a.1.2 (by linarith [q.1.2])) (congrArg Prod.fst h)
  have m2 : mix2 w = 1/2 := half_only (mix_lt s0 s1 a.2.1 (by linarith [q.2.1]))
    (mix_gt s0 s1 a.2.2 (by linarith [q.2.2])) (congrArg Prod.snd h)
  rcases corners w.2 with ⟨x,y⟩|⟨x,y⟩|⟨x,y⟩|⟨x,y⟩
  · exact (mix_lt s0 s1 x y).ne' m2
  · exact (mix_gt s0 s1 x y).ne m1
  · exact (mix_gt s0 s1 x y).ne m2
  · exact (mix_lt s0 s1 x y).ne' m1

/-- The torus has the commutator of two free generators as its rim word. -/
theorem torusShape : Shape Torus (BoundaryWord (FreeGroup.of false) (FreeGroup.of true)) := by
  letI := torusPunctured
  have tc : Continuous fun w : I × I => (turn w.2 : ℂ) :=
    continuous_subtype_val.comp (turn_cont.comp continuous_snd)
  have c1 : Continuous mix1 := by
    unfold mix1 around1 sq1
    fun_prop
  have c2 : Continuous mix2 := by
    unfold mix2 around2 sq2
    fun_prop
  let H : C(I × I,TorusHole) := ⟨fun w => ⟨(Wrap (mix1 w),Wrap (mix2 w)),mix_hole w⟩,by
    exact ((Wrap.continuous.comp c1).prodMk (Wrap.continuous.comp c2)).subtype_mk _⟩
  refine Shape.ofDisk torusCharts torusDisk torusDisk_injective ?_ commutatorTurnable
  refine squareSpells.slide H (fun t => Subtype.ext ?_) (fun t => Subtype.ext ?_) fun s => ?_
  · rw [squarePath_apply]
    change (Wrap (0 * _ + (1-0) * sq1 t),Wrap (0 * _ + (1-0) * sq2 t)) = _
    rw [zero_mul,zero_mul,zero_add,zero_add,sub_zero,one_mul,one_mul]
  · change (Wrap (1 * _ + (1-1) * sq1 t),Wrap (1 * _ + (1-1) * sq2 t)) = _
    rw [one_mul,one_mul,sub_self,zero_mul,zero_mul,add_zero,add_zero]
    rfl
  · have a := sq_a (t := 0) (by norm_num)
    have d := sq_d (t := 1) (by norm_num)
    have e1 : sq1 (0:I).val = sq1 (1:I).val := a.1.trans (Eq.trans (by norm_num) d.1.symm)
    have e2 : sq2 (0:I).val = sq2 (1:I).val := a.2.trans (Eq.trans (by norm_num) d.2.symm)
    refine Subtype.ext (Prod.ext (congrArg Wrap ?_) (congrArg Wrap ?_))
    · change _ * around1 (turn 0:ℂ).re (turn 0:ℂ).im + _ * sq1 (0:I).val = _
      rw [turn_ends,e1]; rfl
    · change _ * around2 (turn 0:ℂ).re (turn 0:ℂ).im + _ * sq2 (0:I).val = _
      rw [turn_ends,e2]; rfl

end Laures.ABasicCourseInTopology.Chapter07
