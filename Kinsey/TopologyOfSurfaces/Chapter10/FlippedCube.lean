import Kinsey.TopologyOfSurfaces.Chapter10.Links
import Kinsey.TopologyOfSurfaces.Chapter10.ConePoints

/-! The cyclically flipped cube is the quotient of a three-torus by eight symmetries. Near the
displayed vertex only the central symmetry fixes points, so opposite points are folded together. -/

namespace Kinsey.TopologyOfSurfaces.Chapter10
open Set Metric Function Topology Chapter02 Chapter03 Chapter04
noncomputable section

abbrev Wheel := Circle × Circle × Circle
abbrev Code := Bool × Bool × Bool

/-- Invert if `s`, then negate if `t`. -/
def act (s t : Bool) (u : Circle) : Circle :=
  let w := if s then u⁻¹ else u
  if t then -w else w

lemma act_act (s t s' t' : Bool) (u) : act s t (act s' t' u) = act (s ^^ s') (t ^^ t') u := by
  cases s <;> cases t <;> cases s' <;> cases t' <;> simp [act,inv_neg]

lemma act_cont (s t) : Continuous (act s t) := by
  have n : Continuous fun u : Circle => -u := continuous_neg
  cases s <;> cases t
  exacts [continuous_id,n,continuous_inv,n.comp continuous_inv]

def turnAll (q : Code) (p : Wheel) : Wheel :=
  (act q.2.2 (q.1 ^^ q.2.2) p.1,act q.1 (q.1 ^^ q.2.1) p.2.1,act q.2.1 (q.2.1 ^^ q.2.2) p.2.2)

def join (q r : Code) : Code := (q.1 ^^ r.1,q.2.1 ^^ r.2.1,q.2.2 ^^ r.2.2)

lemma turn_turn (q r) (p : Wheel) : turnAll q (turnAll r p) = turnAll (join q r) p := by
  simp only [turnAll,act_act,join]
  rcases q with ⟨a,b,c⟩; rcases r with ⟨d,e,f⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl

lemma turn_none (p : Wheel) : turnAll (false,false,false) p = p := rfl
lemma turn_twice (q) (p : Wheel) : turnAll q (turnAll q p) = p := by
  rw [turn_turn,← turn_none p]; simp [join,turn_none]

lemma turn_cont (q) : Continuous (turnAll q) :=
  ((act_cont _ _).comp continuous_fst).prodMk
    (((act_cont _ _).comp continuous_snd.fst).prodMk ((act_cont _ _).comp continuous_snd.snd))

def matched : Setoid Wheel where
  r x y := ∃ q, y = turnAll q x
  iseqv := ⟨fun x => ⟨(false,false,false),rfl⟩,
    fun {x y} ⟨q,h⟩ => ⟨q,by rw [h,turn_twice]⟩,
    fun {x y z} ⟨q,h⟩ ⟨r,k⟩ => ⟨join r q,by rw [k,h,turn_turn]⟩⟩

abbrev Folded := Quotient matched
def foldWheel (p : Wheel) : Folded := Quotient.mk matched p

lemma fold_eq (x y : Wheel) : foldWheel x = foldWheel y ↔ ∃ q, y = turnAll q x :=
  ⟨fun h => Quotient.exact (s := matched) h,fun h => Quotient.sound (s := matched) h⟩

lemma fold_quotient : IsQuotientMap foldWheel := isQuotientMap_quotient_mk'

lemma fold_open : IsOpenMap foldWheel := by
  intro U hU
  rw [← fold_quotient.isCoinducing.isOpen_preimage]
  have e : foldWheel ⁻¹' (foldWheel '' U) = ⋃ q, turnAll q ⁻¹' U := by
    ext x
    simp only [mem_preimage,mem_iUnion]
    constructor
    · rintro ⟨y,hy,h⟩
      obtain ⟨q,hq⟩ := (fold_eq x y).mp h.symm
      exact ⟨q,hq ▸ hy⟩
    · rintro ⟨q,hq⟩
      exact ⟨_,hq,((fold_eq _ _).mpr ⟨q,rfl⟩).symm⟩
  rw [e]
  exact isOpen_iUnion fun q => hU.preimage (turn_cont q)

instance folded_hausdorff : T2Space Folded := by
  refine (t2Space_iff_of_isOpenQuotientMap
    ⟨fold_quotient.surjective,fold_quotient.continuous,fold_open⟩).mpr ?_
  have e : {p : Wheel × Wheel | foldWheel p.1 = foldWheel p.2} =
      ⋃ q, {p | p.2 = turnAll q p.1} := by
    ext p; simp only [mem_setOf_eq,mem_iUnion,fold_eq]
  rw [e]
  exact isClosed_iUnion_of_finite fun q =>
    isClosed_eq continuous_snd ((turn_cont q).comp continuous_fst)

/-- Half a turn per unit. -/
def up (t : ℝ) : Circle := Circle.exp (Real.pi*t)

lemma up_cont : Continuous up := Circle.exp.continuous.comp (continuous_const.mul continuous_id)
lemma up_eq {s t : ℝ} : up s = up t ↔ ∃ m : ℤ, s = t+2*m := by
  rw [up,up,Circle.exp_eq_exp]
  refine exists_congr fun m => ⟨fun h => ?_,fun h => by rw [h]; ring⟩
  exact mul_left_cancel₀ Real.pi_ne_zero (by rw [h]; ring)
lemma up_neg (t : ℝ) : up (-t) = (up t)⁻¹ := by rw [up,mul_neg,Circle.exp_neg]; rfl
lemma up_one (t : ℝ) : up (t+1) = -up t := by
  apply Subtype.ext
  simp only [up,Circle.coe_exp]
  rw [show ((Real.pi*(t+1) : ℝ):ℂ)*Complex.I = ((Real.pi*t : ℝ):ℂ)*Complex.I+Real.pi*Complex.I by
    push_cast; ring,Complex.exp_add,Complex.exp_pi_mul_I]
  change _ = -((Circle.exp (Real.pi*t) : Circle):ℂ)
  rw [Circle.coe_exp]; ring
lemma up_surj : Surjective up := fun z => by
  obtain ⟨a,rfl⟩ := Circle.exp_surjective z
  exact ⟨a/Real.pi,by rw [up]; congr 1; field_simp⟩

/-- The same symmetry on a real coordinate. -/
def shiftOne (s t : Bool) (x : ℝ) : ℝ := (if s then -x else x)+if t then 1 else 0
lemma act_up (s t x) : act s t (up x) = up (shiftOne s t x) := by
  cases s <;> cases t <;> simp [act,shiftOne,up_neg,up_one]

/-- What a symmetry of one coordinate does inside the unit interval. -/
def Related (x y : I) : Bool → Bool → Prop
  | false,false => y = x
  | false,true => x = 0 ∧ y = 1 ∨ x = 1 ∧ y = 0
  | true,false => y = x ∧ (x = 0 ∨ x = 1)
  | true,true => y = unitInterval.symm x

lemma unit_match (s t : Bool) (x y : I) (h : up y = act s t (up x)) : Related x y s t := by
  rw [act_up,up_eq] at h
  obtain ⟨m,hm⟩ := h
  obtain ⟨x,x0,x1⟩ := x
  obtain ⟨y,y0,y1⟩ := y
  have pin (a b : ℤ) (h1 : (a:ℝ) < m) (h2 : (m:ℝ) < b) : a < m ∧ m < b :=
    ⟨by exact_mod_cast h1,by exact_mod_cast h2⟩
  cases s <;> cases t <;> simp only [shiftOne,if_true,if_false,Bool.false_eq_true] at hm <;>
    simp only [Related,Subtype.ext_iff,unitInterval.coe_symm_eq,Set.Icc.coe_zero,Set.Icc.coe_one]
  · have := pin (-1) 1 (by push_cast; linarith) (by push_cast; linarith)
    obtain rfl : m = 0 := by omega
    push_cast at hm; linarith
  · have := pin (-2) 1 (by push_cast; linarith) (by push_cast; linarith)
    obtain rfl | rfl : m = 0 ∨ m = -1 := by omega
    · push_cast at hm; left; constructor <;> linarith
    · push_cast at hm; right; constructor <;> linarith
  · have := pin (-1) 2 (by push_cast; linarith) (by push_cast; linarith)
    obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
    · push_cast at hm; exact ⟨by linarith,.inl (by linarith)⟩
    · push_cast at hm; exact ⟨by linarith,.inr (by linarith)⟩
  · have := pin (-1) 1 (by push_cast; linarith) (by push_cast; linarith)
    obtain rfl : m = 0 := by omega
    push_cast at hm; linarith

def wrap (p : ℝ × ℝ × ℝ) : Wheel := (up p.1,up p.2.1,up p.2.2)
def values (p : Room) : ℝ × ℝ × ℝ := (p.1,p.2.1,p.2.2)
lemma values_cont : Continuous values := by unfold values; fun_prop
lemma wrap_cont : Continuous wrap := by
  have := up_cont
  unfold wrap; fun_prop

lemma flip_matched : Relation.EqvGen.setoid CyclicFlip ≤ Setoid.ker (foldWheel ∘ wrap ∘ values) := by
  refine Setoid.eqvGen_le fun p q h => ?_
  refine (fold_eq _ _).mpr ?_
  have one : up 1 = -up 0 := by simpa using up_one 0
  have rev (t : I) : up (unitInterval.symm t) = act true true (up t) := by
    rw [act_up]; congr 1; simp [shiftOne]; ring
  have zero : up 0 = -up 1 := by rw [one,neg_neg]
  cases h with
  | x y z => exact ⟨(true,false,false),Prod.ext zero (Prod.ext (rev y) rfl)⟩
  | y x z => exact ⟨(false,true,false),Prod.ext rfl (Prod.ext zero (rev z))⟩
  | z x y => exact ⟨(false,false,true),Prod.ext (rev x) (Prod.ext rfl zero)⟩

lemma flip_exact (p q : Room) (h : foldWheel (wrap (values p)) = foldWheel (wrap (values q))) :
    Relation.EqvGen CyclicFlip p q := by
  obtain ⟨⟨a,b,c⟩,h⟩ := (fold_eq _ _).mp h
  obtain ⟨x,y,z⟩ := p
  obtain ⟨x',y',z'⟩ := q
  have h1 := unit_match _ _ x x' (congrArg Prod.fst h)
  have h2 := unit_match _ _ y y' (congrArg (fun p : Wheel => p.2.1) h)
  have h3 := unit_match _ _ z z' (congrArg (fun p : Wheel => p.2.2) h)
  clear h
  have X (y z : I) : Relation.EqvGen CyclicFlip (1,y,z) (0,unitInterval.symm y,z) := .rel _ _ (.x y z)
  have Y (x z : I) : Relation.EqvGen CyclicFlip (x,1,z) (x,0,unitInterval.symm z) := .rel _ _ (.y x z)
  have Z (x y : I) : Relation.EqvGen CyclicFlip (x,y,1) (unitInterval.symm x,y,0) := .rel _ _ (.z x y)
  have X' (y z : I) : Relation.EqvGen CyclicFlip (0,y,z) (1,unitInterval.symm y,z) :=
    .symm _ _ (by simpa using X (unitInterval.symm y) z)
  have Y' (x z : I) : Relation.EqvGen CyclicFlip (x,0,z) (x,1,unitInterval.symm z) :=
    .symm _ _ (by simpa using Y x (unitInterval.symm z))
  have Z' (x y : I) : Relation.EqvGen CyclicFlip (x,y,0) (unitInterval.symm x,y,1) :=
    .symm _ _ (by simpa using Z (unitInterval.symm x) y)
  cases a <;> cases b <;> cases c <;> dsimp [Related] at h1 h2 h3
  · subst h1 h2 h3; exact .refl _
  · subst h1 h2
    rcases h3 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    exacts [Z' _ _,Z _ _]
  · subst h1 h3
    rcases h2 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    exacts [Y' _ _,Y _ _]
  · subst h1
    obtain ⟨rfl,h3⟩ := h3
    rcases h2 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases h3 with rfl | rfl
    · exact (Z' _ _).trans _ _ _ (by simpa using Y' (unitInterval.symm x) 1)
    · exact (Z _ _).trans _ _ _ (by simpa using Y' (unitInterval.symm x) 0)
    · exact (Z' _ _).trans _ _ _ (by simpa using Y (unitInterval.symm x) 1)
    · exact (Z _ _).trans _ _ _ (by simpa using Y (unitInterval.symm x) 0)
  · subst h2 h3
    rcases h1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    exacts [X' _ _,X _ _]
  · subst h2
    obtain ⟨rfl,h1⟩ := h1
    rcases h3 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases h1 with rfl | rfl
    · exact (X' _ _).trans _ _ _ (by simpa using Z' 1 (unitInterval.symm y))
    · exact (X _ _).trans _ _ _ (by simpa using Z' 0 (unitInterval.symm y))
    · exact (X' _ _).trans _ _ _ (by simpa using Z 1 (unitInterval.symm y))
    · exact (X _ _).trans _ _ _ (by simpa using Z 0 (unitInterval.symm y))
  · subst h3
    obtain ⟨rfl,h2⟩ := h2
    rcases h1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases h2 with rfl | rfl
    · exact (Y' _ _).trans _ _ _ (by simpa using X' 1 (unitInterval.symm z))
    · exact (Y _ _).trans _ _ _ (by simpa using X' 0 (unitInterval.symm z))
    · exact (Y' _ _).trans _ _ _ (by simpa using X 1 (unitInterval.symm z))
    · exact (Y _ _).trans _ _ _ (by simpa using X 0 (unitInterval.symm z))
  · obtain ⟨rfl,-⟩ := h1
    obtain ⟨rfl,-⟩ := h2
    obtain ⟨rfl,-⟩ := h3
    exact .refl _

/-! ### The cube is the whole quotient -/

def Low (u : Circle) : Prop := ∃ s : I, up s = u

lemma low_or (u) : Low u ∨ Low (-u) := by
  obtain ⟨t,rfl⟩ := up_surj u
  have f0 := Int.fract_nonneg t
  have f1 := Int.fract_lt_one t
  have e := Int.fract_add_floor t
  rcases Int.even_or_odd' ⌊t⌋ with ⟨m,h|h⟩
  · refine .inl ⟨⟨Int.fract t,f0,f1.le⟩,up_eq.mpr ⟨-m,?_⟩⟩
    rw [h] at e; push_cast at e ⊢; linarith
  · refine .inr ⟨⟨Int.fract t,f0,f1.le⟩,?_⟩
    rw [← up_one]
    refine up_eq.mpr ⟨-(m+1),?_⟩
    rw [h] at e; push_cast at e ⊢; linarith

lemma low_turn {u} (h : Low u) : Low (act true true u) := by
  obtain ⟨s,rfl⟩ := h
  refine ⟨unitInterval.symm s,?_⟩
  rw [act_up]; congr 1; simp [shiftOne]; ring

def cubeFold (p : Room) : Folded := foldWheel (wrap (values p))
lemma cube_cont : Continuous cubeFold :=
  fold_quotient.continuous.comp (wrap_cont.comp values_cont)

lemma cube_surj : Surjective cubeFold := by
  intro f
  obtain ⟨w,rfl⟩ := fold_quotient.surjective f
  have one (w : Wheel) : ∃ v, foldWheel v = foldWheel w ∧ Low v.1 := by
    rcases low_or w.1 with h|h
    · exact ⟨w,rfl,h⟩
    · exact ⟨turnAll (true,false,false) w,((fold_eq _ _).mpr ⟨_,rfl⟩).symm,h⟩
  have two (w : Wheel) : ∃ v, foldWheel v = foldWheel w ∧ Low v.1 ∧ Low v.2.1 := by
    obtain ⟨v,e,h⟩ := one w
    rcases low_or v.2.1 with k|k
    · exact ⟨v,e,h,k⟩
    · exact ⟨turnAll (false,true,false) v,((fold_eq _ _).mpr ⟨_,rfl⟩).symm.trans e,h,k⟩
  obtain ⟨v,e,h,k⟩ := two w
  have three : ∃ v, foldWheel v = foldWheel w ∧ Low v.1 ∧ Low v.2.1 ∧ Low v.2.2 := by
    rcases low_or v.2.2 with l|l
    · exact ⟨v,e,h,k,l⟩
    · exact ⟨turnAll (false,false,true) v,((fold_eq _ _).mpr ⟨_,rfl⟩).symm.trans e,low_turn h,k,l⟩
  obtain ⟨v,e,⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩⟩ := three
  refine ⟨(a,b,c),Eq.trans ?_ e⟩
  exact congrArg foldWheel (Prod.ext ha (Prod.ext hb hc))

/-- The point of the assembled space represented by a point of the cube. -/
def flipPoint (p : Room) : example_10_19 := Quotient.mk (Relation.EqvGen.setoid CyclicFlip) p

lemma flip_quotient : IsQuotientMap flipPoint := isQuotientMap_quotient_mk'

def compare : example_10_19 → Folded := Quotient.lift cubeFold fun _ _ h => flip_matched h

lemma compare_homeo : IsHomeomorph compare := by
  haveI : CompactSpace example_10_19 := flip_quotient.surjective.compactSpace flip_quotient.continuous
  refine isHomeomorph_iff_continuous_bijective.mpr
    ⟨flip_quotient.continuous_iff.mpr cube_cont,?_,?_⟩
  · intro a b h
    obtain ⟨p,rfl⟩ := flip_quotient.surjective a
    obtain ⟨q,rfl⟩ := flip_quotient.surjective b
    exact Quotient.sound (s := Relation.EqvGen.setoid CyclicFlip) (flip_exact p q h)
  · intro f
    obtain ⟨p,rfl⟩ := cube_surj f
    exact ⟨flipPoint p,rfl⟩

/-- The cyclically flipped cube is the three-torus modulo its eight symmetries. -/
def flipped_torus : example_10_19 ≃ₜ Folded := compare_homeo.homeomorph

lemma flipped_torus_point (p) : flipped_torus (flipPoint p) = cubeFold p := rfl

instance flipped_hausdorff : T2Space example_10_19 := flipped_torus.isEmbedding.t2Space
instance flipped_compact : CompactSpace example_10_19 := flipped_torus.symm.compactSpace

/-! ### A folded ball around the displayed vertex -/

/-- The common image of the four corners. -/
def vertex : example_10_19 := flipPoint (0,0,0)

def triple : Point 3 ≃ₜ ℝ × ℝ × ℝ where
  toFun v := (v 0,v 1,v 2)
  invFun p := !₂[p.1,p.2.1,p.2.2]
  left_inv v := by ext i; fin_cases i <;> rfl
  right_inv p := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Coordinates around the vertex; opposite vectors name the same point. -/
def around (v : Point 3) : example_10_19 := flipped_torus.symm (foldWheel (wrap (triple v)))

lemma around_cont : Continuous around :=
  flipped_torus.symm.continuous.comp
    (fold_quotient.continuous.comp (wrap_cont.comp triple.continuous))

lemma up_open : IsOpenMap up :=
  isLocalHomeomorph_circleExp.isOpenMap.comp (Homeomorph.mulLeft₀ Real.pi Real.pi_ne_zero).isOpenMap

lemma around_open : IsOpenMap around :=
  flipped_torus.symm.isOpenMap.comp (fold_open.comp
    ((up_open.prodMap (up_open.prodMap up_open)).comp triple.isOpenMap))

lemma around_zero : around 0 = vertex := by
  refine flipped_torus.symm_apply_eq.mpr ?_
  change _ = foldWheel _
  congr 1

lemma coordinate_small {v : Point 3} {R : ℝ} (h : v ∈ ball 0 R) (i) : |v i| < R :=
  (PiLp.norm_apply_le v i).trans_lt (mem_ball_zero_iff.mp h)

lemma near_turn {s t : Bool} {x y : ℝ} (hx : |x| < 1/2) (hy : |y| < 1/2)
    (h : up y = act s t (up x)) : t = false ∧ y = if s then -x else x := by
  rw [act_up,up_eq] at h
  obtain ⟨m,hm⟩ := h
  have hx := abs_lt.mp hx
  have hy := abs_lt.mp hy
  have pin (a b : ℤ) (h1 : (a:ℝ) < m) (h2 : (m:ℝ) < b) : a < m ∧ m < b :=
    ⟨by exact_mod_cast h1,by exact_mod_cast h2⟩
  cases s <;> cases t <;> simp only [shiftOne,if_true,if_false,Bool.false_eq_true] at hm ⊢
  · have := pin (-1) 1 (by push_cast; linarith) (by push_cast; linarith)
    obtain rfl : m = 0 := by omega
    push_cast at hm; exact ⟨trivial,by linarith⟩
  · have := pin (-1) 0 (by push_cast; linarith) (by push_cast; linarith)
    omega
  · have := pin (-1) 1 (by push_cast; linarith) (by push_cast; linarith)
    obtain rfl : m = 0 := by omega
    push_cast at hm; exact ⟨trivial,by linarith⟩
  · have := pin (-1) 0 (by push_cast; linarith) (by push_cast; linarith)
    omega

lemma wrap_neg (x y z : ℝ) : wrap (-x,-y,-z) = turnAll (true,true,true) (wrap (x,y,z)) := by
  simp only [wrap,up_neg]; rfl

/-- Within half a unit, only opposite vectors are identified. -/
theorem around_fiber {v w : Point 3} (hv : v ∈ ball 0 (1/2)) (hw : w ∈ ball 0 (1/2)) :
    around v = around w ↔ w = v ∨ w = -v := by
  rw [around,around,flipped_torus.symm.injective.eq_iff]
  constructor
  · intro h
    obtain ⟨⟨a,b,c⟩,h⟩ := (fold_eq _ _).mp h
    have h1 := near_turn (coordinate_small hv 0) (coordinate_small hw 0) (congrArg Prod.fst h)
    have h2 := near_turn (coordinate_small hv 1) (coordinate_small hw 1)
      (congrArg (fun p : Wheel => p.2.1) h)
    have h3 := near_turn (coordinate_small hv 2) (coordinate_small hw 2)
      (congrArg (fun p : Wheel => p.2.2) h)
    cases a <;> cases b <;> cases c <;> simp at h1 h2 h3
    · left; ext i; fin_cases i
      exacts [h1,h2,h3]
    · right; ext i; fin_cases i
      exacts [h1,h2,h3]
  · rintro (rfl|rfl)
    · rfl
    · exact (fold_eq _ _).mpr ⟨(true,true,true),wrap_neg (v 0) (v 1) (v 2)⟩

/-- The vertex has no ball neighborhood. -/
theorem vertex_not_round : ¬ RoundAt 3 vertex := by
  let u := OpenPartialHomeomorph.univBall (0 : Point 3) (1/2)
  have hu : IsOpenEmbedding u :=
    u.to_isOpenEmbedding (OpenPartialHomeomorph.univBall_source _ _)
  have u0 : u 0 = 0 := OpenPartialHomeomorph.univBall_apply_zero _ _
  have un (v) : u (-v) = -u v := by
    change OpenPartialHomeomorph.univBall (0 : Point 3) (1/2) (-v) =
      -OpenPartialHomeomorph.univBall (0 : Point 3) (1/2) v
    rw [OpenPartialHomeomorph.univBall,dif_pos (by norm_num : (0:ℝ) < 1/2)]
    simp [OpenPartialHomeomorph.univUnitBall_apply]
  have small (v) : u v ∈ ball (0 : Point 3) (1/2) := by
    have := u.map_source ((OpenPartialHomeomorph.univBall_source (0 : Point 3) (1/2)).symm ▸ mem_univ v)
    rwa [OpenPartialHomeomorph.univBall_target _ (by norm_num)] at this
  have h := apex_not_round (F := around ∘ u) (around_cont.comp hu.continuous)
    (around_open.comp hu.isOpenMap) (fun v w => by
      refine (around_fiber (small v) (small w)).trans ?_
      rw [← un,hu.injective.eq_iff,hu.injective.eq_iff])
  rwa [comp_apply,u0,around_zero] at h

/-- The assembled space is not a three-manifold. -/
theorem flipped_not_manifold : ¬ Manifold 3 example_10_19 := fun h => vertex_not_round (h.2 _)

/-! ### The four corner pieces -/

/-- The corners `P₁`, `P₂`, `P₃`, `P₄`, in unit-cube coordinates. -/
def fourCorners : Set (ℝ × ℝ × ℝ) := {(1,0,1),(0,1,1),(0,0,0),(1,1,0)}

/-- The pieces cut off the four corners by balls of radius `r`. -/
def cornerPieces (r : ℝ) : Set Room :=
  {p | ∃ c ∈ fourCorners,
    (p.1.val-c.1)^2+(p.2.1.val-c.2.1)^2+(p.2.2.val-c.2.2)^2 ≤ r^2}

lemma fold_x (x y z : ℝ) : foldWheel (wrap (1+x,1-y,z)) = foldWheel (wrap (x,y,z)) := by
  refine ((fold_eq _ _).mpr ⟨(true,false,false),?_⟩).symm
  simp only [wrap,turnAll,act_up]; simp [shiftOne]; constructor <;> congr 1 <;> ring
lemma fold_y (x y z : ℝ) : foldWheel (wrap (x,1+y,1-z)) = foldWheel (wrap (x,y,z)) := by
  refine ((fold_eq _ _).mpr ⟨(false,true,false),?_⟩).symm
  simp only [wrap,turnAll,act_up]; simp [shiftOne]; constructor <;> congr 1 <;> ring
lemma fold_z (x y z : ℝ) : foldWheel (wrap (1-x,y,1+z)) = foldWheel (wrap (x,y,z)) := by
  refine ((fold_eq _ _).mpr ⟨(false,false,true),?_⟩).symm
  simp only [wrap,turnAll,act_up]; simp [shiftOne]; constructor <;> congr 1 <;> ring
lemma fold_neg (x y z : ℝ) : foldWheel (wrap (-x,-y,-z)) = foldWheel (wrap (x,y,z)) :=
  ((fold_eq _ _).mpr ⟨_,wrap_neg x y z⟩).symm

lemma in_closed {x y z r : ℝ} (r0 : 0 ≤ r) :
    triple.symm (x,y,z) ∈ closedBall (0 : Point 3) r ↔ x^2+y^2+z^2 ≤ r^2 := by
  rw [mem_closedBall_zero_iff,← abs_of_nonneg r0,← abs_norm,← sq_le_sq,EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_three]
  simp [triple]

lemma around_triple (x y z : ℝ) :
    around (triple.symm (x,y,z)) = flipped_torus.symm (foldWheel (wrap (x,y,z))) := by
  rw [around,triple.apply_symm_apply]

lemma corner_near {r : ℝ} (x y z : ℝ) (s : x^2+y^2+z^2 ≤ r^2) (bx : -(1/2) < x ∧ x < 1/2)
      (bY : -(1/2) < y ∧ y < 1/2) (bz : -(1/2) < z ∧ z < 1/2) (h : 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∨
        0 ≤ x ∧ 0 ≤ y ∧ z ≤ 0 ∨ 0 ≤ x ∧ y ≤ 0 ∧ 0 ≤ z ∨ x ≤ 0 ∧ 0 ≤ y ∧ 0 ≤ z) :
      ∃ a b c : ℝ, (0 ≤ a ∧ a ≤ 1) ∧ (0 ≤ b ∧ b ≤ 1) ∧ (0 ≤ c ∧ c ≤ 1) ∧
        foldWheel (wrap (a,b,c)) = foldWheel (wrap (x,y,z)) ∧
        ∃ k ∈ fourCorners, (a-k.1)^2+(b-k.2.1)^2+(c-k.2.2)^2 ≤ r^2 := by
  have c1 : ((1:ℝ),(0:ℝ),(1:ℝ)) ∈ fourCorners := by simp [fourCorners]
  have c2 : ((0:ℝ),(1:ℝ),(1:ℝ)) ∈ fourCorners := by simp [fourCorners]
  have c3 : ((0:ℝ),(0:ℝ),(0:ℝ)) ∈ fourCorners := by simp [fourCorners]
  have c4 : ((1:ℝ),(1:ℝ),(0:ℝ)) ∈ fourCorners := by simp [fourCorners]
  rcases h with ⟨h1,h2,h3⟩|⟨h1,h2,h3⟩|⟨h1,h2,h3⟩|⟨h1,h2,h3⟩
  · exact ⟨x,y,z,by constructor <;> linarith,by constructor <;> linarith,
      by constructor <;> linarith,rfl,_,c3,by dsimp only; nlinarith⟩
  · exact ⟨1-x,y,1+z,by constructor <;> linarith,by constructor <;> linarith,
      by constructor <;> linarith,fold_z x y z,_,c1,by dsimp only; nlinarith⟩
  · exact ⟨x,1+y,1-z,by constructor <;> linarith,by constructor <;> linarith,
      by constructor <;> linarith,fold_y x y z,_,c2,by dsimp only; nlinarith⟩
  · exact ⟨1+x,1-y,z,by constructor <;> linarith,by constructor <;> linarith,
      by constructor <;> linarith,fold_x x y z,_,c4,by dsimp only; nlinarith⟩

lemma sign_cases (x y z : ℝ) : (0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∨
        0 ≤ x ∧ 0 ≤ y ∧ z ≤ 0 ∨ 0 ≤ x ∧ y ≤ 0 ∧ 0 ≤ z ∨ x ≤ 0 ∧ 0 ≤ y ∧ 0 ≤ z) ∨
      (0 ≤ -x ∧ 0 ≤ -y ∧ 0 ≤ -z ∨
        0 ≤ -x ∧ 0 ≤ -y ∧ -z ≤ 0 ∨ 0 ≤ -x ∧ -y ≤ 0 ∧ 0 ≤ -z ∨ -x ≤ 0 ∧ 0 ≤ -y ∧ 0 ≤ -z) := by
  simp only [Left.nonneg_neg_iff,Left.neg_nonpos_iff]
  rcases le_total 0 x with h|h <;> rcases le_total 0 y with k|k <;>
    rcases le_total 0 z with l|l <;> tauto

/-- The four corner pieces are assembled exactly as the folded ball. -/
theorem corner_pieces {r : ℝ} (r0 : 0 < r) (r1 : r < 1/2) :
    flipPoint '' cornerPieces r = around '' closedBall 0 r := by
  apply Subset.antisymm
  · rintro _ ⟨⟨x,y,z⟩,⟨c,hc,h⟩,rfl⟩
    have go (a b c : ℝ) (e : foldWheel (wrap (a,b,c)) = foldWheel (wrap (x.val,y.val,z.val)))
        (s : a^2+b^2+c^2 ≤ r^2) : flipPoint (x,y,z) ∈ around '' closedBall 0 r := by
      refine ⟨triple.symm (a,b,c),(in_closed r0.le).mpr s,?_⟩
      rw [around_triple,e]
      exact flipped_torus.symm_apply_eq.mpr rfl
    dsimp only at h
    rcases hc with rfl|rfl|rfl|rfl <;> dsimp only at h
    · refine go (1-x) y (z-1) ?_ (by nlinarith)
      rw [← fold_z]; congr 3 <;> ring_nf
    · refine go x (y-1) (1-z) ?_ (by nlinarith)
      rw [← fold_y]; congr 3 ; ring_nf
    · exact go x y z rfl (by nlinarith)
    · refine go (x-1) (1-y) z ?_ (by nlinarith)
      rw [← fold_x]; congr 3 <;> ring_nf
  · rintro _ ⟨v,hv,rfl⟩
    obtain ⟨⟨x,y,z⟩,rfl⟩ := triple.symm.surjective v
    have s := (in_closed r0.le).mp hv
    rw [around_triple]
    have bx : |x| < 1/2 := abs_lt_of_sq_lt_sq' (by nlinarith [sq_nonneg y,sq_nonneg z]) (by norm_num) |> abs_lt.mpr
    have bY : |y| < 1/2 := abs_lt_of_sq_lt_sq' (by nlinarith [sq_nonneg x,sq_nonneg z]) (by norm_num) |> abs_lt.mpr
    have bz : |z| < 1/2 := abs_lt_of_sq_lt_sq' (by nlinarith [sq_nonneg x,sq_nonneg y]) (by norm_num) |> abs_lt.mpr
    rw [abs_lt] at bx bY bz
    have go (a b c : ℝ) (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) (hc : 0 ≤ c ∧ c ≤ 1)
        (e : foldWheel (wrap (a,b,c)) = foldWheel (wrap (x,y,z)))
        (d : ∃ k ∈ fourCorners, (a-k.1)^2+(b-k.2.1)^2+(c-k.2.2)^2 ≤ r^2) :
        flipped_torus.symm (foldWheel (wrap (x,y,z))) ∈ flipPoint '' cornerPieces r := by
      refine ⟨(⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩),d,?_⟩
      rw [← e]
      exact (flipped_torus.symm_apply_eq.mpr rfl).symm
    have all := @corner_near r
    have signs := sign_cases x y z
    rcases signs with h|h
    · obtain ⟨a,b,c,ha,hb,hc,e,d⟩ := all x y z s bx bY bz h
      exact go a b c ha hb hc e d
    · obtain ⟨a,b,c,ha,hb,hc,e,d⟩ := all (-x) (-y) (-z) (by nlinarith)
        (by constructor <;> linarith) (by constructor <;> linarith) (by constructor <;> linarith) h
      exact go a b c ha hb hc (e.trans (fold_neg x y z)) d

/-- The four corner pieces form a neighborhood of the vertex whose frontier, the link of the
vertex, is a projective plane. -/
theorem vertex_link {r : ℝ} (r0 : 0 < r) (r1 : r < 1/2) :
    vertex ∈ interior (flipPoint '' cornerPieces r) ∧
      Nonempty (↥(frontier (flipPoint '' cornerPieces r)) ≃ₜ ProjectivePlane) := by
  have f := folded_frontier r0 r1 around_cont around_open fun v hv w hw => around_fiber hv hw
  rw [corner_pieces r0 r1]
  refine ⟨around_zero ▸ f.1,?_⟩
  rw [f.2]
  have sub : sphere (0 : Point 3) r ⊆ ball 0 (1/2) := sphere_subset_ball r1
  exact folded_sphere r0 around_cont fun v hv w hw => around_fiber (sub hv) (sub hw)

end
end Kinsey.TopologyOfSurfaces.Chapter10
