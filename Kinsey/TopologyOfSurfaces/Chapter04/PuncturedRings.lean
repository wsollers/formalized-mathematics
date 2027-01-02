import Kinsey.TopologyOfSurfaces.Chapter04.Compact
import Mathlib.Analysis.Complex.Norm
import Mathlib.Topology.LocallyFinite

/-! Figure 4.44. Infinitely many rings of eight triangles fill a round
plane region with its center removed. -/

namespace Kinsey.TopologyOfSurfaces.Chapter04.Rings
open Set Function
noncomputable section

/-- A corner lies on one of the two axes, on one side of the center, and on
a numbered ring. -/
abbrev Corner := (Bool × Bool) × ℤ

/-- A triangle lies in a quarter, given by two signs, between ring `n` and
ring `n+1`. The last entry says which ring carries one of its sides. -/
abbrev Tile := (Bool × Bool) × ℤ × Bool

def sign (a : Bool) : ℝ := if a then 1 else -1

def spot (v : Corner) : ℝ × ℝ × ℝ :=
  (if v.1.1 then 0 else sign v.1.2,if v.1.1 then sign v.1.2 else 0,v.2)

def third (i : Tile) : Corner :=
  if i.2.2 then ((false,i.1.1),i.2.1+1) else ((true,i.1.2),i.2.1)

def corners (i : Tile) : Finset Corner :=
  {((false,i.1.1),i.2.1),((true,i.1.2),i.2.1+1),third i}

lemma corners_three (i : Tile) : (corners i).card = 3 := by
  obtain ⟨⟨a,b⟩,n,c⟩ := i
  cases c <;> simp [corners,third,Finset.card_insert_of_notMem]

lemma mem_corners (i : Tile) (v : Corner) : v ∈ corners i ↔
    v = ((false,i.1.1),i.2.1) ∨ v = ((true,i.1.2),i.2.1+1) ∨ v = third i := by
  simp [corners]

lemma corners_unique : Injective corners := by
  rintro ⟨⟨a,b⟩,n,c⟩ ⟨⟨a',b'⟩,n',c'⟩ h
  have k := fun v => (mem_corners ((a,b),n,c) v).symm.trans ((by rw [h] : _ ↔ _).trans (mem_corners ((a',b'),n',c') v))
  have k1 := k ((false,a),n)
  have k2 := k ((true,b),n+1)
  have k3 := k ((false,a'),n')
  have k4 := k ((true,b'),n'+1)
  have k5 := k (third ((a,b),n,c))
  have k6 := k (third ((a',b'),n',c'))
  cases c <;> cases c' <;> simp [third] at k1 k2 k3 k4 k5 k6 ⊢ <;> grind

/-- The point with given barycentric weights. -/
def mean {s : Finset Corner} (p : Face s) : ℝ × ℝ × ℝ := ∑ v ∈ s, weight p v • spot v

lemma weight_zero {s : Finset Corner} (p : Face s) {v : Corner} (h : v ∉ s) : weight p v = 0 :=
  dif_neg h

lemma weight_pos {s : Finset Corner} (p : Face s) (v : Corner) : 0 ≤ weight p v := by
  unfold weight; split_ifs with h
  · exact p.2.1 _
  · rfl

lemma weight_one {s : Finset Corner} (p : Face s) : ∑ v ∈ s, weight p v = 1 := by
  rw [← Finset.sum_coe_sort,← p.2.2]
  exact Finset.sum_congr rfl fun v _ => dif_pos v.2

lemma mean_cont {s : Finset Corner} : Continuous (mean : Face s → _) := by
  refine continuous_finsetSum _ fun v hv => ?_
  suffices Continuous fun p : Face s => weight p v from this.smul continuous_const
  have : (fun p : Face s => weight p v) = fun p => p.val ⟨v,hv⟩ := funext fun p => dif_pos hv
  rw [this]
  exact (continuous_apply _).comp continuous_subtype_val

lemma mean_congr {s t : Finset Corner} (p : Face s) (q : Face t) (h : weight p = weight q) :
    mean p = mean q := by
  have a : mean p = ∑ v ∈ s ∪ t, weight p v • spot v :=
    Finset.sum_subset Finset.subset_union_left fun v _ hv => by rw [weight_zero p hv,zero_smul]
  have b : mean q = ∑ v ∈ s ∪ t, weight q v • spot v :=
    Finset.sum_subset Finset.subset_union_right fun v _ hv => by rw [weight_zero q hv,zero_smul]
  rw [a,b,h]

/-- The four weights that a tile can use; one of the middle two is zero. -/
structure Parts (i : Tile) (p : Face (corners i)) (u : Fin 4 → ℝ) : Prop where
  low : u 0 = weight p ((false,i.1.1),i.2.1)
  lift : u 1 = weight p ((false,i.1.1),i.2.1+1)
  base : u 2 = weight p ((true,i.1.2),i.2.1)
  high : u 3 = weight p ((true,i.1.2),i.2.1+1)
  off : if i.2.2 then u 2 = 0 else u 1 = 0
  nonneg : ∀ k, 0 ≤ u k
  one : u 0 + u 1 + u 2 + u 3 = 1
  across : (mean p).1 = sign i.1.1 * (u 0 + u 1)
  up : (mean p).2.1 = sign i.1.2 * (u 2 + u 3)
  deep : (mean p).2.2 = i.2.1 + (u 1 + u 3)

lemma parts (i : Tile) (p : Face (corners i)) : ∃ u, Parts i p u := by
  refine ⟨![weight p ((false,i.1.1),i.2.1),weight p ((false,i.1.1),i.2.1+1),
    weight p ((true,i.1.2),i.2.1),weight p ((true,i.1.2),i.2.1+1)],?_⟩
  have h1 := weight_one p
  have off : ∀ v, v ∉ corners i → weight p v = 0 := fun v => weight_zero p
  have ps := weight_pos p
  have hm : mean p = ∑ v ∈ corners i, weight p v • spot v := rfl
  obtain ⟨⟨a,b⟩,n,c⟩ := i
  cases c
  · have z := off ((false,a),n+1) (by simp [mem_corners,third])
    have e : ∀ f : Corner → ℝ × ℝ × ℝ, ∑ v ∈ corners ((a,b),n,false), f v =
        f ((false,a),n) + (f ((true,b),n+1) + f ((true,b),n)) := fun f => by
      simp [corners,third,Finset.sum_insert]
    have e' : ∀ f : Corner → ℝ, ∑ v ∈ corners ((a,b),n,false), f v =
        f ((false,a),n) + (f ((true,b),n+1) + f ((true,b),n)) := fun f => by
      simp [corners,third,Finset.sum_insert]
    rw [e] at hm
    rw [e'] at h1
    refine ⟨rfl,rfl,rfl,rfl,?_,?_,?_,?_,?_,?_⟩
    · simpa using z
    · intro k; fin_cases k <;> exact ps _
    · simp only [Matrix.cons_val]; linarith
    · rw [hm]; simp [spot,z]; ring
    · rw [hm]; simp [spot]; ring
    · rw [hm]; simp [spot,z]; linear_combination (n:ℝ) * h1
  · have z := off ((true,b),n) (by simp [mem_corners,third])
    have e : ∀ f : Corner → ℝ × ℝ × ℝ, ∑ v ∈ corners ((a,b),n,true), f v =
        f ((false,a),n) + (f ((true,b),n+1) + f ((false,a),n+1)) := fun f => by
      simp [corners,third,Finset.sum_insert]
    have e' : ∀ f : Corner → ℝ, ∑ v ∈ corners ((a,b),n,true), f v =
        f ((false,a),n) + (f ((true,b),n+1) + f ((false,a),n+1)) := fun f => by
      simp [corners,third,Finset.sum_insert]
    rw [e] at hm
    rw [e'] at h1
    refine ⟨rfl,rfl,rfl,rfl,?_,?_,?_,?_,?_,?_⟩
    · simpa using z
    · intro k; fin_cases k <;> exact ps _
    · simp only [Matrix.cons_val]; linarith
    · rw [hm]; simp [spot]; ring
    · rw [hm]; simp [spot,z]; ring
    · rw [hm]; simp [spot,z]; linear_combination (n:ℝ) * h1

/-- How much of a unit mass lies beyond ring `m`. -/
def beyond (h : ℝ) (m : ℤ) : ℝ := max 0 (min 1 (h-m))

/-- The weights, read from the point alone. -/
def recover (x : ℝ × ℝ × ℝ) (v : Corner) : ℝ :=
  if v.1.1 then
    min (beyond x.2.2 (v.2-1)) (max 0 (sign v.1.2 * x.2.1)) -
      min (beyond x.2.2 v.2) (max 0 (sign v.1.2 * x.2.1))
  else
    min (max 0 (sign v.1.2 * x.1)) (max 0 (beyond x.2.2 (v.2-1) - |x.2.1|)) -
      min (max 0 (sign v.1.2 * x.1)) (max 0 (beyond x.2.2 v.2 - |x.2.1|))

lemma sign_same (a : Bool) (t : ℝ) : sign a * (sign a * t) = t := by
  cases a <;> simp [sign]
lemma sign_other {a b : Bool} (h : a ≠ b) (t : ℝ) : sign a * (sign b * t) = -t := by
  cases a <;> cases b <;> simp_all [sign]
lemma sign_abs (a : Bool) {t : ℝ} (h : 0 ≤ t) : |sign a * t| = t := by
  cases a <;> simp [sign,abs_of_nonneg h]

section Numbers
variable {a b c d : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) (c0 : 0 ≤ c) (d0 : 0 ≤ d)
  (one : a+b+c+d = 1) (off : b = 0 ∨ c = 0)
include a0 b0 c0 d0 one off

lemma number_low : a = min (max 0 (a+b)) (max 0 (1-(c+d))) - min (max 0 (a+b)) (max 0 (b+d-(c+d))) := by
  rw [max_eq_right (by linarith : 0 ≤ a+b),max_eq_right (by linarith : 0 ≤ 1-(c+d)),
    min_eq_left (by linarith)]
  rcases off with rfl | rfl
  · rw [max_eq_left (by linarith),min_eq_right (by linarith)]; ring
  · rw [max_eq_right (by linarith),min_eq_right (by linarith)]; ring

lemma number_lift : b = min (max 0 (a+b)) (max 0 (b+d-(c+d))) - min (max 0 (a+b)) (max 0 (0-(c+d))) := by
  rw [max_eq_right (by linarith : 0 ≤ a+b),max_eq_left (by linarith : 0-(c+d) ≤ 0),
    min_eq_right (by linarith : 0 ≤ a+b)]
  rcases off with rfl | rfl
  · rw [max_eq_left (by linarith),min_eq_right (by linarith)]; ring
  · rw [max_eq_right (by linarith),min_eq_right (by linarith)]; ring

lemma number_base : c = min 1 (max 0 (c+d)) - min (b+d) (max 0 (c+d)) := by
  rw [max_eq_right (by linarith : 0 ≤ c+d),min_eq_right (by linarith : c+d ≤ 1)]
  rcases off with rfl | rfl
  · rw [min_eq_left (by linarith)]; ring
  · rw [min_eq_right (by linarith)]; ring

lemma number_high : d = min (b+d) (max 0 (c+d)) - min 0 (max 0 (c+d)) := by
  rw [max_eq_right (by linarith : 0 ≤ c+d),min_eq_left (by linarith : 0 ≤ c+d)]
  rcases off with rfl | rfl
  · rw [min_eq_left (by linarith)]; ring
  · rw [min_eq_right (by linarith)]; ring
end Numbers

lemma beyond_big {n m : ℤ} {t : ℝ} (h0 : 0 ≤ t) (h : m < n) : beyond (n+t) m = 1 := by
  have : (m:ℝ)+1 ≤ n := by exact_mod_cast h
  unfold beyond; rw [min_eq_left (by linarith),max_eq_right (by norm_num)]
lemma beyond_mid {n : ℤ} {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : beyond (n+t) n = t := by
  unfold beyond; rw [min_eq_right (by linarith),max_eq_right (by linarith)]; ring
lemma beyond_none {n m : ℤ} {t : ℝ} (h1 : t ≤ 1) (h : n < m) : beyond (n+t) m = 0 := by
  have : (n:ℝ)+1 ≤ m := by exact_mod_cast h
  unfold beyond; exact max_eq_left ((min_le_right _ _).trans (by linarith))

lemma recover_far (x : ℝ × ℝ × ℝ) (v : Corner)
    (h : beyond x.2.2 (v.2-1) = beyond x.2.2 v.2) : recover x v = 0 := by
  unfold recover; rw [h,sub_self,sub_self,ite_self]

lemma recover_wrong (x : ℝ × ℝ × ℝ) (v : Corner)
    (h : sign v.1.2 * (if v.1.1 then x.2.1 else x.1) ≤ 0) : recover x v = 0 := by
  have b : ∀ m, 0 ≤ beyond x.2.2 m := fun m => le_max_left _ _
  unfold recover
  split_ifs at h ⊢
  · rw [max_eq_left h,min_eq_right (b _),min_eq_right (b _),sub_self]
  · rw [max_eq_left h,min_eq_left (le_max_left _ _),min_eq_left (le_max_left _ _),sub_self]

/-- The weights depend only on the point, not on the tile used to reach it. -/
lemma recovered (i : Tile) (p : Face (corners i)) : weight p = recover (mean p) := by
  obtain ⟨u,P⟩ := parts i p
  obtain ⟨⟨a,b⟩,n,c⟩ := i
  have n0 := P.nonneg 0
  have n1 := P.nonneg 1
  have n2 := P.nonneg 2
  have n3 := P.nonneg 3
  have one := P.one
  have off : u 1 = 0 ∨ u 2 = 0 := by
    have := P.off
    cases c
    · exact Or.inl (by simpa using this)
    · exact Or.inr (by simpa using this)
  have t0 : 0 ≤ u 1 + u 3 := by linarith
  have t1 : u 1 + u 3 ≤ 1 := by linarith
  have across : (mean p).1 = sign a * (u 0 + u 1) := P.across
  have up : (mean p).2.1 = sign b * (u 2 + u 3) := P.up
  have deep : (mean p).2.2 = n + (u 1 + u 3) := P.deep
  have l1 : u 0 = weight p ((false,a),n) := P.low
  have l2 : u 1 = weight p ((false,a),n+1) := P.lift
  have l3 : u 2 = weight p ((true,b),n) := P.base
  have l4 : u 3 = weight p ((true,b),n+1) := P.high
  have side : |sign b * (u 2 + u 3)| = u 2 + u 3 := sign_abs b (by linarith)
  have back : ((n+1 : ℤ) : ℤ) - 1 = n := by ring
  funext ⟨⟨q,s⟩,m⟩
  have far : ∀ v, v ∉ corners ((a,b),n,c) → weight p v = 0 := fun v => weight_zero p
  by_cases hm : m = n ∨ m = n+1
  · by_cases hs : s = if q then b else a
    · cases q
      · obtain rfl : s = a := by simpa using hs
        rcases hm with rfl | rfl
        · rw [← l1]
          simp only [recover,across,up,deep,side,sign_same,beyond_mid t0 t1,
            beyond_big t0 (by omega : m-1 < m),Bool.false_eq_true,if_false]
          exact number_low n0 n1 n2 n3 one off
        · rw [← l2]
          simp only [recover,across,up,deep,side,sign_same,back,beyond_mid t0 t1,
            beyond_none t1 (by omega : n < n+1),Bool.false_eq_true,if_false]
          exact number_lift n0 n1 n2 n3 one off
      · obtain rfl : s = b := by simpa using hs
        rcases hm with rfl | rfl
        · rw [← l3]
          simp only [recover,up,deep,sign_same,beyond_mid t0 t1,
            beyond_big t0 (by omega : m-1 < m),if_true]
          exact number_base n0 n1 n2 n3 one off
        · rw [← l4]
          simp only [recover,up,deep,sign_same,back,beyond_mid t0 t1,
            beyond_none t1 (by omega : n < n+1),if_true]
          exact number_high n0 n1 n2 n3 one off
    · rw [far _ (by cases c <;> cases q <;> simp_all [mem_corners,third]),recover_wrong]
      cases q
      · have : s ≠ a := by simpa using hs
        simp only [across,sign_other this,Bool.false_eq_true,if_false]; linarith
      · have : s ≠ b := by simpa using hs
        simp only [up,sign_other this,if_true]; linarith
  · push Not at hm
    rw [far _ (by
      rw [mem_corners]
      have h1 := hm.1
      have h2 := hm.2
      rintro (h | h | h)
      · exact h1 (congrArg Prod.snd h)
      · exact h2 (congrArg Prod.snd h)
      · have := congrArg Prod.snd h
        cases c
        · exact h1 this
        · exact h2 this),recover_far]
    simp only [deep]
    rcases lt_or_gt_of_ne hm.1 with h | h
    · rw [beyond_big t0 h,beyond_big t0 (by omega)]
    · rw [beyond_none t1 h,beyond_none t1 (by have := hm.2; omega)]

lemma mean_iff (i j : Tile) (p : Face (corners i)) (q : Face (corners j)) :
    mean p = mean q ↔ weight p = weight q :=
  ⟨fun h => by rw [recovered i p,recovered j q,h],mean_congr p q⟩

/-- The taxicab length, equal to one on the square through the four directions. -/
def width (z : ℂ) : ℝ := |z.re| + |z.im|

lemma width_pos {z : ℂ} (h : z ≠ 0) : 0 < width z := by
  unfold width
  by_contra! a
  have := abs_nonneg z.re
  have := abs_nonneg z.im
  exact h (Complex.ext (abs_eq_zero.mp (by linarith)) (abs_eq_zero.mp (by linarith)))

lemma width_mul {t : ℝ} (h : 0 ≤ t) (z : ℂ) : width (t * z) = t * width z := by
  simp [width,abs_mul,abs_of_nonneg h]; ring

/-- The direction part of the position, before it is moved to a circle. -/
def heading {s : Finset Corner} (p : Face s) : ℂ := ⟨(mean p).1,(mean p).2.1⟩
def height {s : Finset Corner} (p : Face s) : ℝ := (mean p).2.2

lemma heading_width (i : Tile) (p : Face (corners i)) : width (heading p) = 1 := by
  obtain ⟨u,P⟩ := parts i p
  have a := P.nonneg 0
  have b := P.nonneg 1
  have c := P.nonneg 2
  have d := P.nonneg 3
  simp only [width,heading,P.across,P.up]
  rw [sign_abs _ (by linarith),sign_abs _ (by linarith)]
  linarith [P.one]

lemma heading_ne (i : Tile) (p : Face (corners i)) : heading p ≠ 0 := fun h => by
  have := heading_width i p
  rw [h] at this
  simp [width] at this

lemma height_range (i : Tile) (p : Face (corners i)) :
    (i.2.1:ℝ) ≤ height p ∧ height p ≤ i.2.1 + 1 := by
  obtain ⟨u,P⟩ := parts i p
  have a := P.nonneg 0
  have b := P.nonneg 1
  have c := P.nonneg 2
  have d := P.nonneg 3
  have := P.one
  simp only [height,P.deep]
  constructor <;> linarith

/-- Every direction and height is reached by some tile. -/
lemma mean_onto (w : ℂ) (h : ℝ) (hw : width w = 1) :
    ∃ (i : Tile) (p : Face (corners i)), i.2.1 = ⌊h⌋ ∧ heading p = w ∧ height p = h := by
  have pick (t : ℝ) : ∃ a, sign a * |t| = t := by
    rcases le_total 0 t with k | k
    · exact ⟨true,by simp [sign,abs_of_nonneg k]⟩
    · exact ⟨false,by simp [sign,abs_of_nonpos k]⟩
  obtain ⟨a,ha⟩ := pick w.re
  obtain ⟨b,hb⟩ := pick w.im
  have t0 := Int.fract_nonneg h
  have t1 := (Int.fract_lt_one h).le
  have split := Int.floor_add_fract h
  set n := ⌊h⌋
  set t := Int.fract h
  have x0 := abs_nonneg w.re
  have y0 := abs_nonneg w.im
  have one : |w.re| + |w.im| = 1 := hw
  have make (c : Bool) (f : Corner → ℝ) (f0 : ∀ v, 0 ≤ f v)
      (f1 : ∑ v ∈ corners ((a,b),n,c), f v = 1) :
      ∃ p : Face (corners ((a,b),n,c)), ∀ v ∈ corners ((a,b),n,c), weight p v = f v :=
    ⟨⟨fun v => f v,fun v => f0 v,(Finset.sum_coe_sort _ f).trans f1⟩,fun v hv => dif_pos hv⟩
  by_cases k : t ≤ |w.im|
  · obtain ⟨p,hp⟩ := make false (fun v => if v = ((false,a),n) then |w.re| else
      if v = ((true,b),n+1) then t else |w.im| - t)
      (fun v => by split_ifs <;> linarith)
      (by simp [corners,third,Finset.sum_insert]; linarith)
    obtain ⟨u,P⟩ := parts _ p
    have l1 : u 0 = |w.re| := P.low.trans ((hp _ (by simp [mem_corners])).trans (by simp))
    have l3 : u 2 = |w.im| - t := P.base.trans ((hp _ (by simp [mem_corners,third])).trans (by simp))
    have l4 : u 3 = t := P.high.trans ((hp _ (by simp [mem_corners])).trans (by simp))
    have l2 : u 1 = 0 := by simpa using P.off
    refine ⟨((a,b),n,false),p,rfl,?_,?_⟩
    · apply Complex.ext
      · simp only [heading,P.across,l1,l2,add_zero,ha]
      · simp only [heading,P.up,l3,l4,sub_add_cancel,hb]
    · simp only [height,P.deep,l2,l4,zero_add,split]
  · push Not at k
    obtain ⟨p,hp⟩ := make true (fun v => if v = ((false,a),n) then 1-t else
      if v = ((true,b),n+1) then |w.im| else t - |w.im|)
      (fun v => by split_ifs <;> linarith)
      (by simp [corners,third,Finset.sum_insert])
    obtain ⟨u,P⟩ := parts _ p
    have l1 : u 0 = 1-t := P.low.trans ((hp _ (by simp [mem_corners])).trans (by simp))
    have l2 : u 1 = t - |w.im| := P.lift.trans ((hp _ (by simp [mem_corners,third])).trans (by simp))
    have l4 : u 3 = |w.im| := P.high.trans ((hp _ (by simp [mem_corners])).trans (by simp))
    have l3 : u 2 = 0 := by simpa using P.off
    refine ⟨((a,b),n,true),p,rfl,?_,?_⟩
    · apply Complex.ext
      · simp only [heading,P.across,l1,l2]
        rw [show 1 - t + (t - |w.im|) = |w.re| by linarith,ha]
      · simp only [heading,P.up,l3,l4,zero_add,hb]
    · simp only [height,P.deep,l2,l4,sub_add_cancel,split]

/-- Radii for the rings. Ring `n` is the circle of radius `radius n`. -/
structure Spacing (S : Set ℤ) (P : Set ℝ) where
  radius : ℝ → ℝ
  depth : ℝ → ℝ
  pos : ∀ r ∈ P, 0 < r
  out : ∀ n ∈ S, ∀ h : ℝ, n ≤ h → h ≤ n+1 → radius h ∈ P ∧ depth (radius h) = h
  back : ∀ r ∈ P, ⌊depth r⌋ ∈ S ∧ radius (depth r) = r
  radius_cont : ContinuousOn radius {h | ∃ n ∈ S, (n:ℝ) ≤ h ∧ h ≤ n+1}
  depth_cont : ContinuousOn depth P

variable {S : Set ℤ} {P : Set ℝ} (R : Spacing S P)

def place {s : Finset Corner} (p : Face s) : ℂ :=
  (R.radius (height p) / ‖heading p‖ : ℝ) * heading p

lemma radius_mem (i : Tile) (hi : i.2.1 ∈ S) (p : Face (corners i)) :
    R.radius (height p) ∈ P ∧ R.depth (R.radius (height p)) = height p :=
  R.out _ hi _ (height_range i p).1 (height_range i p).2

lemma place_norm (i : Tile) (hi : i.2.1 ∈ S) (p : Face (corners i)) :
    ‖place R p‖ = R.radius (height p) := by
  have a := R.pos _ (radius_mem R i hi p).1
  have b := norm_pos_iff.mpr (heading_ne i p)
  rw [place,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity),div_mul_cancel₀ _ b.ne']

lemma place_cont (i : Tile) (hi : i.2.1 ∈ S) :
    Continuous (place R : Face (corners i) → ℂ) := by
  have m : Continuous (mean : Face (corners i) → _) := mean_cont
  have a : Continuous (height : Face (corners i) → ℝ) := m.snd.snd
  have b : Continuous (heading : Face (corners i) → ℂ) := by
    have : (heading : Face (corners i) → ℂ) =
        fun p => Complex.equivRealProdCLM.symm ((mean p).1,(mean p).2.1) := by
      funext p; apply Complex.ext <;> simp [heading]
    rw [this]
    exact Complex.equivRealProdCLM.symm.continuous.comp (m.fst.prodMk m.snd.fst)
  have c : Continuous fun p : Face (corners i) => R.radius (height p) :=
    R.radius_cont.comp_continuous a fun p => ⟨_,hi,height_range i p⟩
  exact (Complex.continuous_ofReal.comp
    (c.div b.norm fun p => (norm_pos_iff.mpr (heading_ne i p)).ne')).mul b

lemma place_iff (i j : Tile) (hi : i.2.1 ∈ S) (hj : j.2.1 ∈ S)
    (p : Face (corners i)) (q : Face (corners j)) :
    place R p = place R q ↔ weight p = weight q := by
  rw [← mean_iff]
  constructor
  · intro h
    have r : R.radius (height p) = R.radius (height q) := by
      rw [← place_norm R i hi,← place_norm R j hj,h]
    have hh : height p = height q := by
      rw [← (radius_mem R i hi p).2,r,(radius_mem R j hj q).2]
    have a := R.pos _ (radius_mem R i hi p).1
    have b := R.pos _ (radius_mem R j hj q).1
    have a' := norm_pos_iff.mpr (heading_ne i p)
    have b' := norm_pos_iff.mpr (heading_ne j q)
    have w := congrArg width h
    unfold place at w
    rw [width_mul (by positivity),width_mul (by positivity),heading_width i,heading_width j,
      mul_one,mul_one] at w
    have g : heading p = heading q := by
      unfold place at h
      rw [w] at h
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (by positivity)) h
    exact Prod.ext (congrArg Complex.re g) (Prod.ext (congrArg Complex.im g) hh)
  · intro h
    simp only [place,height,heading,h]

lemma place_onto (z : ℂ) (hz : ‖z‖ ∈ P) :
    ∃ (i : Tile) (p : Face (corners i)), i.2.1 = ⌊R.depth ‖z‖⌋ ∧
      height p = R.depth ‖z‖ ∧ place R p = z := by
  have z0 : z ≠ 0 := norm_pos_iff.mp (R.pos _ hz)
  have w0 := width_pos z0
  obtain ⟨i,p,a,b,c⟩ := mean_onto (((width z)⁻¹ : ℝ) * z) (R.depth ‖z‖) (by
    rw [width_mul (by positivity)]; exact inv_mul_cancel₀ w0.ne')
  refine ⟨i,p,a,c,?_⟩
  have n0 := norm_pos_iff.mpr z0
  rw [place,b,c,(R.back _ hz).2,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity),
    ← mul_assoc,← Complex.ofReal_mul]
  rw [show ‖z‖ / ((width z)⁻¹ * ‖z‖) * (width z)⁻¹ = 1 by field_simp,Complex.ofReal_one,one_mul]

/-- The region whose points have their distance from the center in `P`. -/
abbrev Region (P : Set ℝ) := {z : ℂ // ‖z‖ ∈ P}
abbrev Tiles (S : Set ℤ) := {i : Tile // i.2.1 ∈ S}

def tile (i : Tiles S) (p : Face (corners i.1)) : Region P :=
  ⟨place R p,by rw [place_norm R _ i.2]; exact (radius_mem R _ i.2 p).1⟩

lemma tiles_local : LocallyFinite fun i : Tiles S => range (tile R i) := by
  have c : Continuous fun z : Region P => R.depth ‖z.1‖ :=
    R.depth_cont.comp_continuous continuous_subtype_val.norm fun z => z.2
  intro z
  refine ⟨{y | |R.depth ‖y.1‖ - R.depth ‖z.1‖| < 1},
    (isOpen_lt (c.sub continuous_const).abs continuous_const).mem_nhds (by simp),?_⟩
  have fin : {i : Tile | i.2.1 ∈ Icc (⌊R.depth ‖z.1‖⌋-3) (⌊R.depth ‖z.1‖⌋+3)}.Finite := by
    have : {i : Tile | i.2.1 ∈ Icc (⌊R.depth ‖z.1‖⌋-3) (⌊R.depth ‖z.1‖⌋+3)} =
        univ ×ˢ (Icc (⌊R.depth ‖z.1‖⌋-3) (⌊R.depth ‖z.1‖⌋+3) ×ˢ univ) := by ext; simp
    rw [this]
    exact finite_univ.prod ((finite_Icc _ _).prod finite_univ)
  refine (fin.preimage Subtype.val_injective.injOn).subset ?_
  rintro i ⟨_,⟨p,rfl⟩,h⟩
  have h : |R.depth ‖place R p‖ - R.depth ‖z.1‖| < 1 := h
  rw [place_norm R _ i.2,(radius_mem R _ i.2 p).2,abs_lt] at h
  have a := height_range i.1 p
  have b := Int.floor_le (R.depth ‖z.1‖)
  have d := Int.lt_floor_add_one (R.depth ‖z.1‖)
  constructor
  · have : ((⌊R.depth ‖z.1‖⌋ - 3 : ℤ) : ℝ) ≤ i.1.2.1 := by push_cast; linarith
    exact_mod_cast this
  · have : (i.1.2.1 : ℝ) ≤ (⌊R.depth ‖z.1‖⌋ + 3 : ℤ) := by push_cast; linarith
    exact_mod_cast this

lemma tile_cont (i : Tiles S) : Continuous (tile R i) := (place_cont R _ i.2).subtype_mk _

lemma tile_onto (z : Region P) : ∃ (i : Tiles S) (p : Face (corners i.1)), tile R i p = z := by
  obtain ⟨i,p,a,_,b⟩ := place_onto R z.1 z.2
  exact ⟨⟨i,a ▸ (R.back _ z.2).1⟩,p,Subtype.ext b⟩

lemma tiles_closed (U : Set (Region P)) (h : ∀ i : Tiles S, IsClosed (tile R i ⁻¹' U)) :
    IsClosed U := by
  have e : U = ⋃ i : Tiles S, tile R i '' (tile R i ⁻¹' U) := by
    ext z
    constructor
    · intro hz
      obtain ⟨i,p,g⟩ := tile_onto R z
      exact mem_iUnion.mpr ⟨i,p,by rw [mem_preimage,g]; exact hz,g⟩
    · intro hz
      obtain ⟨i,p,hp,rfl⟩ := mem_iUnion.mp hz
      exact hp
  rw [e]
  refine ((tiles_local R).subset fun i => image_subset_range _ _).isClosed_iUnion fun i => ?_
  exact ((h i).isCompact.image (tile_cont R i)).isClosed

/-- The rings triangulate the region. -/
def rings : Triangulation (Tiles S) Corner (Region P) where
  labels i := corners i.1
  three i := corners_three i.1
  unique i j h := Subtype.ext (corners_unique h)
  chart := tile R
  continuous := tile_cont R
  fibers i j p q := Subtype.ext_iff.trans (place_iff R _ _ i.2 j.2 p q)
  cover := eq_univ_of_forall fun z => mem_iUnion.mpr (tile_onto R z)
  finalTopology := tiles_closed R

/-- Ring `n` is the circle of its radius, and it is made of sides of triangles. -/
lemma ring_circle (n : ℤ) (hn : n ∈ S) (z : Region P) :
    ‖z.1‖ = R.radius n ↔ ∃ (i : Tiles S) (p : Face (corners i.1)),
      tile R i p = z ∧ ∀ v, weight p v ≠ 0 → v.2 = n := by
  constructor
  · intro h
    obtain ⟨i,p,a,b,c⟩ := place_onto R z.1 z.2
    have d : R.depth ‖z.1‖ = n := by rw [h]; exact (R.out n hn n le_rfl (by linarith)).2
    rw [d,Int.floor_intCast] at a
    rw [d] at b
    refine ⟨⟨i,a ▸ hn⟩,p,Subtype.ext c,fun v hv => ?_⟩
    obtain ⟨u,Q⟩ := parts i p
    have n1 := Q.nonneg 1
    have n3 := Q.nonneg 3
    have t : u 1 + u 3 = 0 := by
      have : (n:ℝ) = i.2.1 + (u 1 + u 3) := b.symm.trans Q.deep
      rw [a] at this; linarith
    have hv' : v ∈ corners i := by by_contra k; exact hv (weight_zero p k)
    have g1 : weight p ((false,i.1.1),i.2.1+1) = 0 := Q.lift.symm.trans (by linarith)
    have g3 : weight p ((true,i.1.2),i.2.1+1) = 0 := Q.high.symm.trans (by linarith)
    rcases (mem_corners i v).mp hv' with rfl | rfl | rfl
    · exact a
    · exact absurd g3 hv
    · unfold third at hv ⊢
      split_ifs at hv ⊢
      · exact absurd g1 hv
      · exact a
  · rintro ⟨i,p,rfl,h⟩
    change ‖place R p‖ = _
    rw [place_norm R _ i.2]
    congr 1
    obtain ⟨u,Q⟩ := parts i.1 p
    by_cases k : i.1.2.1 = n
    · have g1 : u 1 = 0 := by
        rw [Q.lift]; by_contra c; have := h _ c; simp at this; omega
      have g3 : u 3 = 0 := by
        rw [Q.high]; by_contra c; have := h _ c; simp at this; omega
      rw [height,Q.deep,g1,g3,k]; ring
    · have g0 : u 0 = 0 := by
        rw [Q.low]; by_contra c; exact k (h _ c)
      have g2 : u 2 = 0 := by
        rw [Q.base]; by_contra c; exact k (h _ c)
      have o := Q.one
      have t : u 1 + u 3 = 1 := by linarith
      have : i.1.2.1 + 1 = n := by
        by_contra c
        have a1 : u 1 = 0 := by rw [Q.lift]; by_contra d; exact c (h _ d)
        have a3 : u 3 = 0 := by rw [Q.high]; by_contra d; exact c (h _ d)
        linarith
      rw [height,Q.deep,t,← this]; push_cast; ring

/-- The corners are where the two axes meet the rings. -/
def compass (v : Corner) : ℂ := (sign v.1.2 : ℝ) * (if v.1.1 then Complex.I else 1)

lemma corner_place (i : Tiles S) (p : Face (corners i.1)) (v : Corner) (h : weight p v = 1) :
    (tile R i p : Region P).1 = (R.radius v.2 : ℝ) * compass v := by
  have hv : v ∈ corners i.1 := by by_contra k; rw [weight_zero p k] at h; norm_num at h
  have m : mean p = spot v := by
    have z : ∀ w ∈ corners i.1, w ≠ v → weight p w = 0 := fun w hw k => by
      have a := weight_one p
      rw [← Finset.add_sum_erase _ _ hv,h] at a
      exact (Finset.sum_eq_zero_iff_of_nonneg fun w _ => weight_pos p w).mp
        (by linarith) w (Finset.mem_erase.mpr ⟨k,hw⟩)
    exact (Finset.sum_eq_single_of_mem v hv fun w hw k => by rw [z w hw k,zero_smul]).trans
      (by rw [h,one_smul])
  change place R p = _
  have a : heading p = compass v := by
    obtain ⟨⟨q,s⟩,n⟩ := v
    apply Complex.ext <;> cases q <;> simp [heading,m,spot,compass]
  have b : ‖compass v‖ = 1 := by
    obtain ⟨⟨q,s⟩,n⟩ := v
    cases q <;> cases s <;> simp [compass,sign]
  rw [place,a,b,div_one,height,m]
  rfl
