import Kinsey.TopologyOfSurfaces.Chapter04.PuncturedRings

/-!
A cyclic row of triangles, each with a side on the inner or on the outer rim, laid out as a ring in
the plane (Figure 4.60).
-/

namespace Kinsey.TopologyOfSurfaces.Chapter04
open Set Function Rings
noncomputable section

variable {I V : Type*} [DecidableEq V] {L : I → Finset V}

/-- Triangles `t 0, …, t (N-1)` in a closed row. Consecutive ones share the side from the inner
vertex `v n` to the outer vertex `w n`. Each step moves on along one of the two rims, and `i`, `j`
count the steps on each. -/
structure Belt (L : I → Finset V) where
  N : ℕ
  i : ℕ → ℕ
  j : ℕ → ℕ
  v : ℕ → V
  w : ℕ → V
  t : ℕ → I
  i0 : i 0 = 0
  j0 : j 0 = 0
  step : ∀ n, (i (n+1) = i n + 1 ∧ j (n+1) = j n ∧ w (n+1) = w n ∧ L (t n) = {v n,v (n+1),w n}) ∨
    (i (n+1) = i n ∧ j (n+1) = j n + 1 ∧ v (n+1) = v n ∧ L (t n) = {v n,w (n+1),w n})
  endv : v N = v 0
  endw : w N = w 0
  twoI : 2 ≤ i N
  twoJ : 2 ≤ j N

/-- A point of a triangle from its weights. -/
def facePoint (s : Finset V) (g : V → ℝ) (pos : ∀ u, 0 ≤ g u) (one : ∑ u ∈ s, g u = 1) : Face s :=
  ⟨fun u => g u.1,fun u => pos u.1,by rw [← one]; exact Finset.sum_coe_sort s g⟩

lemma facePoint_weight {s : Finset V} {g : V → ℝ} (pos one) (off : ∀ u, u ∉ s → g u = 0) :
    weight (facePoint s g pos one) = g := by
  funext u
  by_cases h : u ∈ s
  · simp [weight,facePoint,h]
  · simp [weight,h,off u h]

namespace Belt
variable (B : Belt L)

def one (a u : V) : ℝ := if a = u then 1 else 0

/-- The point at height `s` on the side between `v m` and `w m`. -/
def side (m : ℕ) (s : ℝ) (u : V) : ℝ := (1-s) * one (B.v m) u + s * one (B.w m) u

/-- Its angle, as a part of the full turn. -/
def cut (m : ℕ) (s : ℝ) : ℝ := (1-s) * (B.i m / B.i B.N) + s * (B.j m / B.j B.N)

lemma iN : (0:ℝ) < B.i B.N := by have := B.twoI; exact_mod_cast (by omega : 0 < B.i B.N)
lemma jN : (0:ℝ) < B.j B.N := by have := B.twoJ; exact_mod_cast (by omega : 0 < B.j B.N)

lemma cut_zero (s : ℝ) : B.cut 0 s = 0 := by simp [cut,B.i0,B.j0]
lemma cut_end (s : ℝ) : B.cut B.N s = 1 := by
  rw [cut,div_self B.iN.ne',div_self B.jN.ne']; ring
lemma side_end (s : ℝ) : B.side B.N s = B.side 0 s := by
  funext u; rw [side,side,B.endv,B.endw]

lemma cut_step {s : ℝ} (h : s ∈ Icc (0:ℝ) 1) (n : ℕ) : B.cut n s ≤ B.cut (n+1) s ∧
    (B.cut n s = B.cut (n+1) s → B.side n s = B.side (n+1) s) ∧
    B.cut (n+1) s - B.cut n s ≤ 1/2 := by
  have i2 : (2:ℝ) ≤ B.i B.N := by exact_mod_cast B.twoI
  have j2 : (2:ℝ) ≤ B.j B.N := by exact_mod_cast B.twoJ
  rcases B.step n with ⟨a,b,c,_⟩ | ⟨a,b,c,_⟩
  · have e : B.cut (n+1) s = B.cut n s + (1-s) * (1/B.i B.N) := by
      rw [cut,cut,a,b]; push_cast; ring
    have p : 0 < 1/(B.i B.N:ℝ) := one_div_pos.mpr B.iN
    have q : 1/(B.i B.N:ℝ) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) i2
    refine ⟨by rw [e]; nlinarith [h.2],fun k => ?_,by rw [e]; nlinarith [h.1,h.2]⟩
    have : s = 1 := by
      rw [e] at k
      have := (mul_eq_zero.mp (by linarith : (1-s) * (1/(B.i B.N:ℝ)) = 0)).resolve_right p.ne'
      linarith
    funext u; rw [side,side,c,this]; ring
  · have e : B.cut (n+1) s = B.cut n s + s * (1/B.j B.N) := by
      rw [cut,cut,a,b]; push_cast; ring
    have p : 0 < 1/(B.j B.N:ℝ) := one_div_pos.mpr B.jN
    have q : 1/(B.j B.N:ℝ) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) j2
    refine ⟨by rw [e]; nlinarith [h.1],fun k => ?_,by rw [e]; nlinarith [h.1,h.2]⟩
    have : s = 0 := by
      rw [e] at k
      exact (mul_eq_zero.mp (by linarith : s * (1/(B.j B.N:ℝ)) = 0)).resolve_right p.ne'
    funext u; rw [side,side,c,this]; ring

lemma cut_mono {s : ℝ} (h : s ∈ Icc (0:ℝ) 1) : Monotone fun n => B.cut n s :=
  monotone_nat_of_le_succ fun n => (B.cut_step h n).1

lemma cut_same {s : ℝ} (h : s ∈ Icc (0:ℝ) 1) {n m : ℕ} (le : n ≤ m) (e : B.cut n s = B.cut m s) :
    B.side n s = B.side m s := by
  induction m,le using Nat.le_induction with
  | base => rfl
  | succ m le ih =>
    have a := B.cut_mono h le
    have b := (B.cut_step h m).1
    dsimp only at a
    exact (ih (by linarith)).trans ((B.cut_step h m).2.1 (by linarith))

/-- Distance from the inner rim. -/
def high (n : ℕ) (p : Face (L (B.t n))) : ℝ :=
  if B.i (n+1) = B.i n then 1 - weight p (B.v n) else weight p (B.w n)

def turn (n : ℕ) (p : Face (L (B.t n))) : ℝ := B.cut n (B.high n p) +
  if B.i (n+1) = B.i n then weight p (B.w (n+1)) * (1/B.j B.N) else weight p (B.v (n+1)) * (1/B.i B.N)

def between (n : ℕ) (s r : ℝ) (u : V) : ℝ := (1-r) * B.side n s u + r * B.side (n+1) s u

lemma sum_three {a b c : V} (card : ({a,b,c} : Finset V).card = 3) (f : V → ℝ) :
    ∑ u ∈ ({a,b,c} : Finset V), f u = f a + f b + f c := by
  have ab : a ≠ b := by rintro rfl; have := Finset.card_le_two (a := a) (b := c); simp_all
  have ac : a ≠ c := by rintro rfl; have := Finset.card_le_two (a := b) (b := a); simp_all
  have bc : b ≠ c := by rintro rfl; have := Finset.card_le_two (a := a) (b := b); simp_all
  rw [Finset.sum_insert (by simp [ab,ac]),Finset.sum_insert (by simp [bc]),Finset.sum_singleton]
  ring

lemma apart_three {a b c : V} (card : ({a,b,c} : Finset V).card = 3) : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  refine ⟨?_,?_,?_⟩
  · rintro rfl; have := Finset.card_le_two (a := a) (b := c); simp_all
  · rintro rfl; have := Finset.card_le_two (a := b) (b := a); simp_all
  · rintro rfl; have := Finset.card_le_two (a := a) (b := b); simp_all

lemma weight_total {s : Finset V} (p : Face s) : ∑ u ∈ s, weight p u = 1 := by
  rw [← p.2.2,← Finset.sum_coe_sort]
  exact Finset.sum_congr rfl fun u _ => by simp [weight]

lemma weight_pos {s : Finset V} (p : Face s) (u : V) : 0 ≤ weight p u := by
  unfold weight; split_ifs with h
  · exact p.2.1 _
  · rfl

lemma weight_off {s : Finset V} (p : Face s) {u : V} (h : u ∉ s) : weight p u = 0 := by
  simp [weight,h]

lemma weight_three {s : Finset V} {a b c : V} (h : s = {a,b,c}) (card : s.card = 3) (p : Face s) :
    weight p a + weight p b + weight p c = 1 ∧
      ∀ u, weight p u = weight p a * one a u + weight p b * one b u + weight p c * one c u := by
  subst h
  obtain ⟨ab,ac,bc⟩ := apart_three card
  refine ⟨by rw [← sum_three card,weight_total],fun u => ?_⟩
  by_cases h : u ∈ ({a,b,c} : Finset V)
  · simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl <;> simp [one,ab,ac,bc,ab.symm,ac.symm,bc.symm]
  · rw [weight_off p h]
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at h
    simp [one,Ne.symm h.1,Ne.symm h.2.1,Ne.symm h.2.2]

lemma high_range (three : ∀ i, (L i).card = 3) (n : ℕ) (p : Face (L (B.t n))) :
    B.high n p ∈ Icc (0:ℝ) 1 := by
  have a := weight_pos p (B.v n)
  have b := weight_pos p (B.w n)
  rcases B.step n with ⟨e,_,_,h⟩ | ⟨e,_,_,h⟩
  · have c := (weight_three h (three _) p).1
    have d := weight_pos p (B.v (n+1))
    rw [high,if_neg (by omega)]; constructor <;> linarith
  · have c := (weight_three h (three _) p).1
    have d := weight_pos p (B.w (n+1))
    rw [high,if_pos e]; constructor <;> linarith

lemma split (three : ∀ i, (L i).card = 3) (n : ℕ) (p : Face (L (B.t n))) : ∃ r ∈ Icc (0:ℝ) 1,
    weight p = B.between n (B.high n p) r ∧
      B.turn n p = (1-r) * B.cut n (B.high n p) + r * B.cut (n+1) (B.high n p) := by
  have sr := B.high_range three n p
  have a := weight_pos p (B.v n)
  have b := weight_pos p (B.w n)
  rcases B.step n with ⟨e,f,g,h⟩ | ⟨e,f,g,h⟩
  · obtain ⟨c,k⟩ := weight_three h (three _) p
    have d := weight_pos p (B.v (n+1))
    have hs : B.high n p = weight p (B.w n) := if_neg (by omega)
    have ht : B.turn n p = B.cut n (B.high n p) + weight p (B.v (n+1)) * (1/B.i B.N) := by
      rw [turn,if_neg (by omega)]
    rw [ht]
    generalize B.high n p = s at *
    obtain ⟨r,hr,q⟩ : ∃ r ∈ Icc (0:ℝ) 1, r * (1-s) = weight p (B.v (n+1)) := by
      by_cases z : s = 1
      · exact ⟨0,by simp,by linarith⟩
      · have : 0 < 1-s := by have := lt_of_le_of_ne sr.2 z; linarith
        exact ⟨weight p (B.v (n+1))/(1-s),⟨by positivity,(div_le_one this).mpr (by linarith)⟩,
          div_mul_cancel₀ _ this.ne'⟩
    refine ⟨r,hr,?_,?_⟩
    · funext u
      rw [k u,between,side,side,g,← q,← hs,show weight p (B.v n) = (1-r)*(1-s) by linarith]; ring
    · rw [cut,cut,e,f,← q]; push_cast; ring
  · obtain ⟨c,k⟩ := weight_three h (three _) p
    have d := weight_pos p (B.w (n+1))
    have hs : B.high n p = 1 - weight p (B.v n) := if_pos e
    have ht : B.turn n p = B.cut n (B.high n p) + weight p (B.w (n+1)) * (1/B.j B.N) := by
      rw [turn,if_pos e]
    rw [ht]
    generalize B.high n p = s at *
    obtain ⟨r,hr,q⟩ : ∃ r ∈ Icc (0:ℝ) 1, r * s = weight p (B.w (n+1)) := by
      by_cases z : s = 0
      · exact ⟨0,by simp,by linarith⟩
      · have : 0 < s := lt_of_le_of_ne sr.1 (Ne.symm z)
        exact ⟨weight p (B.w (n+1))/s,⟨by positivity,(div_le_one this).mpr (by linarith)⟩,
          div_mul_cancel₀ _ this.ne'⟩
    refine ⟨r,hr,?_,?_⟩
    · funext u
      rw [k u,between,side,side,g,← q,show weight p (B.v n) = 1-s by linarith,
        show weight p (B.w n) = (1-r)*s by linarith]; ring
    · rw [cut,cut,e,f,← q]; push_cast; ring

/-- Two laid triangles meet only in points with the same weights. -/
lemma same_forward (three : ∀ i, (L i).card = 3) {n m : ℕ} (le : n ≤ m) (p : Face (L (B.t n)))
    (q : Face (L (B.t m))) (hs : B.high n p = B.high m q) (ht : B.turn n p = B.turn m q) :
    weight p = weight q := by
  have sr := B.high_range three n p
  obtain ⟨r,hr,a,b⟩ := B.split three n p
  obtain ⟨r',hr',c,d⟩ := B.split three m q
  rw [b,d] at ht
  rw [a,c]
  rw [← hs] at ht ⊢
  generalize B.high n p = s at *
  obtain ⟨u1,u2,_⟩ := B.cut_step sr n
  obtain ⟨v1,v2,_⟩ := B.cut_step sr m
  rcases le.lt_or_eq with lt | rfl
  · have mid : B.cut (n+1) s ≤ B.cut m s := B.cut_mono sr lt
    have e1 : B.cut (n+1) s = B.cut m s := by nlinarith [hr.1,hr.2,hr'.1,hr'.2]
    have e2 : (1-r) * (B.cut (n+1) s - B.cut n s) = 0 := by nlinarith [hr.1,hr.2,hr'.1,hr'.2]
    have e3 : r' * (B.cut (m+1) s - B.cut m s) = 0 := by nlinarith [hr.1,hr.2,hr'.1,hr'.2]
    have e := B.cut_same sr lt e1
    have l : B.between n s r = B.side (n+1) s := by
      funext x
      rcases mul_eq_zero.mp e2 with z | z
      · rw [between,z]; rw [show r = 1 by linarith]; ring
      · rw [between,u2 (by linarith)]; ring
    have l' : B.between m s r' = B.side m s := by
      funext x
      rcases mul_eq_zero.mp e3 with z | z
      · rw [between,z]; ring
      · rw [between,← v2 (by linarith)]; ring
    rw [l,l',e]
  · have e : (r-r') * (B.cut (n+1) s - B.cut n s) = 0 := by linarith
    funext x
    rcases mul_eq_zero.mp e with z | z
    · rw [show r = r' by linarith]
    · rw [between,between,u2 (by linarith)]; ring

lemma turn_bounds (three : ∀ i, (L i).card = 3) {n : ℕ} (lt : n < B.N) (p : Face (L (B.t n))) :
    (0 ≤ B.turn n p ∧ (B.turn n p = 0 → weight p = B.side 0 (B.high n p))) ∧
    (B.turn n p ≤ 1 ∧ (B.turn n p = 1 → weight p = B.side 0 (B.high n p))) := by
  have sr := B.high_range three n p
  obtain ⟨r,hr,a,b⟩ := B.split three n p
  rw [b,a]
  generalize B.high n p = s at *
  obtain ⟨u1,u2,_⟩ := B.cut_step sr n
  have l : B.cut 0 s ≤ B.cut n s := B.cut_mono sr (Nat.zero_le n)
  have h : B.cut (n+1) s ≤ B.cut B.N s := B.cut_mono sr lt
  rw [B.cut_zero] at l
  rw [B.cut_end] at h
  refine ⟨⟨by nlinarith [hr.1,hr.2],fun z => ?_⟩,by nlinarith [hr.1,hr.2],fun z => ?_⟩
  · have e1 : B.cut 0 s = B.cut n s := by rw [B.cut_zero]; nlinarith [hr.1,hr.2]
    have e2 : r * (B.cut (n+1) s - B.cut n s) = 0 := by nlinarith [hr.1,hr.2]
    rw [B.cut_same sr (Nat.zero_le n) e1]
    funext x
    rcases mul_eq_zero.mp e2 with z | z
    · rw [between,z]; ring
    · rw [between,← u2 (by linarith)]; ring
  · have e1 : B.cut (n+1) s = B.cut B.N s := by rw [B.cut_end]; nlinarith [hr.1,hr.2]
    have e2 : (1-r) * (B.cut (n+1) s - B.cut n s) = 0 := by nlinarith [hr.1,hr.2]
    rw [← B.side_end,← B.cut_same sr lt e1]
    funext x
    rcases mul_eq_zero.mp e2 with z | z
    · rw [between,z,show r = 1 by linarith]; ring
    · rw [between,u2 (by linarith)]; ring

/-- The point at distance `1+s` from the center, after the part `x` of a full turn. -/
def polar (s x : ℝ) : ℂ := ((1+s : ℝ) : ℂ) * (Circle.exp (2*Real.pi*x) : ℂ)

lemma polar_norm {s : ℝ} (h : 0 ≤ s) (x : ℝ) : ‖polar s x‖ = 1+s := by
  rw [polar,norm_mul,Circle.norm_coe,mul_one,Complex.norm_real,Real.norm_of_nonneg (by linarith)]

lemma polar_same {s x y : ℝ} (h : 0 ≤ s) (e : polar s x = polar s y) : ∃ z : ℤ, x = y + z := by
  have ne : ((1+s : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (1+s) ≠ 0)
  have := Circle.ext (mul_left_cancel₀ ne e)
  obtain ⟨z,hz⟩ := Circle.exp_eq_exp.mp this
  refine ⟨z,mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) ?_⟩
  rw [hz]; ring

lemma polar_whole (s x : ℝ) (z : ℤ) : polar s (x+z) = polar s x := by
  rw [polar,polar]
  congr 2
  exact Circle.exp_eq_exp.mpr ⟨z,by ring⟩

def place (three : ∀ i, (L i).card = 3) (n : ℕ) (p : Face (L (B.t n))) : Region (Icc 1 2) :=
  ⟨polar (B.high n p) (B.turn n p),by
    have := B.high_range three n p
    rw [polar_norm this.1]; constructor <;> linarith [this.1,this.2]⟩

lemma weight_cont {s : Finset V} (u : V) : Continuous fun p : Face s => weight p u := by
  unfold weight
  split_ifs with h
  · exact (continuous_apply _).comp continuous_subtype_val
  · exact continuous_const

lemma place_cont (three : ∀ i, (L i).card = 3) (n : ℕ) : Continuous (B.place three n) := by
  have a : Continuous (B.high n) := by
    unfold high
    split_ifs
    · exact continuous_const.sub (weight_cont _)
    · exact weight_cont _
  have b : Continuous (B.turn n) := by
    unfold turn cut
    refine Continuous.add (by fun_prop) ?_
    split_ifs
    · exact (weight_cont _).mul continuous_const
    · exact (weight_cont _).mul continuous_const
  refine Continuous.subtype_mk (Continuous.mul ?_ ?_) _
  · exact Complex.continuous_ofReal.comp (continuous_const.add a)
  · exact continuous_subtype_val.comp (Circle.exp.continuous.comp (continuous_const.mul b))

lemma place_norm (three : ∀ i, (L i).card = 3) (n : ℕ) (p : Face (L (B.t n))) :
    ‖(B.place three n p).1‖ = 1 + B.high n p := polar_norm (B.high_range three n p).1 _

lemma place_same (three : ∀ i, (L i).card = 3) {n m : ℕ} (hn : n < B.N) (hm : m < B.N)
    (p : Face (L (B.t n))) (q : Face (L (B.t m))) (e : B.place three n p = B.place three m q) :
    weight p = weight q := by
  have hs : B.high n p = B.high m q := by
    have := B.place_norm three n p
    rw [e,B.place_norm three m q] at this; linarith
  have e' : polar (B.high n p) (B.turn n p) = polar (B.high m q) (B.turn m q) := congrArg Subtype.val e
  rw [← hs] at e'
  obtain ⟨z,hz⟩ := polar_same (B.high_range three n p).1 e'
  obtain ⟨⟨a,a0⟩,b,b1⟩ := B.turn_bounds three hn p
  obtain ⟨⟨c,c0⟩,d,d1⟩ := B.turn_bounds three hm q
  have z1 : z ≤ 1 := by exact_mod_cast (by linarith : (z:ℝ) ≤ 1)
  have z0 : -1 ≤ z := by exact_mod_cast (by linarith : (-1:ℝ) ≤ z)
  obtain rfl | rfl | rfl : z = 0 ∨ z = 1 ∨ z = -1 := by omega
  · simp only [Int.cast_zero,add_zero] at hz
    rcases le_total n m with le | le
    · exact B.same_forward three le p q hs hz
    · exact (B.same_forward three le q p hs.symm hz.symm).symm
  · push_cast at hz
    rw [b1 (by linarith),c0 (by linarith),hs]
  · push_cast at hz
    rw [a0 (by linarith),d1 (by linarith),hs]

lemma between_good (three : ∀ i, (L i).card = 3) (n : ℕ) {s r : ℝ} (hs : s ∈ Icc (0:ℝ) 1)
    (hr : r ∈ Icc (0:ℝ) 1) : ∃ p : Face (L (B.t n)), weight p = B.between n s r := by
  have o (a u : V) : 0 ≤ one a u := by unfold one; split_ifs <;> norm_num
  have side0 (m u) : 0 ≤ B.side m s u := by
    have := o (B.v m) u; have := o (B.w m) u
    have : 0 ≤ 1-s := by linarith [hs.2]
    have := hs.1
    unfold side; positivity
  have sum {a : V} {S : Finset V} (h : a ∈ S) : ∑ u ∈ S, one a u = 1 := by
    simp [one,h]
  have mem : B.v n ∈ L (B.t n) ∧ B.w n ∈ L (B.t n) ∧ B.v (n+1) ∈ L (B.t n) ∧
      B.w (n+1) ∈ L (B.t n) := by
    rcases B.step n with ⟨_,_,c,h⟩ | ⟨_,_,c,h⟩ <;> rw [h,c] <;> simp
  have total {m} (a : B.v m ∈ L (B.t n)) (b : B.w m ∈ L (B.t n)) :
      ∑ u ∈ L (B.t n), B.side m s u = 1 := by
    simp only [side,Finset.sum_add_distrib,← Finset.mul_sum,sum a,sum b]; ring
  have out {a u : V} (h : a ∈ L (B.t n)) (k : u ∉ L (B.t n)) : one a u = 0 :=
    if_neg fun (e : a = u) => k (e ▸ h)
  refine ⟨facePoint _ (B.between n s r) (fun u => ?_) ?_,facePoint_weight _ _ fun u h => ?_⟩
  · have := side0 n u; have := side0 (n+1) u
    have : 0 ≤ 1-r := by linarith [hr.2]
    have := hr.1
    unfold between; positivity
  · simp only [between,Finset.sum_add_distrib,← Finset.mul_sum,total mem.1 mem.2.1,
      total mem.2.2.1 mem.2.2.2]; ring
  · simp only [between,side,out mem.1 h,out mem.2.1 h,out mem.2.2.1 h,out mem.2.2.2 h]; ring

lemma high_between (three : ∀ i, (L i).card = 3) (n : ℕ) {s r : ℝ} {p : Face (L (B.t n))}
    (h : weight p = B.between n s r) : B.high n p = s := by
  rcases B.step n with ⟨e,_,c,k⟩ | ⟨e,_,c,k⟩
  · obtain ⟨_,a,b⟩ := apart_three (k ▸ three (B.t n))
    rw [high,if_neg (by omega),h,between,side,side,c]
    simp only [one,if_neg a,if_neg b,if_true]; ring
  · obtain ⟨a,b,_⟩ := apart_three (k ▸ three (B.t n))
    rw [high,if_pos e,h,between,side,side,c]
    simp only [one,if_neg a.symm,if_neg b.symm,if_true]; ring

lemma turn_between (three : ∀ i, (L i).card = 3) (n : ℕ) {s r : ℝ} {p : Face (L (B.t n))}
    (h : weight p = B.between n s r) :
    B.turn n p = (1-r) * B.cut n s + r * B.cut (n+1) s := by
  have hs := B.high_between three n h
  rw [turn,hs]
  rcases B.step n with ⟨e,f,c,k⟩ | ⟨e,f,c,k⟩
  · obtain ⟨a,_,b⟩ := apart_three (k ▸ three (B.t n))
    rw [if_neg (by omega),h,between,side,side,c,cut,cut,e,f]
    simp only [one,if_neg a,if_neg b.symm,if_true]; push_cast; ring
  · obtain ⟨a,_,b⟩ := apart_three (k ▸ three (B.t n))
    rw [if_pos e,h,between,side,side,c,cut,cut,e,f]
    simp only [one,if_neg a,if_neg b.symm,if_true]; push_cast; ring

lemma place_onto (three : ∀ i, (L i).card = 3) (z : Region (Icc 1 2)) :
    ∃ n < B.N, ∃ p, B.place three n p = z := by
  obtain ⟨s,hs,x,hx,e⟩ : ∃ s ∈ Icc (0:ℝ) 1, ∃ x ∈ Ico (0:ℝ) 1, polar s x = z.1 := by
    have n0 : 0 < ‖z.1‖ := by linarith [z.2.1]
    let u : Circle := ⟨z.1/‖z.1‖,by
      refine mem_sphere_zero_iff_norm.mpr ?_
      rw [norm_div,Complex.norm_real,norm_norm,div_self n0.ne']⟩
    obtain ⟨y,hy⟩ := Circle.exp_surjective u
    have pi0 : 2*Real.pi ≠ 0 := by positivity
    refine ⟨‖z.1‖-1,⟨by linarith [z.2.1],by linarith [z.2.2]⟩,Int.fract (y/(2*Real.pi)),
      ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩,?_⟩
    have a := polar_whole (‖z.1‖-1) (Int.fract (y/(2*Real.pi))) ⌊y/(2*Real.pi)⌋
    rw [Int.fract_add_floor] at a
    rw [← a,polar,mul_div_cancel₀ _ pi0,hy]
    change ((1+(‖z.1‖-1) : ℝ) : ℂ) * (z.1/‖z.1‖) = z.1
    rw [add_sub_cancel,mul_div_cancel₀]
    exact_mod_cast n0.ne'
  obtain ⟨n,hn,a,b⟩ : ∃ n < B.N, B.cut n s ≤ x ∧ x ≤ B.cut (n+1) s := by
    by_contra! no
    have all : ∀ n ≤ B.N, B.cut n s ≤ x := by
      intro n
      induction n with
      | zero => intro _; rw [B.cut_zero]; exact hx.1
      | succ n ih => exact fun h => (no n h (ih (by omega))).le
    have := all _ le_rfl
    rw [B.cut_end] at this; linarith [hx.2]
  obtain ⟨r,hr,t⟩ : ∃ r ∈ Icc (0:ℝ) 1, (1-r) * B.cut n s + r * B.cut (n+1) s = x := by
    rcases (a.trans b).eq_or_lt with q | q
    · exact ⟨0,by simp,by rw [← q] at b; linarith⟩
    · have : 0 < B.cut (n+1) s - B.cut n s := by linarith
      refine ⟨(x-B.cut n s)/(B.cut (n+1) s-B.cut n s),⟨div_nonneg (by linarith) this.le,
        (div_le_one this).mpr (by linarith)⟩,?_⟩
      field_simp; ring
  obtain ⟨p,hp⟩ := B.between_good three n hs hr
  refine ⟨n,hn,p,Subtype.ext ?_⟩
  change polar _ _ = _
  rw [B.high_between three n hp,B.turn_between three n hp,t,e]

end Belt
end
end Kinsey.TopologyOfSurfaces.Chapter04
