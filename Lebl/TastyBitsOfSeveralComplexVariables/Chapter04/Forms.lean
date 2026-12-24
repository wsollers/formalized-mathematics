import Lebl.TastyBitsOfSeveralComplexVariables.Chapter04.Hartogs
import Mathlib.LinearAlgebra.Quotient.Defs

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter04
open Chapter01 Set Function Filter Complex
open scoped ContDiff Topology
variable {n p q : ℕ} {U : Set (Space n)} {x : Space n}

abbrev Block (n : ℕ) := Finset (Fin n)
abbrev Column (n : ℕ) := Block n → Space n → ℂ
abbrev Slot (n p : ℕ) := {s : Block n // s.card = p}

-- Use the barred block first: moving it past the fixed unbarred block
-- multiplies every coefficient in this column by (-1)^(p*q).
def degree (U : Set (Space n)) (q : ℕ) (a : Column n) : Prop :=
  (∀ S, ContDiffOn ℝ ∞ (a S) U) ∧ (∀ S, S.card ≠ q → EqOn (a S) 0 U)

def definition_4_4_1 (U : Set (Space n)) (p q : ℕ) :=
  {a : Slot n p → Column n // ∀ A, degree U q (a A)}
abbrev Biform := @definition_4_4_1

def signAt (S : Block n) (i : Fin n) : ℂ := (-1) ^ (S.filter (· < i)).card

def p138_l30 (a : Column n) (S : Block n) (x : Space n) :=
  ∑ i ∈ S, signAt S i * B i (a (S.erase i)) x
abbrev BarredExterior := @p138_l30
abbrev db := @p138_l30

def p138_l18 (a : Block n → Column n) (A S : Block n) (x : Space n) :=
  (-1:ℂ)^S.card * ∑ i ∈ A, signAt A i * DzAt i (a (A.erase i) S) x
abbrev UnbarredExterior := @p138_l18

lemma bar_zero_on {g : Space n → ℂ} (o : IsOpen U) (e : EqOn g 0 U)
    (i : Fin n) (hx : x ∈ U) : B i g x = 0 := by
  rw [bar_local (e.eventuallyEq_of_mem (o.mem_nhds hx)) i]
  simp [B,p132_l37,barred]

lemma bar_sum {ι : Type*} (s : Finset ι) (a : ι → Space n → ℂ)
    (h : ∀ i ∈ s, DifferentiableAt ℝ (a i) x) (j : Fin n) :
    B j (fun y => ∑ i ∈ s, a i y) x = ∑ i ∈ s, B j (a i) x := by
  unfold B p132_l37 barred
  rw [fderiv_fun_sum h]
  simp [ContinuousLinearMap.sum_apply,Finset.mul_sum,Finset.sum_add_distrib,← Finset.sum_div]

theorem p138_l40 (o : IsOpen U) {a : Column n} (h : degree U q a) :
    degree U (q+1) (db a) := by
  constructor
  · intro S
    exact ContDiffOn.sum fun i _ => contDiffOn_const.mul (smooth_bar o (h.1 _) i)
  intro S t y hy
  apply Finset.sum_eq_zero
  intro i hi
  rw [bar_zero_on o (h.2 _ (by
    rw [Finset.card_erase_of_mem hi]
    have := Finset.card_pos.mpr ⟨i,hi⟩; omega)) i hy,mul_zero]
abbrev BarRaisesDegree := @p138_l40

private lemma signs {S : Block n} {i j : Fin n} (hi : i ∈ S) (hj : j ∈ S) (lt : i < j) :
    signAt S i * signAt (S.erase i) j = -(signAt S j * signAt (S.erase j) i) := by
  have a : (S.erase j).filter (· < i) = S.filter (· < i) := by
    rw [Finset.filter_erase,Finset.erase_eq_of_notMem (by simp [not_lt.mpr lt.le])]
  have b : (S.filter (· < j)).card = ((S.erase i).filter (· < j)).card + 1 := by
    rw [Finset.filter_erase,Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hi,lt⟩)]
    have := Finset.card_pos.mpr (show (S.filter (· < j)).Nonempty from
      ⟨i,Finset.mem_filter.mpr ⟨hi,lt⟩⟩)
    omega
  unfold signAt
  rw [a,b,pow_succ]
  ring

private lemma cancel_pair (S : Block n) (F : Fin n → Fin n → ℂ)
    (symm : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → F i j = F j i) :
    ∑ i ∈ S, ∑ j ∈ S.erase i, signAt S i * signAt (S.erase i) j * F i j = 0 := by
  let G (i j) := if j = i then 0 else signAt S i * signAt (S.erase i) j * F i j
  have e (i : Fin n) : (∑ j ∈ S.erase i, signAt S i * signAt (S.erase i) j * F i j) =
      ∑ j ∈ S, G i j := by
    rw [← Finset.filter_ne', Finset.sum_filter]
    simp [G,ite_not,Finset.filter_ne']
  simp_rw [e]
  have neg (i) (hi : i ∈ S) (j) (hj : j ∈ S) : G i j = -G j i := by
    rcases lt_trichotomy i j with a|a|a
    · simp [G,a.ne,a.ne',signs hi hj a,symm i hi j hj a.ne]
    · simp [G,a]
    simp [G,a.ne,a.ne',signs hj hi a,symm i hi j hj a.ne']
  have t : (∑ i ∈ S, ∑ j ∈ S, G i j) = -(∑ i ∈ S, ∑ j ∈ S, G i j) := by
    conv_rhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl (neg i hi)
  linear_combination t / 2

theorem exercise_4_4_2 (o : IsOpen U) {a : Column n}
    (h : ∀ S, ContDiffOn ℝ ∞ (a S) U) (S : Block n) (hx : x ∈ U) : db (db a) S x = 0 := by
  let F (i j : Fin n) := B i (B j (a ((S.erase i).erase j))) x
  have c := cancel_pair S F (by
    intro i _ j _ _
    unfold F
    rw [Finset.erase_right_comm]
    exact bar_commute (((h _).contDiffAt (o.mem_nhds hx)).of_le (WithTop.coe_le_coe.mpr le_top)) _ _)
  refine Eq.trans ?_ c
  apply Finset.sum_congr rfl
  intro i hi
  have t (j) : DifferentiableAt ℝ (B j (a ((S.erase i).erase j))) x :=
    ((smooth_bar o (h _) j).contDiffAt (o.mem_nhds hx)).differentiableAt (by simp)
  unfold db p138_l30
  rw [bar_sum (S.erase i) (fun j y => signAt (S.erase i) j * B j (a ((S.erase i).erase j)) y)
    (fun j _ => (differentiableAt_const _).mul (t j)),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [bar_smul (t j),← mul_assoc]
abbrev BarSquaredZero := @exercise_4_4_2

def p138_l54 (U : Set (Space n)) (q : ℕ) (a : Column n) :=
  degree U q a ∧ ∀ S, EqOn (db a S) 0 U
abbrev Cycle := @p138_l54

def p138_l53 (U : Set (Space n)) (q : ℕ) (a : Column n) :=
  ∃ b : Column n, degree U (q-1) b ∧ ∀ S, EqOn (db b S) (a S) U
abbrev Boundary := @p138_l53

lemma der_at {a : Column n} (o : IsOpen U) (h : degree U q a) (hx : x ∈ U) (S : Block n) :
    DifferentiableAt ℝ (a S) x := ((h.1 S).contDiffAt (o.mem_nhds hx)).differentiableAt (by simp)

lemma grade_zero : degree U q 0 := ⟨fun _ => contDiffOn_const,fun _ _ _ _ => rfl⟩

lemma grade_add {a b : Column n} (h : degree U q a) (k : degree U q b) : degree U q (a+b) :=
  ⟨fun S => (h.1 S).add (k.1 S),fun S t x hx => by simp [h.2 S t hx,k.2 S t hx]⟩

lemma grade_smul {a : Column n} (c : ℂ) (h : degree U q a) : degree U q (c • a) :=
  ⟨fun S => contDiffOn_const.mul (h.1 S),fun S t x hx => by simp [h.2 S t hx]⟩

lemma db_add {a b : Column n} (o : IsOpen U) (h : degree U q a) (k : degree U q b)
    (S) (hx : x ∈ U) : db (a+b) S x = db a S x + db b S x := by
  unfold db p138_l30
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp [B,p132_l37,barred,fderiv_add (der_at o h hx _) (der_at o k hx _)]
  ring

lemma db_smul {a : Column n} (o : IsOpen U) (c : ℂ) (h : degree U q a)
    (S) (hx : x ∈ U) : db (c • a) S x = c * db a S x := by
  unfold db p138_l30
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change signAt S i * B i (fun z => c * a _ z) x = _
  rw [bar_smul (der_at o h hx _)]
  ring

lemma db_zero (S : Block n) : db 0 S x = 0 := by simp [db,p138_l30,B,p132_l37,barred]

def exercise_4_4_4_closed (o : IsOpen U) (q : ℕ) : Submodule ℂ (Column n) where
  carrier := {a | Cycle U q a}
  zero_mem' := ⟨grade_zero,fun S _ _ => db_zero S⟩
  add_mem' := fun h k => ⟨grade_add h.1 k.1,fun S x hx => by
    rw [db_add o h.1 k.1 S hx,h.2 S hx,k.2 S hx]; simp⟩
  smul_mem' := fun c _ h => ⟨grade_smul c h.1,fun S x hx => by
    rw [db_smul o c h.1 S hx,h.2 S hx]; simp⟩
abbrev ClosedColumnSpace := @exercise_4_4_4_closed

def exercise_4_4_4_exact (o : IsOpen U) (q : ℕ) : Submodule ℂ (Column n) where
  carrier := {a | degree U q a ∧ Boundary U q a}
  zero_mem' := ⟨grade_zero,0,grade_zero,fun S _ _ => db_zero S⟩
  add_mem' := by
    rintro a b ⟨u,v,h,e⟩ ⟨j,w,k,t⟩
    exact ⟨grade_add u j,v+w,grade_add h k,fun S x hx => by rw [db_add o h k S hx,e S hx,t S hx]; rfl⟩
  smul_mem' := by
    rintro c a ⟨u,v,h,e⟩
    exact ⟨grade_smul c u,c • v,grade_smul c h,fun S x hx => by rw [db_smul o c h S hx,e S hx]; rfl⟩
abbrev ExactColumnSpace := @exercise_4_4_4_exact

def coboundaries (o : IsOpen U) (q : ℕ) :=
  (exercise_4_4_4_exact o q).comap (exercise_4_4_4_closed o q).subtype

abbrev p138_l55 (o : IsOpen U) (p q : ℕ) :=
  Slot n p → (exercise_4_4_4_closed o q) ⧸ coboundaries o q
abbrev Dolbeault := @p138_l55

theorem p138_l61 {a : Column n} (o : IsOpen U) (h : degree U 0 a) :
    Boundary U 0 a ↔ ∀ S, EqOn (a S) 0 U := by
  constructor
  · rintro ⟨b,_,e⟩ S
    by_cases t : S.card = 0
    · obtain rfl := Finset.card_eq_zero.mp t
      exact fun x hx => by rw [← e _ hx]; simp [db,p138_l30]
    exact h.2 _ t
  exact fun t => ⟨0,grade_zero,fun S x hx => (db_zero S).trans (t S hx).symm⟩
abbrev DegreeZeroBoundaries := @p138_l61

theorem p139_l07 (o : IsOpen U) :
    Subsingleton (Dolbeault o 0 q) ↔ ∀ a : Column n, Cycle U q a → Boundary U q a := by
  constructor
  · intro h a t
    let z : exercise_4_4_4_closed o q := ⟨a,t⟩
    have e := h.elim (fun _ => (Submodule.Quotient.mk z : _ ⧸ coboundaries o q)) (fun _ => 0)
    have m : z ∈ coboundaries o q :=
      (Submodule.Quotient.mk_eq_zero _).mp (congrFun e (⟨∅,rfl⟩ : Slot n 0))
    exact m.2
  intro h
  have e (x : (exercise_4_4_4_closed o q) ⧸ coboundaries o q) : x = 0 := by
    obtain ⟨a,rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨a.property.1,h a.val a.property⟩
  exact ⟨fun x y => funext fun i => (e (x i)).trans (e (y i)).symm⟩
abbrev VanishingMeansSolvability := @p139_l07

theorem exercise_4_4_6 (o : IsOpen U) :
    Subsingleton (Dolbeault o 0 q) ↔ ∀ p, Subsingleton (Dolbeault o p q) := by
  refine ⟨fun h p => ⟨fun a b => funext fun i => ?_⟩,fun h => h 0⟩
  exact congrFun (h.elim (fun _ => a i) (fun _ => b i)) (⟨∅,rfl⟩ : Slot n 0)
abbrev ReduceUnbarredDegree := @exercise_4_4_6

theorem exercise_4_4_14 (o : IsOpen U) {a : Column n} (h : Cycle U q a) (j : Fin n)
    (no : ∀ S, j ∈ S → EqOn (a S) 0 U) (S : Block n) : EqOn (B j (a S)) 0 U := by
  intro x hx
  by_cases t : j ∈ S
  · exact bar_zero_on o (no S t) j hx
  have e := h.2 (insert j S) hx
  unfold db p138_l30 at e
  rw [Finset.sum_eq_single j, Finset.erase_insert t] at e
  · exact (mul_eq_zero.mp e).resolve_left (by simp [signAt])
  · intro i hi ne
    rw [bar_zero_on o (no _ (Finset.mem_erase.mpr ⟨ne.symm,by simp⟩)) i hx,mul_zero]
  · simp
abbrev UnusedBarredVariablesHolomorphic := @exercise_4_4_14

namespace Pullback

-- A barred column evaluated at one point is a vector of coefficients,
-- one for each strictly increasing block of indices. Prepending one
-- covector uses exactly the insertion sign in the definition of ∂̄.
abbrev Coeff (n : ℕ) := Block n → ℂ

def prepend (v : Space n) : Coeff n →ₗ[ℂ] Coeff n where
  toFun w S := ∑ i ∈ S, signAt S i * v i * w (S.erase i)
  map_add' a b := by
    funext S
    simp [mul_add,Finset.sum_add_distrib]
  map_smul' c a := by
    funext S
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

lemma prepend_apply (v : Space n) (w : Coeff n) (S : Block n) :
    prepend v w S = ∑ i ∈ S, signAt S i * v i * w (S.erase i) := rfl

lemma twice (v : Space n) (w : Coeff n) : prepend v (prepend v w) = 0 := by
  funext S
  let F (i j) := v i * v j * w ((S.erase i).erase j)
  have zero := cancel_pair S F (fun i _ j _ _ => by
    unfold F
    rw [Finset.erase_right_comm,mul_comm (v i)])
  refine Eq.trans ?_ zero
  rw [prepend_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [prepend_apply,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by unfold F; ring

lemma interchange (u v : Space n) (w : Coeff n) :
    prepend u (prepend v w) = -prepend v (prepend u w) := by
  have add (a : Coeff n) : prepend (u + v) a = prepend u a + prepend v a := by
    funext S
    simp [prepend_apply,mul_add,add_mul,Finset.sum_add_distrib]
  have zero := twice (u+v) w
  rw [add,add,map_add,map_add,twice,twice,zero_add,add_zero] at zero
  exact eq_neg_of_add_eq_zero_left zero

lemma sign_squared (S : Block n) (i : Fin n) : signAt S i * signAt S i = 1 := by
  rw [← sq,signAt,← pow_mul,mul_comm,pow_mul]
  simp

-- The image of the coordinate blade with index block S under the
-- linear map whose rows are A. Remove the first index recursively.
def blade (A : Fin n → Space n) (S : Block n) : Coeff n :=
  if h : S.Nonempty then
    signAt S (S.min' h) • prepend (A (S.min' h)) (blade A (S.erase (S.min' h)))
  else Pi.single ∅ 1
termination_by S.card
decreasing_by exact Finset.card_erase_lt_of_mem (S.min'_mem h)

lemma empty (A : Fin n → Space n) : blade A ∅ = Pi.single ∅ 1 := by
  rw [blade]
  simp

-- Any index can instead be brought to the front. Two exchanges give
-- one minus sign from the insertion signs and one from antisymmetry.
lemma front (A : Fin n → Space n) (S : Block n) (i) (hi : i ∈ S) :
    blade A S = signAt S i • prepend (A i) (blade A (S.erase i)) := by
  induction S using Finset.strongInductionOn generalizing i with
  | _ S ih =>
    let h : S.Nonempty := ⟨i,hi⟩
    let k := S.min' h
    have hk : k ∈ S := S.min'_mem h
    have first : blade A S = signAt S k • prepend (A k) (blade A (S.erase k)) := by
      conv_lhs => rw [blade,dif_pos h]
    by_cases same : k = i
    · rwa [same] at first
    have lt := lt_of_le_of_ne (S.min'_le i hi) same
    rw [first,ih _ (Finset.erase_ssubset hk) i (Finset.mem_erase.mpr ⟨Ne.symm same,hi⟩),
      ih _ (Finset.erase_ssubset hi) k (Finset.mem_erase.mpr ⟨same,hk⟩),
      Finset.erase_right_comm,map_smul,map_smul,smul_smul,smul_smul,
      signs hk hi lt,interchange (A k),neg_smul,smul_neg,neg_neg]

lemma repeated (A : Fin n → Space n) (S : Block n) (i) (hi : i ∈ S) :
    prepend (A i) (blade A S) = 0 := by
  rw [front A S i hi,map_smul,twice,smul_zero]

lemma blade_degree (A : Fin n → Space n) (S T : Block n) (h : T.card ≠ S.card) :
    blade A S T = 0 := by
  induction S using Finset.strongInductionOn generalizing T with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|⟨i,hi⟩
    · rw [empty,Pi.single_eq_of_ne (by rintro rfl; exact h rfl)]
    rw [front A S i hi,Pi.smul_apply,prepend_apply,Finset.sum_eq_zero,smul_zero]
    intro j hj
    have ne : (T.erase j).card ≠ (S.erase i).card := by
      rw [Finset.card_erase_of_mem hj,Finset.card_erase_of_mem hi]
      have := Finset.card_pos.mpr (show T.Nonempty from ⟨j,hj⟩)
      have := Finset.card_pos.mpr (show S.Nonempty from ⟨i,hi⟩)
      omega
    rw [ih _ (Finset.erase_ssubset hi) _ ne,mul_zero]

def action (A : Fin n → Space n) : Coeff n →ₗ[ℂ] Coeff n where
  toFun v := ∑ S, v S • blade A S
  map_add' u v := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' c v := by simp [Finset.smul_sum,smul_smul]

lemma action_apply (A : Fin n → Space n) (v : Coeff n) :
    action A v = ∑ S, v S • blade A S := rfl

private lemma expand {ι : Type} [Fintype ι] [DecidableEq ι] (v : ι → ℂ) :
    v = ∑ i, v i • (Pi.single i 1 : ι → ℂ) := by
  funext j
  simp [Finset.sum_apply,Pi.single_apply]

lemma action_single (A : Fin n → Space n) (S : Block n) :
    action A (Pi.single S 1) = blade A S := by
  rw [action_apply]
  rw [Finset.sum_eq_single S]
  · simp
  · intro T _ ne
    simp [Pi.single_eq_of_ne ne]
  simp

private lemma coordinate (i : Fin n) (S : Block n) :
    prepend (Pi.single i 1) (Pi.single S 1 : Coeff n) =
      if i ∈ S then 0 else signAt (insert i S) i • Pi.single (insert i S) 1 := by
  funext T
  rw [prepend_apply]
  by_cases hi : i ∈ T
  · rw [Finset.sum_eq_single_of_mem i hi]
    swap
    · intro j _ ne
      simp [Pi.single_eq_of_ne ne]
    by_cases h : i ∈ S
    · have ne : T.erase i ≠ S := fun e => Finset.notMem_erase i T (e.symm ▸ h)
      simp [h,Pi.single_eq_of_ne ne]
    rw [if_neg h,Pi.smul_apply,Pi.single_eq_same]
    by_cases e : T = insert i S
    · subst T
      simp [h]
    have eq : T.erase i ≠ S := fun same => e (by rw [← same,Finset.insert_erase hi])
    simp [Pi.single_eq_of_ne e,Pi.single_eq_of_ne eq]
  rw [Finset.sum_eq_zero (fun j hj => by
    have ne : j ≠ i := fun same => hi (same ▸ hj)
    simp [Pi.single_eq_of_ne ne])]
  have miss := hi
  split
  · rfl
  have ne : T ≠ insert i S := fun e => miss (e.symm ▸ Finset.mem_insert_self _ _)
  simp [Pi.single_eq_of_ne ne]

private lemma move_axis (A : Fin n → Space n) (i : Fin n) (S : Block n) :
    action A (prepend (Pi.single i 1) (Pi.single S 1)) =
      prepend (A i) (action A (Pi.single S 1)) := by
  rw [coordinate,action_single]
  split
  · rename_i hi
    rw [map_zero,repeated A S i hi]
  rename_i hi
  rw [map_smul,action_single,front A _ i (Finset.mem_insert_self _ _),
    Finset.erase_insert hi,smul_smul,sign_squared,one_smul]

private lemma move_axis_all (A : Fin n → Space n) (i : Fin n) (v : Coeff n) :
    action A (prepend (Pi.single i 1) v) = prepend (A i) (action A v) := by
  rw [expand v]
  simp only [map_sum,map_smul,move_axis]

private def prependLeft (v : Coeff n) : Space n →ₗ[ℂ] Coeff n where
  toFun u := prepend u v
  map_add' a b := by
    funext S
    simp [prepend_apply,mul_add,add_mul,Finset.sum_add_distrib]
  map_smul' c a := by
    funext S
    simp only [prepend_apply,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

lemma move (A : Fin n → Space n) (u : Space n) (v : Coeff n) :
    action A (prepend u v) = prepend (∑ i, u i • A i) (action A v) := by
  change action A (prependLeft v u) = prependLeft (action A v) _
  conv_lhs => rw [expand u]
  simp only [map_sum,map_smul]
  exact Finset.sum_congr rfl fun i _ => congrArg (u i • ·) (move_axis_all A i v)

lemma cancel (A D : Fin n → Space n) (inverse : ∀ i, ∑ j, D i j • A j = Pi.single i 1)
    (v : Coeff n) : action A (action D v) = v := by
  have basis (S : Block n) : action A (blade D S) = Pi.single S 1 := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      rcases S.eq_empty_or_nonempty with rfl|⟨i,hi⟩
      · rw [empty,action_single,empty]
      rw [front D _ i hi,map_smul,move,inverse,ih _ (Finset.erase_ssubset hi),
        coordinate,if_neg (Finset.notMem_erase _ _),Finset.insert_erase hi,smul_smul,
        sign_squared,one_smul]
  rw [action_apply D,map_sum]
  simp only [map_smul,basis]
  exact (expand v).symm

end Pullback

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter04
