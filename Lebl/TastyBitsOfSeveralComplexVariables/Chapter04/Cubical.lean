import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.UnitInterval

/-!
# Integral singular cochains for the second Cousin problem

Use the normalized cubical model of singular cohomology. Every continuous
map from a closed cube is allowed. Cochains have integer values and vanish
on maps which ignore a coordinate. With the axes in the displayed order
the boundary signs for opposite faces are +−, −+ and +−.

The comparison below takes local integer data to ordinary cochains on all
singular cubes. Iterated subdivision handles cubes crossing several charts.
Each subdivision adds an edge coboundary so that squares already contained
in a single chart keep their assigned values.
-/

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter04.Cubical
open Set Filter Metric
open scoped Topology

abbrev J := unitInterval
abbrev Plane := J × J
abbrev Box := J × Plane
variable {X : Type} [TopologicalSpace X]
abbrev Edge (X : Type) [TopologicalSpace X] := C(J,X)
abbrev Face (X : Type) [TopologicalSpace X] := C(Plane,X)
abbrev Solid (X : Type) [TopologicalSpace X] := C(Box,X)

def edgeX (Q : Face X) (t : J) : Edge X := ⟨fun s => Q (t,s),by fun_prop⟩
def edgeY (Q : Face X) (t : J) : Edge X := ⟨fun s => Q (s,t),by fun_prop⟩
def faceX (K : Solid X) (t : J) : Face X := ⟨fun p => K (t,p),by fun_prop⟩
def faceY (K : Solid X) (t : J) : Face X := ⟨fun p => K (p.1,t,p.2),by fun_prop⟩
def faceZ (K : Solid X) (t : J) : Face X := ⟨fun p => K (p.1,p.2,t),by fun_prop⟩

def δ (a : Edge X → ℤ) (Q : Face X) :=
  a (edgeX Q 1) - a (edgeX Q 0) - a (edgeY Q 1) + a (edgeY Q 0)
def δ₂ (b : Face X → ℤ) (K : Solid X) :=
  b (faceX K 1) - b (faceX K 0) - b (faceY K 1) + b (faceY K 0) + b (faceZ K 1) - b (faceZ K 0)

lemma coboundary_squared (a : Edge X → ℤ) (K : Solid X) : δ₂ (δ a) K = 0 := by
  simp only [δ₂,δ,edgeX,edgeY,faceX,faceY,faceZ,ContinuousMap.coe_mk]
  ring

def half (u : Bool) (t : J) : J :=
  if u then ⟨(t.val+1)/2,by constructor <;> linarith [t.property.1,t.property.2]⟩
  else ⟨t.val/2,by constructor <;> linarith [t.property.1,t.property.2]⟩
@[fun_prop] lemma continuous_half (u) : Continuous (half u) := by
  cases u <;> unfold half <;> simp only [Bool.false_eq_true,↓reduceIte] <;> fun_prop
@[simp] lemma half_zero : half false 0 = 0 := by ext; norm_num [half]
@[simp] lemma half_one : half true 1 = 1 := by ext; norm_num [half]
@[simp] lemma half_mid : half true 0 = half false 1 := by ext; norm_num [half]

def part (p : Edge X) (u : Bool) : Edge X := ⟨fun s => p (half u s),by fun_prop⟩
def tile (Q : Face X) (u v : Bool) : Face X := ⟨fun p => Q (half u p.1,half v p.2),by fun_prop⟩
def block (K : Solid X) (u v w : Bool) : Solid X :=
  ⟨fun p => K (half u p.1,half v p.2.1,half w p.2.2),by fun_prop⟩
def both (f : Bool → ℤ) := f false + f true
def split1 (a : Edge X → ℤ) (p : Edge X) := both fun u => a (part p u)
def split2 (b : Face X → ℤ) (Q : Face X) := both fun u => both fun v => b (tile Q u v)
def split3 (c : Solid X → ℤ) (K : Solid X) :=
  both fun u => both fun v => both fun w => c (block K u v w)

lemma tile_edge (a : Edge X → ℤ) (Q : Face X) : split2 (δ a) Q = δ (split1 a) Q := by
  simp only [split2,split1,both,δ,edgeX,edgeY,part,tile,ContinuousMap.coe_mk,
    half_zero,half_one,half_mid]
  ring
lemma block_face (b : Face X → ℤ) (K : Solid X) : split3 (δ₂ b) K = δ₂ (split2 b) K := by
  simp only [split3,split2,both,δ₂,faceX,faceY,faceZ,tile,block,ContinuousMap.coe_mk,
    half_zero,half_one,half_mid]
  ring

lemma dist_half (u : Bool) (x y : J) : dist (half u x) (half u y) = dist x y / 2 := by
  change dist (half u x).val (half u y).val = dist x.val y.val / 2
  cases u <;> simp only [half,Bool.false_eq_true,↓reduceIte,Real.dist_eq]
  · rw [← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [← sub_div,add_sub_add_right_eq_sub,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]

lemma dist_J (x y : J) : dist x y ≤ 1 := by
  change dist x.val y.val ≤ 1
  rw [Real.dist_eq,abs_le]
  constructor <;> linarith [x.property.1,x.property.2,y.property.1,y.property.2]

variable {ι : Type} (W : ι → Set X)

def Small {T : Type} [TopologicalSpace T] (Q : C(T,X)) := ∃ i, ∀ z, Q z ∈ W i

-- Pull the open cover back to the parameter cube. The Lebesgue number
-- gives a uniform depth at which all dyadic pieces fit inside charts.
lemma grid {T I : Type} [MetricSpace T] [CompactSpace T] [Nonempty T]
    (side : ∀ x y : T, dist x y ≤ 1)
    (cut : I → C(T,T)) (contract : ∀ i x y, dist (cut i x) (cut i y) ≤ dist x y / 2)
    (op : ∀ i, IsOpen (W i)) (cover : ∀ x, ∃ i, x ∈ W i)
    (P : C(T,X) → Prop) (base : ∀ Q, Small W Q → P Q)
    (step : ∀ Q : C(T,X), (∀ i, P (Q.comp (cut i))) → P Q) (Q : C(T,X)) : P Q := by
  obtain ⟨ε,pos,inside⟩ := lebesgue_number_lemma_of_metric (isCompact_univ (X := T))
    (fun i => (op i).preimage Q.continuous)
    (fun x _ => mem_iUnion.mpr (cover (Q x)))
  have claim (m : ℕ) (e : C(T,T))
      (bound : ∀ x y, dist (e x) (e y) ≤ 2^m * (ε/2) * dist x y) : P (Q.comp e) := by
    induction m generalizing e with
    | zero =>
      obtain ⟨t⟩ := ‹Nonempty T›
      obtain ⟨i,sub⟩ := inside (e t) (mem_univ _)
      apply base
      refine ⟨i,fun z => sub ?_⟩
      rw [mem_ball]
      have a := bound z t
      rw [pow_zero,one_mul] at a
      nlinarith [side z t]
    | succ m ih =>
      apply step
      intro i
      apply ih (e.comp (cut i))
      intro x y
      simp only [ContinuousMap.comp_apply]
      refine (bound _ _).trans ?_
      rw [pow_succ]
      have h := mul_le_mul_of_nonneg_left (contract i x y)
        (show 0 ≤ 2^m * 2 * (ε/2) by positivity)
      linarith
  obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one (half_pos pos) (show (2:ℝ)⁻¹ < 1 by norm_num)
  rw [inv_pow,inv_lt_iff_one_lt_mul₀ (by positivity)] at hm
  apply claim m (ContinuousMap.id T)
  exact fun x y => le_mul_of_one_le_left (dist_nonneg) (by rw [mul_comm]; exact hm.le)

lemma face_grid (op : ∀ i, IsOpen (W i)) (cover : ∀ x, ∃ i, x ∈ W i)
    (P : Face X → Prop) (base : ∀ Q, Small W Q → P Q)
    (step : ∀ Q, (∀ u v, P (tile Q u v)) → P Q) (Q) : P Q := by
  let cut (i : Bool × Bool) : C(Plane,Plane) :=
    ⟨fun p => (half i.1 p.1,half i.2 p.2),by fun_prop⟩
  apply grid W (fun x y => by rw [Prod.dist_eq]; exact max_le (dist_J ..) (dist_J ..))
    cut _ op cover P base (fun R h => step R fun u v => h (u,v)) Q
  intro i x y
  simp only [cut,ContinuousMap.coe_mk,Prod.dist_eq,dist_half]
  rw [max_div_div_right (by norm_num : (0:ℝ) ≤ 2)]

lemma solid_grid (op : ∀ i, IsOpen (W i)) (cover : ∀ x, ∃ i, x ∈ W i)
    (P : Solid X → Prop) (base : ∀ Q, Small W Q → P Q)
    (step : ∀ Q, (∀ u v w, P (block Q u v w)) → P Q) (Q) : P Q := by
  let cut (i : Bool × Bool × Bool) : C(Box,Box) :=
    ⟨fun p => (half i.1 p.1,half i.2.1 p.2.1,half i.2.2 p.2.2),by fun_prop⟩
  apply grid W (fun x y => by
    rw [Prod.dist_eq,Prod.dist_eq]
    exact max_le (dist_J ..) (max_le (dist_J ..) (dist_J ..)))
    cut _ op cover P base (fun R h => step R fun u v w => h (u,v,w)) Q
  intro i x y
  simp only [cut,ContinuousMap.coe_mk,Prod.dist_eq,dist_half]
  rw [max_div_div_right (by norm_num : (0:ℝ) ≤ 2),max_div_div_right (by norm_num : (0:ℝ) ≤ 2)]

def horiz (p : Edge X) : Face X := ⟨fun z => p z.1,by fun_prop⟩
def vert (p : Edge X) : Face X := ⟨fun z => p z.2,by fun_prop⟩
def Normalized₁ (a : Edge X → ℤ) := ∀ x, a (ContinuousMap.const J x) = 0
def Normalized₂ (b : Face X → ℤ) := ∀ p : Edge X, b (horiz p) = 0 ∧ b (vert p) = 0

def omitX (Q : Face X) : Solid X := ⟨fun z => Q z.2,by fun_prop⟩
def omitY (Q : Face X) : Solid X := ⟨fun z => Q (z.1,z.2.2),by fun_prop⟩
def omitZ (Q : Face X) : Solid X := ⟨fun z => Q (z.1,z.2.1),by fun_prop⟩
def Normalized₃ (c : Solid X → ℤ) :=
  ∀ Q : Face X, c (omitX Q) = 0 ∧ c (omitY Q) = 0 ∧ c (omitZ Q) = 0

/-- H²(X, ℤ) = 0 expressed as exactness at the group of normalized
integer-valued singular 2-cochains. -/
def IntegralH2Vanishes (X : Type) [TopologicalSpace X] :=
  ∀ b : Face X → ℤ, Normalized₂ b → (∀ K, δ₂ b K = 0) →
    ∃ a : Edge X → ℤ, Normalized₁ a ∧ ∀ Q, δ a Q = b Q

lemma delta_normal {a : Edge X → ℤ} (ha : Normalized₁ a) : Normalized₂ (δ a) := by
  intro p
  constructor
  · change a (ContinuousMap.const J (p 1)) - a (ContinuousMap.const J (p 0)) - a p + a p = 0
    rw [ha,ha]; ring
  change a p - a p - a (ContinuousMap.const J (p 1)) + a (ContinuousMap.const J (p 0)) = 0
  rw [ha,ha]; ring

lemma delta_two_normal {b : Face X → ℤ} (hb : Normalized₂ b) : Normalized₃ (δ₂ b) := by
  intro Q
  have hor (p) := (hb p).1
  have ver (p) := (hb p).2
  refine ⟨?_,?_,?_⟩
  · change b Q - b Q - b (vert (edgeX Q 1)) + b (vert (edgeX Q 0)) +
      b (vert (edgeY Q 1)) - b (vert (edgeY Q 0)) = 0
    rw [ver,ver,ver,ver]; ring
  · change b (vert (edgeX Q 1)) - b (vert (edgeX Q 0)) - b Q + b Q +
      b (horiz (edgeY Q 1)) - b (horiz (edgeY Q 0)) = 0
    rw [ver,ver,hor,hor]; ring
  change b (horiz (edgeX Q 1)) - b (horiz (edgeX Q 0)) - b (horiz (edgeY Q 1)) +
    b (horiz (edgeY Q 0)) + b Q - b Q = 0
  rw [hor,hor,hor,hor]; ring

variable {W} (b : Face X → ℤ) (d : Edge X → ℤ)

-- The value on a large square is the sum over its four children,
-- corrected by the signed changes along its four outer edges.
def refineAt : ℕ → Face X → ℤ
  | 0 => b
  | n+1 => fun Q => split2 (refineAt n) Q + δ d Q

lemma normal (hb : Normalized₂ b) (hd : Normalized₁ d) (n : ℕ) : Normalized₂ (refineAt b d n) := by
  induction n with
  | zero => exact hb
  | succ n ih =>
    intro p
    have e := delta_normal hd p
    constructor
    · have h (u v) : refineAt b d n (tile (horiz p) u v) = 0 := (ih (part p u)).1
      simp [refineAt,split2,both,h,e.1]
    have h (u v) : refineAt b d n (tile (vert p) u v) = 0 := (ih (part p v)).2
    simp [refineAt,split2,both,h,e.2]

lemma refine_closed (K : Solid X) (n : ℕ) :
    δ₂ (refineAt b d (n+1)) K = split3 (δ₂ (refineAt b d n)) K := by
  rw [block_face]
  have e := coboundary_squared d K
  simp only [refineAt,δ₂] at e ⊢
  linear_combination e

variable (op : ∀ i, IsOpen (W i)) (cover : ∀ x, ∃ i, x ∈ W i)
  (fixed : ∀ Q, Small W Q → split2 b Q + δ d Q = b Q)
  (closed : ∀ K, Small W K → δ₂ b K = 0)

include fixed in
lemma stationary (Q : Face X) (h : Small W Q) (n : ℕ) : refineAt b d n Q = b Q := by
  induction n generalizing Q with
  | zero => rfl
  | succ n ih =>
    have eq (u v) : refineAt b d n (tile Q u v) = b (tile Q u v) := by
      obtain ⟨i,hi⟩ := h
      exact ih _ ⟨i,fun p => hi _⟩
    simpa only [refineAt,split2,both,eq] using fixed Q h

include op cover fixed in
lemma stable (Q : Face X) : ∃ v, ∀ᶠ n in atTop, refineAt b d n Q = v := by
  induction Q using face_grid W op cover with
  | base Q h => exact ⟨_,Eventually.of_forall (stationary b d fixed Q h)⟩
  | step Q ih =>
    choose v ev using ih
    refine ⟨both (fun u => both fun w => v u w) + δ d Q,?_⟩
    apply eventually_atTop.2
    obtain ⟨N,hN⟩ := eventually_atTop.1 (eventually_all.mpr fun u => eventually_all.mpr (ev u))
    refine ⟨N+1,fun n hn => ?_⟩
    cases n with
    | zero => omega
    | succ n =>
      have eq := hN n (by omega)
      simp only [refineAt,split2,both,eq]

include op cover closed in
lemma eventual_closed (K : Solid X) : ∀ᶠ n in atTop, δ₂ (refineAt b d n) K = 0 := by
  induction K using solid_grid W op cover with
  | base K h =>
    apply Eventually.of_forall
    intro n
    induction n generalizing K with
    | zero => exact closed K h
    | succ n ih =>
      have eq (u v w) : δ₂ (refineAt b d n) (block K u v w) = 0 := by
        obtain ⟨i,hi⟩ := h
        exact ih _ ⟨i,fun p => hi _⟩
      simp [refine_closed,split3,both,eq]
  | step K ih =>
    obtain ⟨N,hN⟩ := eventually_atTop.1 (eventually_all.mpr fun u =>
      eventually_all.mpr fun v => eventually_all.mpr (ih u v))
    refine eventually_atTop.2 ⟨N+1,fun n hn => ?_⟩
    cases n with
    | zero => omega
    | succ n =>
      have eq := hN n (by omega)
      simp [refine_closed,split3,both,eq]

-- Take the eventual value separately on each singular square. On
-- any one cube the six boundary values stabilize simultaneously.
include op cover fixed closed in
lemma extend_small (hb : Normalized₂ b) (hd : Normalized₁ d) (van : IntegralH2Vanishes X) :
    ∃ a : Edge X → ℤ, Normalized₁ a ∧ ∀ Q, Small W Q → δ a Q = b Q := by
  choose c limit using stable b d op cover fixed
  have norm : Normalized₂ c := by
    intro p
    obtain ⟨n,h,k⟩ := ((limit (horiz p)).and (limit (vert p))).exists
    rw [← h,← k]
    exact normal b d hb hd n p
  have cocycle (K) : δ₂ c K = 0 := by
    obtain ⟨n,e,a₁,a₀,b₁,b₀,c₁,c₀⟩ := ((eventual_closed b d op cover closed K).and
      ((limit (faceX K 1)).and ((limit (faceX K 0)).and ((limit (faceY K 1)).and
        ((limit (faceY K 0)).and ((limit (faceZ K 1)).and (limit (faceZ K 0)))))))).exists
    simpa only [δ₂,a₁,a₀,b₁,b₀,c₁,c₀] using e
  obtain ⟨a,ha,da⟩ := van c norm cocycle
  refine ⟨a,ha,fun Q h => ?_⟩
  obtain ⟨n,hn⟩ := (limit Q).exists
  rw [da,← hn]
  exact stationary b d fixed Q h n

open Classical in
def localize {T : Type} [TopologicalSpace T] (W : ι → Set X)
    (f : ι → C(T,X) → ℤ) (Q : C(T,X)) : ℤ :=
  if h : Small W Q then f h.choose Q else 0

lemma localize_eq {T : Type} [TopologicalSpace T] {f : ι → C(T,X) → ℤ}
    (Q : C(T,X)) (i : ι) (h : ∀ z, Q z ∈ W i)
    (agree : ∀ j, (∀ z, Q z ∈ W j) → f j Q = f i Q) : localize W f Q = f i Q := by
  have small : Small W Q := ⟨i,h⟩
  unfold localize
  rw [dif_pos small]
  exact agree _ small.choose_spec

variable (A : ι → Edge X → ℤ) (φ : ι → ι → X → ℤ)
  (changeChart : ∀ i j (p : Edge X), (∀ t, p t ∈ W i) → (∀ t, p t ∈ W j) →
    A i p - A j p = φ i j (p 1) - φ i j (p 0))

-- Measuring an edge as a whole or in halves may give different
-- values. The difference is independent of the chart, since the
-- change of chart is itself an endpoint difference.
def defect (a : Edge X → ℤ) (p : Edge X) := a p - split1 a p

include changeChart in
lemma surface (Q : Face X) (i : ι) (h : ∀ z, Q z ∈ W i) :
    localize W (fun j => δ (A j)) Q = δ (A i) Q := by
  apply localize_eq Q i h
  intro j k
  have x (t) := changeChart j i (edgeX Q t) (fun s => k (t,s)) (fun s => h (t,s))
  have y (t) := changeChart j i (edgeY Q t) (fun s => k (s,t)) (fun s => h (s,t))
  unfold δ
  simp only [edgeX,edgeY,ContinuousMap.coe_mk] at x y ⊢
  linear_combination x 1 - x 0 - y 1 + y 0

include changeChart in
lemma boundary (p : Edge X) (i : ι) (h : ∀ z, p z ∈ W i) :
    localize W (fun j => defect (A j)) p = defect (A i) p := by
  apply localize_eq p i h
  intro j k
  have edge := changeChart j i p k h
  have piece (u) := changeChart j i (part p u) (fun s => k _) (fun s => h _)
  have l := piece false
  have r := piece true
  simp only [defect,split1,both,part,ContinuousMap.coe_mk,
    half_zero,half_one,half_mid] at l r ⊢
  linear_combination edge - l - r

-- Local edge cochains with compatible boundary differences yield
-- a global edge cochain with the same coboundary on each chart.
include op cover changeChart in
lemma comparison (normalized : ∀ i, Normalized₁ (A i)) (van : IntegralH2Vanishes X) :
    ∃ a : Edge X → ℤ, Normalized₁ a ∧ ∀ i Q, (∀ z, Q z ∈ W i) → δ a Q = δ (A i) Q := by
  let b := localize W (fun j => δ (A j))
  let d := localize W (fun j => defect (A j))
  have fixed (Q : Face X) (h : Small W Q) : split2 b Q + δ d Q = b Q := by
    obtain ⟨i,hi⟩ := h
    have tiles (u v) : b (tile Q u v) = δ (A i) (tile Q u v) :=
      surface A φ changeChart _ i (fun p => hi _)
    have x (t) : d (edgeX Q t) = defect (A i) (edgeX Q t) :=
      boundary A φ changeChart _ i (fun s => hi _)
    have y (t) : d (edgeY Q t) = defect (A i) (edgeY Q t) :=
      boundary A φ changeChart _ i (fun s => hi _)
    have subdivision : split2 b Q = δ (split1 (A i)) Q := by
      rw [← tile_edge]; simp only [split2,both,tiles]
    rw [subdivision,show b Q = δ (A i) Q from surface A φ changeChart Q i hi]
    simp only [δ,x,y,defect]
    ring
  have closed (K : Solid X) (h : Small W K) : δ₂ b K = 0 := by
    obtain ⟨i,hi⟩ := h
    have x (t) : b (faceX K t) = δ (A i) (faceX K t) :=
      surface A φ changeChart _ i (fun s => hi _)
    have y (t) : b (faceY K t) = δ (A i) (faceY K t) :=
      surface A φ changeChart _ i (fun s => hi _)
    have z (t) : b (faceZ K t) = δ (A i) (faceZ K t) :=
      surface A φ changeChart _ i (fun s => hi _)
    simpa only [δ₂,x,y,z] using coboundary_squared (A i) K
  have hb : Normalized₂ b := by
    intro p
    constructor <;> unfold b localize <;> split
    · exact (delta_normal (normalized _) p).1
    · rfl
    · exact (delta_normal (normalized _) p).2
    · rfl
  have hd : Normalized₁ d := by
    intro x
    obtain ⟨i,hi⟩ := cover x
    have e : d (ContinuousMap.const J x) = defect (A i) (ContinuousMap.const J x) :=
      boundary A φ changeChart _ i (fun _ => hi)
    rw [e]
    change A i (ContinuousMap.const J x) - (A i (ContinuousMap.const J x) +
      A i (ContinuousMap.const J x)) = 0
    rw [normalized i]; ring
  obtain ⟨a,ha,da⟩ := extend_small b d op cover fixed closed hb hd van
  exact ⟨a,ha,fun i Q h => (da Q ⟨i,h⟩).trans (surface A φ changeChart Q i h)⟩

-- For a small edge use one patch containing it. Subtract the two
-- endpoint values of the integer correction for that patch.
open Classical in
def endpoint (W : ι → Set X) (φ : ι → ι → X → ℤ) (i : ι) (p : Edge X) :=
  if h : Small W p then φ i h.choose (p 1) - φ i h.choose (p 0) else 0

include op cover in
lemma solve_edges (φ : ι → ι → X → ℤ) (van : IntegralH2Vanishes X)
    (triple : ∀ i j k x y, x ∈ W i → x ∈ W j → x ∈ W k → y ∈ W i → y ∈ W j → y ∈ W k →
      φ i j x + φ j k x - φ i k x = φ i j y + φ j k y - φ i k y) :
    ∃ b : ι → Edge X → ℤ, (∀ i, Normalized₁ (b i)) ∧
      (∀ i Q, (∀ z, Q z ∈ W i) → δ (b i) Q = 0) ∧
      ∀ i j (p : Edge X), (∀ t, p t ∈ W i) → (∀ t, p t ∈ W j) →
        b i p - b j p = φ i j (p 1) - φ i j (p 0) := by
  let A := endpoint W φ
  have change (i j) (p : Edge X) (hi : ∀ t, p t ∈ W i) (hj : ∀ t, p t ∈ W j) :
      A i p - A j p = φ i j (p 1) - φ i j (p 0) := by
    have h : Small W p := ⟨i,hi⟩
    simp only [A,endpoint,dif_pos h]
    linear_combination -(triple i j h.choose (p 1) (p 0) (hi 1) (hj 1) (h.choose_spec 1)
      (hi 0) (hj 0) (h.choose_spec 0))
  have norm (i) : Normalized₁ (A i) := by
    intro x
    unfold A endpoint
    split <;> simp
  obtain ⟨a,ha,da⟩ := comparison op cover A φ change norm van
  refine ⟨fun i p => A i p - a p,fun i x => sub_eq_zero.mpr ((norm i x).trans (ha x).symm),?_,?_⟩
  · intro i Q h
    have t := da i Q h
    unfold δ at t ⊢
    linear_combination -t
  intro i j p hi hj
  rw [sub_sub_sub_cancel_right]
  exact change i j p hi hj

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter04.Cubical
