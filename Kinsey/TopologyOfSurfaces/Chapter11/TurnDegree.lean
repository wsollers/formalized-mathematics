import Kinsey.TopologyOfSurfaces.Chapter11.SphereDegrees
import Kinsey.TopologyOfSurfaces.Chapter11.Turns

/-! The winding number of a nonzero planar field on the circle is the degree of
the normalized field. Logarithms of quotients of consecutive values, summed
around a fine subdivision of the circle, count the turns on one side and the
copies of the four-edge cycle on the other. -/

namespace Kinsey.TopologyOfSurfaces.Chapter11
open Chapter02 Chapter06 Chapter07 Chapter08 Octahedra Metric Set Filter Topology
open scoped Real
noncomputable section
namespace TurnDegree

section Values
variable {V : Type} (F : List V → ℂ) (long : ∀ t : List V, 3 ≤ t.length → F t = 0)
  (rep : ∀ v t, F (v::v::t) = 0) (swap : ∀ v w t, F (v::w::t) + F (w::v::t) = 0)

lemma prepend_atom (v : V) (t : List V) : prepend v (atom t) = atom (v::t) :=
  onAtom (fun s => atom (v :: s)) t

include long rep swap in
lemma vanish {x : Chain (List V)} (h : Rel V x) : definition_6_7 F x = 0 ∧
    (∀ v, definition_6_7 F (prepend v x) = 0) ∧
    ∀ v w, definition_6_7 F (prepend v (prepend w x)) = 0 := by
  have deep (a b c : V) (x : Chain (List V)) :
      definition_6_7 F (prepend a (prepend b (prepend c x))) = 0 := by
    refine onGenerators ((((definition_6_7 F).comp (prepend a)).comp (prepend b)).comp
      (prepend c)) (fun t => ?_) x
    simp only [LinearMap.comp_apply,prepend_atom,onAtom]
    exact long _ (by simp)
  induction h with
  | zero => simp
  | plus _ _ p q =>
    refine ⟨?_,fun v => ?_,fun v w => ?_⟩
    · rw [map_add,p.1,q.1,add_zero]
    · rw [map_add,map_add,p.2.1,q.2.1,add_zero]
    · rw [map_add,map_add,map_add,p.2.2,q.2.2,add_zero]
  | scale a _ p =>
    refine ⟨?_,fun v => ?_,fun v w => ?_⟩
    · rw [map_smul,p.1,smul_zero]
    · rw [map_smul,map_smul,p.2.1,smul_zero]
    · rw [map_smul,map_smul,map_smul,p.2.2,smul_zero]
  | head v _ p => exact ⟨p.2.1 v,fun u => p.2.2 u v,fun u w => deep u w v _⟩
  | repeated v t =>
    simp only [prepend_atom,onAtom]
    exact ⟨rep v t,fun _ => long _ (by simp),fun _ _ => long _ (by simp)⟩
  | flip v w t =>
    simp only [map_add,prepend_atom,onAtom]
    exact ⟨swap v w t,fun _ => by rw [long _ (by simp),long _ (by simp),add_zero],
      fun _ _ => by rw [long _ (by simp),long _ (by simp),add_zero]⟩

def evaluate : Alternating V →ₗ[ℤ] ℂ :=
  (signs V).liftQ (definition_6_7 F) fun _ h => (vanish F long rep swap h).1

lemma evaluate_word (t : List V) : evaluate F long rep swap (word t) = F t :=
  ((signs V).liftQ_apply _ _).trans (onAtom F t)
end Values

variable {V W : Type}

def onPair (d : V → V → ℂ) : List V → ℂ
  | [u,v] => d u v
  | _ => 0

def onPoint (b : V → ℂ) : List V → ℂ
  | [v] => b v
  | _ => 0

def edgeSum (d : V → V → ℂ) (h : ∀ u v, d u v + d v u = 0) : Alternating V →ₗ[ℤ] ℂ :=
  evaluate (onPair d)
    (fun t ht => by
      match t, ht with
      | _::_::_::_, _ => rfl)
    (fun v t => by
      cases t with
      | nil => exact self_eq_neg.mp (eq_neg_of_add_eq_zero_left (h v v))
      | cons => rfl)
    (fun v w t => by
      cases t with
      | nil => exact h v w
      | cons => exact add_zero 0)

def pointSum (b : V → ℂ) : Alternating V →ₗ[ℤ] ℂ :=
  evaluate (onPoint b)
    (fun t ht => by
      match t, ht with
      | _::_::_::_, _ => rfl)
    (fun _ _ => rfl) (fun _ _ _ => add_zero 0)

lemma edgeSum_word (d : V → V → ℂ) (h) (u v : V) : edgeSum d h (word [u,v]) = d u v :=
  evaluate_word _ _ _ _ _

lemma pointSum_word (b : V → ℂ) (v : V) : pointSum b (word [v]) = b v :=
  evaluate_word _ _ _ _ _

lemma edge_diff (u v : V) : diff V (word [u,v]) = word [v] - word [u] := by
  rw [← coneWord,coneDiff,← coneWord v [],coneDiff]
  have z : diff V (word []) = 0 := by
    change (signs V).mkQ (deletion V (atom [])) = 0
    rw [deletion,onAtom]
    exact map_zero _
  rw [z,map_zero,sub_zero,coneWord,coneWord]

lemma compare {X : Type} (K : Supports V X) (a c : Alternating V →ₗ[ℤ] ℂ) (b : V → ℂ)
    (h : ∀ x, ∀ u ∈ K.face x, ∀ v ∈ K.face x,
      a (word [u,v]) = c (word [u,v]) + (b v - b u))
    {w : Alternating V} (hw : w ∈ supported K 1) (z : diff V w = 0) : a w = c w := by
  have sub : supported K 1 ≤ LinearMap.eqLocus a (c + (pointSum b).comp (diff V)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t,len,⟨x,hx⟩,rfl⟩
    obtain ⟨u,v,rfl⟩ := List.length_eq_two.mp len
    change a (word [u,v]) = c (word [u,v]) + pointSum b (diff V (word [u,v]))
    rw [edge_diff,map_sub,pointSum_word,pointSum_word]
    exact h x u (hx u (by simp)) v (hx v (by simp))
  have e := sub hw
  change a w = c w + pointSum b (diff V w) at e
  rwa [z,map_zero,add_zero] at e

/-! ### Logarithms of quotients -/

def angle (c : V → ℂ) (u v : V) : ℂ := Complex.log (c v / c u) - Complex.log (c u / c v)

lemma angle_swap (c : V → ℂ) (u v : V) : angle c u v + angle c v u = 0 := by
  unfold angle; ring

lemma log_join {x y : ℂ} (hx : 0 < x.re) (hy : 0 ≤ y.re) (ne : y ≠ 0) :
    Complex.log (x*y) = Complex.log x + Complex.log y := by
  have nx : x ≠ 0 := by rintro rfl; simp at hx
  refine (Complex.log_mul_eq_add_log_iff nx ne).mpr ?_
  have a := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (.inl hx))
  have b := abs_le.mp (Complex.abs_arg_le_pi_div_two_iff.mpr hy)
  constructor <;> linarith [a.1,a.2,b.1,b.2]

lemma log_square {a b p q : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hp : 0 < (p/a).re)
    (hq : 0 < (q/b).re) (hab : 0 ≤ (b/a).re) (hpq : 0 < (q/p).re) :
    Complex.log (b/a) = Complex.log (q/p) + Complex.log (p/a) - Complex.log (q/b) := by
  have np : p ≠ 0 := by rintro rfl; simp at hp
  have l := log_join hq hab (div_ne_zero hb ha)
  have r := log_join hpq hp.le (div_ne_zero np ha)
  rw [show q/b*(b/a) = q/a by field_simp] at l
  rw [show q/p*(p/a) = q/a by field_simp] at r
  linear_combination r - l

lemma flip_re {a b : ℂ} : (a/b).re = (b/a).re * Complex.normSq (a/b) := by
  rw [← inv_div a b,Complex.inv_re]
  by_cases h : Complex.normSq (a/b) = 0
  · have := Complex.normSq_eq_zero.mp h
    simp [this]
  · field_simp

lemma flip_pos {a b : ℂ} (h : 0 < (a/b).re) : 0 < (b/a).re := by
  have e := flip_re (a := a) (b := b)
  by_contra! n
  nlinarith [Complex.normSq_nonneg (a/b)]

lemma flip_nonneg {a b : ℂ} (h : 0 ≤ (a/b).re) : 0 ≤ (b/a).re := by
  rw [flip_re]
  exact mul_nonneg h (Complex.normSq_nonneg _)

lemma angle_square {c : W → ℂ} {g : V → ℂ} {φ : V → W} (nc : ∀ i, c i ≠ 0) {u v : V}
    (hu : 0 < (g u / c (φ u)).re) (hv : 0 < (g v / c (φ v)).re)
    (edge : 0 ≤ (c (φ v) / c (φ u)).re) (near : 0 < (g v / g u).re) :
    angle c (φ u) (φ v) = angle g u v +
      (-2*Complex.log (g v / c (φ v)) - -2*Complex.log (g u / c (φ u))) := by
  have a := log_square (nc _) (nc _) hu hv edge near
  have b := log_square (nc _) (nc _) hv hu (flip_nonneg edge) (flip_pos near)
  unfold angle
  linear_combination a - b

/-! ### The circle as a subset of the plane -/

def plane (x : Sphere 1) : ℂ := ⟨x.val 0,x.val 1⟩

lemma plane_cont : Continuous plane := by
  have h : plane = fun x => (x.val 0 : ℂ) + (x.val 1 : ℂ) * Complex.I := by
    funext x
    exact Complex.ext (by simp [plane]) (by simp [plane])
  rw [h]
  fun_prop

lemma plane_norm (x : Sphere 1) : ‖plane x‖ = 1 := by
  have h := Chapter10.unit x
  rw [EuclideanSpace.norm_eq,Fin.sum_univ_two] at h
  rw [Complex.norm_def,Complex.normSq_apply]
  simpa [plane,← sq] using h

lemma plane_ne (x : Sphere 1) : plane x ≠ 0 := by
  intro h
  have := plane_norm x
  simp [h] at this

def onCircle (z : ℂ) (h : ‖z‖ = 1) : Sphere 1 :=
  ⟨WithLp.toLp 2 ![z.re,z.im],by
    rw [mem_sphere,dist_zero_right,EuclideanSpace.norm_eq,Fin.sum_univ_two]
    rw [Complex.norm_def,Complex.normSq_apply] at h
    simpa [← sq] using h⟩

@[simp] lemma plane_onCircle (z : ℂ) (h : ‖z‖ = 1) : plane (onCircle z h) = z := rfl

lemma plane_inj : Function.Injective plane := by
  intro x y h
  refine Subtype.ext ?_
  ext i
  fin_cases i
  · exact congrArg Complex.re h
  · exact congrArg Complex.im h

def around (t : unitInterval) : Sphere 1 := onCircle (loop t) (loop_norm t)

lemma onCircle_cont {X : Type} [TopologicalSpace X] {f : X → ℂ} (hf : Continuous f)
    (h : ∀ x, ‖f x‖ = 1) : Continuous fun x => onCircle (f x) (h x) := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
  fin_cases i
  · exact Complex.continuous_re.comp hf
  · exact Complex.continuous_im.comp hf

lemma around_cont : Continuous around :=
  onCircle_cont (by unfold loop; fun_prop) _

lemma around_surj : Function.Surjective around := by
  intro x
  obtain ⟨t,ht⟩ : ∃ t : unitInterval, loop t = plane x := by
    let r := toIcoMod Real.two_pi_pos 0 (Complex.arg (plane x))
    have hr : r ∈ Ico 0 (0+2*π) := toIcoMod_mem_Ico _ _ _
    rw [zero_add] at hr
    refine ⟨⟨r/(2*π),div_nonneg hr.1 Real.two_pi_pos.le,
      (div_le_one Real.two_pi_pos).mpr hr.2.le⟩,?_⟩
    have e : r = Complex.arg (plane x) - toIcoDiv Real.two_pi_pos 0 (Complex.arg (plane x)) •
      (2*π) := rfl
    change Complex.exp (((r/(2*π) : ℝ) : ℂ)*period) = _
    have s : ((r/(2*π) : ℝ) : ℂ)*period = (r : ℂ)*Complex.I := by
      unfold period
      have : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
      push_cast
      field_simp
    rw [s,e]
    have k := Complex.norm_mul_exp_arg_mul_I (plane x)
    rw [plane_norm,Complex.ofReal_one,one_mul] at k
    refine Eq.trans (Complex.exp_eq_exp_iff_exists_int.mpr
      ⟨-toIcoDiv Real.two_pi_pos 0 (Complex.arg (plane x)),?_⟩) k
    push_cast [zsmul_eq_mul]
    ring
  exact ⟨t,plane_inj ht⟩

lemma around_eq {s t : unitInterval} (h : around s = around t) :
    s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
  have e : loop s = loop t := congrArg plane h
  obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp e
  have d : (s.val : ℂ) = t.val + n := by
    apply mul_right_cancel₀ period_ne
    rw [hn]
    unfold period
    ring
  have d' : s.val = t.val + n := by exact_mod_cast d
  have a := s.property; have b := t.property
  have lo : (-2 : ℝ) < n := by linarith [a.1,b.2]
  have hi : (n : ℝ) < 2 := by linarith [a.2,b.1]
  have lo' : -2 < n := by exact_mod_cast lo
  have hi' : n < 2 := by exact_mod_cast hi
  obtain rfl | rfl | rfl : n = -1 ∨ n = 0 ∨ n = 1 := by omega
  · push_cast at d'
    exact .inr (.inl ⟨Subtype.ext (show s.val = 0 by linarith [a.1,b.2]),
      Subtype.ext (show t.val = 1 by linarith [a.1,b.2])⟩)
  · exact .inl (Subtype.ext (by simpa using d'))
  · push_cast at d'
    exact .inr (.inr ⟨Subtype.ext (show s.val = 1 by linarith [a.2,b.1]),
      Subtype.ext (show t.val = 0 by linarith [a.2,b.1])⟩)

/-- A field with lift count `k` is the `k`-th power up to an exponential. -/
lemma power_form (v : C(Sphere 1,ℂ)) {k : ℤ} (h : Turns (fun t => v (around t)) k) :
    ∃ a : C(Sphere 1,ℂ), ∀ x, v x = plane x ^ k * Complex.exp (a x) := by
  obtain ⟨_,L,hL,hk⟩ := h
  let g : C(unitInterval,ℂ) := ⟨fun t => L t - k*(t.val*period),by fun_prop⟩
  have q : IsQuotientMap around := .of_surjective_continuous around_surj around_cont
  have ends : g 0 = g 1 := by
    change L 0 - k*((0 : ℝ)*period) = L 1 - k*((1 : ℝ)*period)
    push_cast
    linear_combination -hk
  let p : C(unitInterval,Sphere 1) := ⟨around,around_cont⟩
  have fac : Function.FactorsThrough g p := by
    intro s t e
    rcases around_eq e with rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rfl
    · exact ends
    · exact ends.symm
  let a : C(Sphere 1,ℂ) := IsQuotientMap.lift (f := p) q g fac
  refine ⟨a,fun x => ?_⟩
  obtain ⟨t,rfl⟩ := around_surj x
  have e : a (around t) = g t :=
    DFunLike.congr_fun (IsQuotientMap.lift_comp (f := p) q g fac) t
  rw [e]
  change v (around t) = loop t ^ k * Complex.exp (L t - k*(t.val*period))
  rw [loop,← Complex.exp_int_mul,← Complex.exp_add,add_sub_cancel,hL]

/-! ### Fine subdivisions -/

lemma near_diagonal (v : C(Sphere 1,ℂ)) (hv : ∀ x, v x ≠ 0) (a : C(Sphere 1,ℂ)) {k : ℤ}
    (form : ∀ x, v x = plane x ^ k * Complex.exp (a x)) :
    ∃ δ > 0, ∀ x y : Sphere 1, dist x y < δ → 0 < (v y / v x).re ∧
      0 < (plane y / plane x).re ∧ Complex.log (v y / v x) =
        k * Complex.log (plane y / plane x) + (a y - a x) := by
  let N : Set (Sphere 1 × Sphere 1) := {p | 0 < (v p.2 / v p.1).re ∧
      0 < (plane p.2 / plane p.1).re ∧ Complex.log (v p.2 / v p.1) =
        k * Complex.log (plane p.2 / plane p.1) + (a p.2 - a p.1)}
  have cv : Continuous fun p : Sphere 1 × Sphere 1 => v p.2 / v p.1 :=
    (v.continuous.comp continuous_snd).div (v.continuous.comp continuous_fst) fun p => hv p.1
  have cp : Continuous fun p : Sphere 1 × Sphere 1 => plane p.2 / plane p.1 :=
    (plane_cont.comp continuous_snd).div (plane_cont.comp continuous_fst) fun p => plane_ne p.1
  have nbhd (x : Sphere 1) : N ∈ 𝓝 (x,x) := by
    have one : ∀ᶠ p : Sphere 1 × Sphere 1 in 𝓝 (x,x), 0 < (v p.2 / v p.1).re := by
      refine (Complex.continuous_re.comp cv).continuousAt.eventually_const_lt ?_
      change 0 < (v x / v x).re
      rw [div_self (hv x)]; norm_num
    have two : ∀ᶠ p : Sphere 1 × Sphere 1 in 𝓝 (x,x), 0 < (plane p.2 / plane p.1).re := by
      refine (Complex.continuous_re.comp cp).continuousAt.eventually_const_lt ?_
      change 0 < (plane x / plane x).re
      rw [div_self (plane_ne x)]; norm_num
    let E (p : Sphere 1 × Sphere 1) : ℂ :=
      k * Complex.log (plane p.2 / plane p.1) + (a p.2 - a p.1)
    have zero : E (x,x) = 0 := by
      change k * Complex.log (plane x / plane x) + (a x - a x) = 0
      rw [div_self (plane_ne x)]; simp
    have cE : ContinuousAt E (x,x) := by
      refine ContinuousAt.add (ContinuousAt.mul continuousAt_const
        (ContinuousAt.clog cp.continuousAt ?_)) ?_
      · change plane x / plane x ∈ Complex.slitPlane
        rw [div_self (plane_ne x)]
        exact Complex.one_mem_slitPlane
      · exact ((a.continuous.comp continuous_snd).sub
          (a.continuous.comp continuous_fst)).continuousAt
    have three : ∀ᶠ p in 𝓝 (x,x), ‖E p‖ < π := by
      refine cE.norm.eventually_lt_const ?_
      change ‖E (x,x)‖ < π
      rw [zero,norm_zero]
      exact Real.pi_pos
    filter_upwards [one,two,three] with p h1 h2 h3
    refine ⟨h1,h2,?_⟩
    have im := abs_lt.mp ((Complex.abs_im_le_norm (E p)).trans_lt h3)
    change _ = E p
    rw [← Complex.log_exp im.1 im.2.le]
    congr 1
    change _ = Complex.exp (k * Complex.log (plane p.2 / plane p.1) + (a p.2 - a p.1))
    rw [Complex.exp_add,Complex.exp_int_mul,Complex.exp_log
      (div_ne_zero (plane_ne _) (plane_ne _)),Complex.exp_sub,form,form,div_zpow]
    field_simp
  have unif : N ∈ uniformity (Sphere 1) := by
    rw [← nhdsSet_diagonal_eq_uniformity,mem_nhdsSet_iff_forall]
    rintro ⟨x,y⟩ (rfl : x = y)
    exact nbhd x
  obtain ⟨δ,pos,h⟩ := Metric.mem_uniformity_dist.mp unif
  exact ⟨δ,pos,fun x y d => h d⟩

/-- One subdivision serves the map, the identity and the distance at once. -/
lemma fine (K : Frame (Sphere 1)) (f : C(Sphere 1,Sphere 1)) {δ : ℝ} (pos : 0 < δ) :
    ∃ n, ∃ φ ψ : (K.iter n).V → K.V, Approx K K f n φ ∧ Approx K K id n ψ ∧
      ∀ x, ∀ i ∈ (K.iter n).support.face x, ∀ j ∈ (K.iter n).support.face x,
        dist ((K.iter n).support.vertex i) ((K.iter n).support.vertex j) < δ := by
  let c (p : K.V × K.V × Sphere 1) : Set (Sphere 1) :=
    f ⁻¹' Star K.support p.1 ∩ (Star K.support p.2.1 ∩ ball p.2.2 (δ/4))
  obtain ⟨n,h⟩ := p184_l17 K c
    (fun p => ((K.star_open p.1).preimage f.continuous).inter
      ((K.star_open p.2.1).inter isOpen_ball)) (fun x => by
        obtain ⟨i,hi⟩ := K.support.inhabited (f x)
        obtain ⟨j,hj⟩ := K.support.inhabited x
        exact ⟨(i,j,x),hi,hj,mem_ball_self (by positivity)⟩)
  choose g hg using h
  refine ⟨n,fun v => (g v).1,fun v => (g v).2.1,
    p184_l22 f.continuous fun v => ?_,p184_l22 continuous_id fun v => ?_,fun x i hi j hj => ?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact (hg v hx).1
  · rintro _ ⟨x,hx,rfl⟩
    exact (hg v hx).2.1
  · have self (i) : (K.iter n).support.vertex i ∈ Star (K.iter n).support i := by
      change i ∈ (K.iter n).support.face _
      rw [(K.iter n).support.point]
      exact mem_singleton i
    have close (i) (hi : i ∈ (K.iter n).support.face x) :
        dist ((K.iter n).support.vertex i) x < δ/2 := by
      have a := mem_ball.mp (hg i (self i)).2.2
      have b := mem_ball.mp (hg i (show x ∈ Star _ i from hi)).2.2
      calc _ ≤ _ := dist_triangle_right _ _ (g i).2.2
        _ < δ/4 + δ/4 := add_lt_add a b
        _ = δ/2 := by ring
    calc _ ≤ _ := dist_triangle_right _ _ x
      _ < δ/2 + δ/2 := add_lt_add (close i hi) (close j hj)
      _ = δ := by ring

/-! ### The four-edge cycle -/

def compass (v : Fin 2 × Bool) : ℂ :=
  if v.1 = 0 then (if v.2 then 1 else -1) else (if v.2 then Complex.I else -Complex.I)

lemma compass_ne (v : Fin 2 × Bool) : compass v ≠ 0 := by
  obtain ⟨i,b⟩ := v
  fin_cases i <;> cases b <;> simp [compass]

lemma compass_star {x : Sphere 1} {v : Fin 2 × Bool}
    (h : v ∈ (octahedron 1).support.face x) : 0 < (plane x / compass v).re := by
  have p := (in_face x v).mp h
  obtain ⟨i,b⟩ := v
  fin_cases i <;> cases b <;> simpa [part,compass,plane,div_neg,Complex.div_re] using p

lemma compass_edge {x : Sphere 1} {u v : Fin 2 × Bool}
    (hu : u ∈ (octahedron 1).support.face x) (hv : v ∈ (octahedron 1).support.face x) :
    0 ≤ (compass v / compass u).re := by
  have a := (in_face x u).mp hu
  have b := (in_face x v).mp hv
  obtain ⟨i,s⟩ := u
  obtain ⟨j,t⟩ := v
  fin_cases i <;> fin_cases j <;> cases s <;> cases t <;>
    simp [part,compass,Complex.div_re] at a b ⊢ <;> linarith

abbrev quarterTurns := edgeSum (angle compass) (angle_swap compass)

lemma square_turns : quarterTurns (shell (allAxes 1)) ≠ 0 := by
  have e : shell (allAxes 1) = word [(0,true),(1,true)] - word [(0,true),(1,false)] -
      (word [((0 : Fin 2),false),(1,true)] - word [(0,false),(1,false)]) := by
    change cone _ (cone _ (word []) - cone _ (word [])) -
      cone _ (cone _ (word []) - cone _ (word [])) = _
    simp only [map_sub,coneWord]
    rfl
  rw [e]
  simp only [map_sub,edgeSum_word]
  have i1 : (1 : ℂ) / Complex.I = -Complex.I := by simp
  have i2 : (-1 : ℂ) / Complex.I = Complex.I := by
    rw [neg_div,i1,neg_neg]
  simp only [angle,compass]
  norm_num [i1,i2,div_neg,neg_div,Complex.log_I,Complex.log_neg_I]
  intro h
  have := congrArg Complex.im h
  simp at this
  linarith [Real.pi_pos]

lemma same_cycle {a b : LinearMap.ker ((simplices (octahedron 1).support).window 1).d}
    (h : cls ((simplices (octahedron 1).support).window 1) a = cls _ b) :
    a.val.val = b.val.val := by
  obtain ⟨c,hc⟩ := (Submodule.Quotient.eq _).mp h
  have zero : c = 0 := Subtype.ext (no_higher 1
    (c : supported (octahedron 1).support (1+1)).property)
  rw [zero,map_zero] at hc
  have e : (a-b).val.val = 0 := (congrArg Subtype.val hc).symm
  exact sub_eq_zero.mp e

/-- The normalized field. -/
def haircut (v : C(Sphere 1,ℂ)) (hv : ∀ x, v x ≠ 0) : C(Sphere 1,Sphere 1) :=
  ⟨fun x => onCircle (v x / (‖v x‖ : ℂ)) (by
      rw [norm_div,Complex.norm_real,norm_norm,div_self (norm_ne_zero_iff.mpr (hv x))]),
    onCircle_cont (v.continuous.div (Complex.continuous_ofReal.comp v.continuous.norm)
      fun x => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hv x))) _⟩

lemma haircut_star {v : C(Sphere 1,ℂ)} {hv : ∀ x, v x ≠ 0} {x : Sphere 1} {i : Fin 2 × Bool}
    (h : i ∈ (octahedron 1).support.face (haircut v hv x)) : 0 < (v x / compass i).re := by
  have p := compass_star h
  change 0 < (v x / (‖v x‖ : ℂ) / compass i).re at p
  rw [div_right_comm,Complex.div_ofReal_re] at p
  exact (div_pos_iff_of_pos_right (norm_pos_iff.mpr (hv x))).mp p

end TurnDegree
open TurnDegree

/-- The number of turns of a nonzero planar field along the circle is the degree
of the normalized field. -/
theorem p230_l31 (K : Frame (Sphere 1)) (e : Reading K) (v : C(Sphere 1,ℂ))
    (hv : ∀ x, v x ≠ 0) {k : ℤ} (h : Turns (fun t => v (around t)) k) :
    complexDegree K e (haircut v hv) = k := by
  let O := octahedron 1
  let f := haircut v hv
  rw [complexDegree_any K O e (topCount 0).symm]
  set D := complexDegree O (topCount 0).symm f with hD
  obtain ⟨a,form⟩ := power_form v h
  obtain ⟨δ,pos,near⟩ := near_diagonal v hv a form
  obtain ⟨n,φ,ψ,hφ,hψ,small⟩ := fine O f pos
  let P := (O.iter n).support
  obtain ⟨w,hw⟩ := (relations ((simplices P).window 1).d ((simplices P).window 1).b).mkQ_surjective
    (p184_l34 O 1 n (topClass 0))
  have act {g : Sphere 1 → Sphere 1} {χ : (O.iter n).V → O.V} (p : Approx O O g n χ)
      (hg : Continuous g) : induced O O hg 1 (topClass 0) =
        cls ((simplices O.support).window 1) ((simplicialArrow p.2.1 1).cycles w) := by
    rw [via p]
    change theorem_7_8 p.2.1 1 (p184_l34 O 1 n (topClass 0)) = _
    rw [← hw]
    rfl
  have one : push ψ w.val.val = shell (allAxes 1) := by
    have c := (act hψ continuous_id).symm.trans (LinearMap.congr_fun (idInduced O 1) (topClass 0))
    exact same_cycle c
  have two : push φ w.val.val = D • shell (allAxes 1) := by
    have c := act hφ f.continuous
    have t : induced O O f.continuous 1 (topClass 0) = D • topClass 0 := by
      apply (topCount 0).symm.injective
      rw [complexDegree_mul,map_smul,smul_eq_mul]
    have s : D • topClass 0 = cls ((simplices O.support).window 1) (D • topCycle 0) :=
      (map_smul (relations _ _).mkQ D (topCycle 0)).symm
    exact same_cycle (c.symm.trans (t.trans s))
  have cyc : diff _ w.val.val = 0 := congrArg Subtype.val w.property
  let pos (i : (O.iter n).V) : Sphere 1 := P.vertex i
  have self (i) : pos i ∈ Star P i := by
    change i ∈ P.face (P.vertex i)
    rw [P.point]
    exact mem_singleton i
  have stepOne := compare P (quarterTurns.comp (push ψ))
    (edgeSum (angle (plane ∘ pos)) (angle_swap _))
    (fun i => -2*Complex.log (plane (pos i) / compass (ψ i)))
    (fun x i hi j hj => by
      change quarterTurns (push ψ (word [i,j])) = _
      rw [pushWord,edgeSum_word]
      change quarterTurns (word [ψ i,ψ j]) = _
      rw [edgeSum_word]
      exact angle_square (g := plane ∘ pos) compass_ne
        (compass_star (hψ.2.2 i ⟨_,self i,rfl⟩)) (compass_star (hψ.2.2 j ⟨_,self j,rfl⟩))
        (compass_edge (hψ.2.2 i ⟨x,hi,rfl⟩) (hψ.2.2 j ⟨x,hj,rfl⟩))
        (near _ _ (small x i hi j hj)).2.1) w.val.property cyc
  have stepTwo := compare P (quarterTurns.comp (push φ))
    (k • edgeSum (angle (plane ∘ pos)) (angle_swap _))
    (fun i => 2*a (pos i) + -2*Complex.log (v (pos i) / compass (φ i)))
    (fun x i hi j hj => by
      change quarterTurns (push φ (word [i,j])) =
        k • edgeSum (angle (plane ∘ pos)) (angle_swap _) (word [i,j]) + _
      rw [pushWord,edgeSum_word]
      change quarterTurns (word [φ i,φ j]) = _
      rw [edgeSum_word]
      have sq := angle_square (g := v ∘ pos) compass_ne
        (haircut_star (hφ.2.2 i ⟨_,self i,rfl⟩)) (haircut_star (hφ.2.2 j ⟨_,self j,rfl⟩))
        (compass_edge (hφ.2.2 i ⟨x,hi,rfl⟩) (hφ.2.2 j ⟨x,hj,rfl⟩))
        (near _ _ (small x i hi j hj)).1
      have up := (near _ _ (small x i hi j hj)).2.2
      have down := (near _ _ (small x j hj i hi)).2.2
      have turn : angle (v ∘ pos) i j = k • angle (plane ∘ pos) i j +
          (2*a (pos j) - 2*a (pos i)) := by
        rw [zsmul_eq_mul]
        simp only [angle,Function.comp_apply]
        linear_combination up - down
      rw [sq,turn]
      simp only [Function.comp_apply]
      ring) w.val.property cyc
  change quarterTurns (push ψ w.val.val) = _ at stepOne
  change quarterTurns (push φ w.val.val) = k • _ at stepTwo
  rw [← stepOne,one,two,map_smul,zsmul_eq_mul,zsmul_eq_mul] at stepTwo
  exact_mod_cast mul_right_cancel₀ square_turns stepTwo
abbrev WindingIsDegree := @p230_l31

end
end Kinsey.TopologyOfSurfaces.Chapter11
