import Kinsey.TopologyOfSurfaces.Chapter05.AngleRank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Topology.Homotopy.Lifting

/-! The rank of the circle-valued maps, modulo angles, on a finite net of arcs. -/

namespace Kinsey.TopologyOfSurfaces.Chapter05.Angles
open Set Topology Filter Module
noncomputable section

lemma exp_one_iff {x : ℝ} : Circle.exp x = 1 ↔ ∃ k : ℤ, x = 2*Real.pi*k := by
  rw [← Circle.exp_zero,Circle.exp_eq_exp]
  exact exists_congr fun k => by rw [zero_add,mul_comm]

lemma interval_angle {g : ℝ → Circle} (hg : g ∈ cont (Icc 0 1)) : g ∈ ang (Icc 0 1) := by
  let γ : C(unitInterval,Circle) := ⟨fun t => g t.val,continuousOn_iff_continuous_restrict.mp hg⟩
  obtain ⟨L,hL,-⟩ := Circle.isCoveringMap_exp.exists_path_lifts γ (Complex.arg (γ 0))
    (Circle.exp_arg _).symm
  refine ⟨fun t => L (projIcc 0 1 zero_le_one t),(L.continuous.comp continuous_projIcc).continuousOn,
    fun t ht => ?_⟩
  refine (congr_fun hL _).trans ?_
  change g (projIcc 0 1 zero_le_one t) = g t
  rw [projIcc_of_mem _ ht]

/-- Finitely many points joined by arcs that meet only at their ends. -/
structure Net (V E X : Type*) [TopologicalSpace X] where
  node : V → X
  arc : E → ℝ → X
  start : E → V
  stop : E → V
  node_inj : Function.Injective node
  arc_cont : ∀ e, ContinuousOn (arc e) (Icc 0 1)
  arc_zero : ∀ e, arc e 0 = node (start e)
  arc_one : ∀ e, arc e 1 = node (stop e)
  arc_inj : ∀ e e' s t, s ∈ Ioo (0 : ℝ) 1 → t ∈ Ioo (0 : ℝ) 1 → arc e s = arc e' t → e = e' ∧ s = t
  arc_node : ∀ e v s, s ∈ Ioo (0 : ℝ) 1 → arc e s ≠ node v

namespace Net
variable {V E X : Type*} [TopologicalSpace X] (N : Net V E X)

def carrier : Set X := range N.node ∪ ⋃ e, N.arc e '' Icc 0 1

lemma node_mem (v : V) : N.node v ∈ N.carrier := .inl (mem_range_self v)
lemma arc_mem (e : E) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : N.arc e t ∈ N.carrier :=
  .inr (mem_iUnion.mpr ⟨e,t,ht,rfl⟩)

lemma ends {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : t = 0 ∨ t = 1 ∨ t ∈ Ioo (0 : ℝ) 1 := by
  rcases ht.1.eq_or_lt with h | h
  · exact .inl h.symm
  rcases ht.2.eq_or_lt with k | k
  · exact .inr (.inl k)
  · exact .inr (.inr ⟨h,k⟩)

/-- Values on nodes and arcs that fit at the ends. -/
lemma assemble {Z : Type*} [One Z] (a : V → Z) (b : E → ℝ → Z) (h0 : ∀ e, b e 0 = a (N.start e))
    (h1 : ∀ e, b e 1 = a (N.stop e)) :
    ∃ W : X → Z, (∀ v, W (N.node v) = a v) ∧ ∀ e, ∀ t ∈ Icc (0 : ℝ) 1, W (N.arc e t) = b e t := by
  classical
  let W (x : X) : Z := if h : ∃ v, N.node v = x then a h.choose else
    if h : ∃ p : E × ℝ, p.2 ∈ Ioo (0 : ℝ) 1 ∧ N.arc p.1 p.2 = x then b h.choose.1 h.choose.2 else 1
  have Wn (v : V) : W (N.node v) = a v := by
    have h : ∃ w, N.node w = N.node v := ⟨v,rfl⟩
    exact (dif_pos h).trans (congrArg a (N.node_inj h.choose_spec))
  refine ⟨W,Wn,fun e t ht => ?_⟩
  rcases ends ht with rfl | rfl | hi
  · rw [N.arc_zero,Wn,h0]
  · rw [N.arc_one,Wn,h1]
  · have n : ¬ ∃ v, N.node v = N.arc e t := fun ⟨v,h⟩ => N.arc_node e v t hi h.symm
    have h : ∃ p : E × ℝ, p.2 ∈ Ioo (0 : ℝ) 1 ∧ N.arc p.1 p.2 = N.arc e t := ⟨(e,t),hi,rfl⟩
    have s := N.arc_inj _ _ _ _ h.choose_spec.1 hi h.choose_spec.2
    refine ((dif_neg n).trans (dif_pos h)).trans ?_
    rw [s.1,s.2]

lemma cont_of [Finite V] [Finite E] [T2Space X] {Z : Type*} [TopologicalSpace Z] {W : X → Z}
    (h : ∀ e, ContinuousOn (W ∘ N.arc e) (Icc 0 1)) : ContinuousOn W N.carrier := by
  rw [continuousOn_iff_isClosed]
  intro C hC
  have k (e : E) : IsCompact (N.arc e '' (Icc 0 1 ∩ (W ∘ N.arc e) ⁻¹' C)) :=
    (isCompact_Icc.of_isClosed_subset ((h e).preimage_isClosed_of_isClosed isClosed_Icc hC)
      inter_subset_left).image_of_continuousOn ((N.arc_cont e).mono inter_subset_left)
  refine ⟨(range N.node ∩ W ⁻¹' C) ∪ ⋃ e, N.arc e '' (Icc 0 1 ∩ (W ∘ N.arc e) ⁻¹' C),
    ((finite_range _).subset inter_subset_left).isClosed.union
      (isClosed_iUnion_of_finite fun e => (k e).isClosed),?_⟩
  ext x
  constructor
  · rintro ⟨hx,hm⟩
    refine ⟨?_,hm⟩
    rcases hm with h | h
    · exact .inl ⟨h,hx⟩
    · obtain ⟨e,t,ht,rfl⟩ := mem_iUnion.mp h
      exact .inr (mem_iUnion.mpr ⟨e,t,⟨ht,hx⟩,rfl⟩)
  · rintro ⟨h | h,hm⟩
    · exact ⟨h.2,hm⟩
    · obtain ⟨e,t,ht,rfl⟩ := mem_iUnion.mp h
      exact ⟨ht.2,hm⟩

lemma arc_maps (e : E) : MapsTo (N.arc e) (Icc 0 1) N.carrier := fun _ ht => N.arc_mem e ht

lemma wheel_exists (m : E → ℤ) : ∃ W : X → Circle, (∀ v, W (N.node v) = 1) ∧
    ∀ e, ∀ t ∈ Icc (0 : ℝ) 1, W (N.arc e t) = Circle.exp (2*Real.pi*(m e)*t) :=
  N.assemble (fun _ => 1) (fun e t => Circle.exp (2*Real.pi*(m e)*t)) (by simp)
    fun e => exp_one_iff.mpr ⟨m e,by ring⟩

/-- The map turning `m e` times along the arc `e`. -/
def wheel (m : E → ℤ) : X → Circle := (N.wheel_exists m).choose
lemma wheel_node (m : E → ℤ) (v : V) : N.wheel m (N.node v) = 1 := (N.wheel_exists m).choose_spec.1 v
lemma wheel_arc (m : E → ℤ) (e : E) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    N.wheel m (N.arc e t) = Circle.exp (2*Real.pi*(m e)*t) := (N.wheel_exists m).choose_spec.2 e t ht

lemma eq_on {Z : Type*} {u v : X → Z} (h : ∀ w, u (N.node w) = v (N.node w))
    (k : ∀ e, ∀ t ∈ Icc (0 : ℝ) 1, u (N.arc e t) = v (N.arc e t)) : EqOn u v N.carrier := by
  rintro _ (⟨w,rfl⟩ | hx)
  · exact h w
  · obtain ⟨e,t,ht,rfl⟩ := mem_iUnion.mp hx
    exact k e t ht

variable [T2Space X]

lemma wheel_cont [Finite V] [Finite E] (m : E → ℤ) : N.wheel m ∈ cont N.carrier := by
  refine N.cont_of fun e => ?_
  refine ContinuousOn.congr (f := fun t : ℝ => Circle.exp (2*Real.pi*(m e)*t)) ?_
    fun t ht => N.wheel_arc m e ht
  exact (Circle.exp.continuous.comp (by fun_prop)).continuousOn

omit [T2Space X] in
lemma wind_congr {S : Set X} {f g : cont S} (h : EqOn f.val g.val S) :
    wind S (.ofMul f) = wind S (.ofMul g) := by
  rw [← sub_eq_zero,← map_sub]
  refine (wind_zero (f/g)).mpr (ang_congr (one_mem _) fun x hx => ?_)
  change 1 = f.val x/g.val x
  rw [h hx,div_self']

omit [T2Space X] in
lemma wheel_zero : EqOn 1 (N.wheel 0) N.carrier := by
  refine N.eq_on (fun w => (N.wheel_node 0 w).symm) fun e t ht => ?_
  rw [N.wheel_arc 0 e ht]; simp

omit [T2Space X] in
lemma wheel_add (m n : E → ℤ) : EqOn (N.wheel (m+n)) (N.wheel m*N.wheel n) N.carrier := by
  refine N.eq_on (fun w => ?_) fun e t ht => ?_
  · rw [Pi.mul_apply,N.wheel_node,N.wheel_node,N.wheel_node,one_mul]
  · rw [Pi.mul_apply,N.wheel_arc _ _ ht,N.wheel_arc _ _ ht,N.wheel_arc _ _ ht,← Circle.exp_add]
    congr 1
    push_cast [Pi.add_apply]; ring

variable [Fintype V] [Fintype E]

omit [T2Space X] [Fintype V] [Fintype E] in
lemma wind_mul {S : Set X} (f g : cont S) :
    wind S (.ofMul (f*g)) = wind S (.ofMul f)+wind S (.ofMul g) := by
  rw [ofMul_mul]; exact (wind S).map_add _ _

def spin (m : E → ℤ) : cont N.carrier := ⟨N.wheel m,N.wheel_cont m⟩

lemma spin_add (m n : E → ℤ) : wind N.carrier (.ofMul (N.spin (m+n))) =
    wind N.carrier (.ofMul (N.spin m))+wind N.carrier (.ofMul (N.spin n)) := by
  rw [← wind_mul]
  exact wind_congr (N.wheel_add m n)

def rolledHom : (E → ℤ) →+ Winding N.carrier where
  toFun m := wind _ (.ofMul (N.spin m))
  map_zero' := (wind_zero _).mpr (ang_congr (one_mem _) N.wheel_zero)
  map_add' := N.spin_add

def rolled : (E → ℤ) →ₗ[ℤ] Winding N.carrier := N.rolledHom.toIntLinearMap

/-- Differences of values at the two ends of each arc. -/
def steps : (V → ℤ) →ₗ[ℤ] (E → ℤ) where
  toFun n e := n (N.stop e)-n (N.start e)
  map_add' m n := by ext e; simp; ring
  map_smul' c n := by ext e; simp; ring

lemma rolled_onto : Function.Surjective N.rolled := by
  intro a
  obtain ⟨f,rfl⟩ := wind_onto _ a
  have cf : ContinuousOn f.toMul.val N.carrier := f.toMul.2
  choose θ cθ hθ using fun e => interval_angle (g := f.toMul.val ∘ N.arc e)
    (cf.comp (N.arc_cont e) (N.arc_maps e))
  let b (v : V) : ℝ := Complex.arg (f.toMul.val (N.node v))
  have hb (v) : Circle.exp (b v) = f.toMul.val (N.node v) := Circle.exp_arg _
  have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have z1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have A (e : E) : ∃ k : ℤ, θ e 0 = b (N.start e)+k*(2*Real.pi) := Circle.exp_eq_exp.mp (by
    rw [hθ e 0 z0,hb]; exact congrArg f.toMul.val (N.arc_zero e))
  have B (e : E) : ∃ k : ℤ, θ e 1 = b (N.stop e)+k*(2*Real.pi) := Circle.exp_eq_exp.mp (by
    rw [hθ e 1 z1,hb]; exact congrArg f.toMul.val (N.arc_one e))
  choose p hp using A
  choose q hq using B
  let m (e : E) : ℤ := q e-p e
  obtain ⟨W,Wn,Wa⟩ := N.assemble b (fun e t => θ e t-p e*(2*Real.pi)-2*Real.pi*(m e)*t)
    (fun e => by rw [hp]; ring) (fun e => by simp only [m]; rw [hq]; push_cast; ring)
  refine ⟨m,?_⟩
  change wind _ (.ofMul ⟨N.wheel m,N.wheel_cont m⟩) = wind _ f
  refine Eq.symm (sub_eq_zero.mp ?_)
  rw [← map_sub]
  refine (wind_zero (f.toMul/⟨N.wheel m,N.wheel_cont m⟩)).mpr ⟨W,?_,?_⟩
  · refine N.cont_of fun e => ?_
    exact (((cθ e).sub continuousOn_const).sub (by fun_prop : Continuous fun t : ℝ =>
      2*Real.pi*(m e)*t).continuousOn).congr (Wa e)
  · refine N.eq_on (fun w => ?_) fun e t ht => ?_
    · change Circle.exp (W (N.node w)) = f.toMul.val (N.node w)/N.wheel m (N.node w)
      rw [Wn,hb,N.wheel_node,div_one]
    · change Circle.exp (W (N.arc e t)) = f.toMul.val (N.arc e t)/N.wheel m (N.arc e t)
      rw [Wa e t ht,N.wheel_arc m e ht,Circle.exp_sub,Circle.exp_sub,hθ e t ht,
        exp_one_iff.mpr ⟨p e,mul_comm _ _⟩,div_one]; rfl

lemma rolled_ker : LinearMap.ker N.rolled = LinearMap.range N.steps := by
  have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have z1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have pi := Real.two_pi_pos
  ext m
  have e : m ∈ LinearMap.ker N.rolled ↔ N.wheel m ∈ ang N.carrier := wind_zero _
  rw [e]
  constructor
  · rintro ⟨θ,cθ,hθ⟩
    have A (v : V) : ∃ k : ℤ, θ (N.node v) = 2*Real.pi*k :=
      exp_one_iff.mp ((hθ _ (N.node_mem v)).trans (N.wheel_node m v))
    choose n hn using A
    refine ⟨n,funext fun e => ?_⟩
    have := integral_const (isPreconnected_Icc (a := (0 : ℝ)) (b := 1))
      (δ := fun t => θ (N.arc e t)-2*Real.pi*(m e)*t)
      ((cθ.comp (N.arc_cont e) (N.arc_maps e)).sub (by fun_prop : Continuous fun t : ℝ =>
        2*Real.pi*(m e)*t).continuousOn)
      (fun t ht => by rw [Circle.exp_sub,hθ _ (N.arc_mem e ht),N.wheel_arc m e ht,div_self']) 1 z1 0 z0
    rw [N.arc_one,N.arc_zero,hn,hn] at this
    have h : 2*Real.pi*((n (N.stop e) : ℝ)-n (N.start e)) = 2*Real.pi*(m e) := by linarith
    have := mul_left_cancel₀ pi.ne' h
    change n (N.stop e)-n (N.start e) = m e
    exact_mod_cast this
  · rintro ⟨n,rfl⟩
    obtain ⟨W,Wn,Wa⟩ := N.assemble (fun v => 2*Real.pi*(n v : ℝ))
      (fun e t => 2*Real.pi*(n (N.start e))+2*Real.pi*(N.steps n e)*t) (by simp)
      (fun e => by
        change 2*Real.pi*(n (N.start e) : ℝ)+2*Real.pi*((n (N.stop e)-n (N.start e) : ℤ) : ℝ)*1 = _
        push_cast; ring)
    refine ⟨W,N.cont_of fun e => ?_,N.eq_on (fun w => ?_) fun e t ht => ?_⟩
    · exact ContinuousOn.congr (by fun_prop : Continuous fun t : ℝ =>
        2*Real.pi*(n (N.start e) : ℝ)+2*Real.pi*(N.steps n e)*t).continuousOn (Wa e)
    · rw [Wn,N.wheel_node]; exact exp_one_iff.mpr ⟨_,rfl⟩
    · rw [Wa e t ht,N.wheel_arc _ e ht,Circle.exp_add,exp_one_iff.mpr ⟨_,rfl⟩,one_mul]

/-- The rank is the number of arcs, less the number of nodes, plus one. -/
theorem rank [Nonempty V] (hc : ∀ θ : X → ℝ, ContinuousOn θ N.carrier →
    (∀ x ∈ N.carrier, Circle.exp (θ x) = 1) → ∀ x ∈ N.carrier, ∀ y ∈ N.carrier, θ x = θ y) :
    Module.Finite ℤ (Winding N.carrier) ∧
      finrank ℤ (Winding N.carrier)+Fintype.card V = Fintype.card E+1 := by
  have pi := Real.two_pi_pos
  have const (n : V → ℤ) (hn : N.steps n = 0) (v w : V) : n v = n w := by
    have s (e : E) : n (N.stop e) = n (N.start e) := sub_eq_zero.mp (congr_fun hn e)
    obtain ⟨W,Wn,Wa⟩ := N.assemble (fun v => 2*Real.pi*(n v : ℝ))
      (fun e _ => 2*Real.pi*(n (N.start e))) (by simp) (fun e => by simp only [s])
    have := hc W (N.cont_of fun e => continuousOn_const.congr (Wa e))
      (N.eq_on (v := fun _ => 1) (fun w => by rw [Wn]; exact exp_one_iff.mpr ⟨_,rfl⟩)
        fun e t ht => by rw [Wa e t ht]; exact exp_one_iff.mpr ⟨_,rfl⟩)
      _ (N.node_mem v) _ (N.node_mem w)
    rw [Wn,Wn] at this
    exact_mod_cast mul_left_cancel₀ pi.ne' this
  let v0 : V := Classical.arbitrary V
  let ε : LinearMap.ker N.steps →ₗ[ℤ] ℤ := (LinearMap.proj v0).comp (LinearMap.ker N.steps).subtype
  have hε : Function.Bijective ε := by
    constructor
    · intro a b h
      refine Subtype.ext (funext fun v => ?_)
      rw [const a.val a.2 v v0,const b.val b.2 v v0]; exact h
    · intro k
      exact ⟨⟨fun _ => k,LinearMap.mem_ker.mpr (funext fun e => sub_self k)⟩,rfl⟩
  have k1 : finrank ℤ (LinearMap.ker N.steps) = 1 :=
    (LinearEquiv.ofBijective ε hε).finrank_eq.trans (finrank_self ℤ)
  have r1 := Submodule.finrank_quotient_add_finrank (LinearMap.ker N.steps)
  have r2 := Submodule.finrank_quotient_add_finrank (LinearMap.ker N.rolled)
  rw [(N.rolled.quotKerEquivOfSurjective N.rolled_onto).finrank_eq,rolled_ker,
    finrank_fintype_fun_eq_card] at r2
  rw [N.steps.quotKerEquivRange.finrank_eq,k1,finrank_fintype_fun_eq_card] at r1
  exact ⟨Module.Finite.of_surjective _ N.rolled_onto,by omega⟩

end Net
end
end Kinsey.TopologyOfSurfaces.Chapter05.Angles
