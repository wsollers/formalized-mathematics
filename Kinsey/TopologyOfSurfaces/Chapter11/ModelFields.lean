import Kinsey.TopologyOfSurfaces.Chapter11.IndexSum
import Kinsey.TopologyOfSurfaces.Chapter11.TurnDegree

/-! Near an isolated zero a planar field can be replaced by any model field of
the same index, without new zeros. So a triangulated surface carries a field
with a sink in each triangle, a source at each vertex and a hyperbolic zero on
each edge. -/

namespace Kinsey.TopologyOfSurfaces.Chapter11
open Chapter04 Chapter05 Chapter10 Octahedra Counting Flowing TurnDegree Metric Set Filter
open scoped Topology
noncomputable section

private def toC (z : Space 0) : ℂ := ⟨z 0,z 1⟩
private def ofC (w : ℂ) : Space 0 := WithLp.toLp 2 ![w.re,w.im]

private lemma toC_cont : Continuous toC := by
  have : toC = fun z : Space 0 => (z 0 : ℂ)+(z 1 : ℂ)*Complex.I := by
    funext z
    apply Complex.ext <;> simp [toC]
  rw [this]
  fun_prop
private lemma ofC_cont : Continuous ofC := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact Complex.continuous_re
  · exact Complex.continuous_im
private lemma ofC_toC (z : Space 0) : ofC (toC z) = z := by
  ext i; fin_cases i <;> rfl
private lemma toC_zero {z : Space 0} (h : toC z = 0) : z = 0 := by
  rw [← ofC_toC z,h]
  ext i; fin_cases i <;> rfl
private lemma ofC_zero {w : ℂ} (h : ofC w = 0) : w = 0 :=
  Complex.ext (congrFun (congrArg WithLp.ofLp h) 0) (congrFun (congrArg WithLp.ofLp h) 1)
private lemma toC_norm (z : Space 0) : ‖toC z‖ = ‖z‖ := by
  rw [Complex.norm_def,Complex.normSq_apply,EuclideanSpace.norm_eq]
  congr 1
  refine Eq.trans ?_ (Fin.sum_univ_two _).symm
  rw [Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs,sq,sq]
  rfl

/-- A nonzero field on the circle is a power of the identity times an
exponential; the power is its winding. -/
private lemma spin_form {u : Rim 0 → Space 0} (hu : Continuous u) (u0 : ∀ x, u x ≠ 0) :
    ∃ a : C(Rim 0,ℂ), ∀ x, toC (u x) = plane x ^ spin u * Complex.exp (a x) := by
  let v : C(Rim 0,ℂ) := ⟨fun x => toC (u x),toC_cont.comp hu⟩
  have hv : ∀ x, v x ≠ 0 := fun x e => u0 x (toC_zero e)
  have ends : TurnDegree.around 0 = TurnDegree.around 1 := plane_inj figure_11_6.1
  obtain ⟨k,hk,-⟩ := p230_l22 ⟨fun t => v (TurnDegree.around t),v.continuous.comp around_cont⟩
    (fun t => hv _) (congrArg v ends)
  have d := p230_l31 (octahedron 1) (topCount 0).symm v hv hk
  have same : haircut v hv = Direction ⟨u,hu⟩ u0 := by
    ext x i
    have n : ‖v x‖ = ‖u x‖ := toC_norm _
    change (WithLp.toLp 2 ![(v x/(‖v x‖ : ℂ)).re,(v x/(‖v x‖ : ℂ)).im] : Space 0) i = ‖u x‖⁻¹ * u x i
    rw [n]
    fin_cases i
    · change (v x/(‖u x‖ : ℂ)).re = _
      rw [Complex.div_ofReal_re,div_eq_inv_mul]; rfl
    · change (v x/(‖u x‖ : ℂ)).im = _
      rw [Complex.div_ofReal_im,div_eq_inv_mul]; rfl
  rw [same] at d
  have e : spin u = k := (spin_eq hu u0).trans d
  rw [e]
  exact power_form v hk

/-- Nonzero fields on the circle with the same winding are joined by nonzero
fields. -/
theorem spin_bridge {u w : Rim 0 → Space 0} (hu : Continuous u) (hw : Continuous w)
    (u0 : ∀ x, u x ≠ 0) (w0 : ∀ x, w x ≠ 0) (e : spin u = spin w) :
    ∃ F : ℝ × Rim 0 → Space 0, Continuous F ∧ (∀ x, F (0,x) = u x) ∧ (∀ x, F (1,x) = w x) ∧
      ∀ q, F q ≠ 0 := by
  obtain ⟨a,ha⟩ := spin_form hu u0
  obtain ⟨b,hb⟩ := spin_form hw w0
  rw [← e] at hb
  refine ⟨fun q => ofC (plane q.2 ^ spin u * Complex.exp ((1-q.1 : ℝ)*a q.2+(q.1 : ℝ)*b q.2)),
    ofC_cont.comp (((plane_cont.comp continuous_snd).zpow₀ _ fun q => .inl (plane_ne _)).mul
      (by fun_prop)),fun x => ?_,fun x => ?_,fun q h => ?_⟩
  · change ofC (plane x ^ spin u * Complex.exp ((1-0 : ℝ)*a x+(0 : ℝ)*b x)) = _
    rw [sub_zero,Complex.ofReal_one,Complex.ofReal_zero,one_mul,zero_mul,add_zero,← ha,ofC_toC]
  · change ofC (plane x ^ spin u * Complex.exp ((1-1 : ℝ)*a x+(1 : ℝ)*b x)) = _
    rw [sub_self,Complex.ofReal_one,Complex.ofReal_zero,one_mul,zero_mul,zero_add,← hb,ofC_toC]
  · exact mul_ne_zero (zpow_ne_zero _ (plane_ne _)) (Complex.exp_ne_zero _) (ofC_zero h)

/-- Replace a planar field inside a disc by a homogeneous field of the same
winding. -/
private lemma planar_swap {P A : Space 0 → Space 0} (hP : Continuous P) (cA : Continuous A)
    (hom : ∀ r : ℝ, ∀ y, 0 ≤ r → A (r•y) = r•A y) (A0 : ∀ y, A y = 0 → y = 0) {ρ : ℝ} (hρ : 0 < ρ)
    (alone : ∀ y, ‖y‖ ≤ ρ → (P y = 0 ↔ y = 0))
    (e : spin (fun x : Rim 0 => P (ρ•x.val)) = spin fun x : Rim 0 => A x.val) :
    ∃ U : Space 0 → Space 0, Continuous U ∧ (∀ y, ρ ≤ ‖y‖ → U y = P y) ∧
      (∀ y, ‖y‖ ≤ ρ/2 → U y = A y) ∧ ∀ y, U y = 0 ↔ P y = 0 := by
  have Az : A 0 = 0 := by have := hom 0 0 le_rfl; rwa [zero_smul,zero_smul] at this
  have half : 0 < ρ/2 := half_pos hρ
  have far {r : ℝ} (r0 : 0 < r) (x : Rim 0) : r•x.val ≠ 0 := smul_ne_zero r0.ne' (sphere_ne x)
  have cx : Continuous fun x : Rim 0 => x.val := continuous_subtype_val
  have cs (r : ℝ) : Continuous fun x : Rim 0 => r•x.val := cx.const_smul r
  have Ax (x : Rim 0) : A x.val ≠ 0 := fun k => sphere_ne x (A0 _ k)
  have e' : spin (fun x : Rim 0 => P (ρ•x.val)) = spin fun x : Rim 0 => A ((ρ/2)•x.val) := by
    rw [e]
    have := spin_scale (cA.comp cx) Ax (c := fun _ => ρ/2) continuous_const fun _ => half
    refine this.symm.trans (congrArg spin (funext fun x => ?_))
    exact (hom _ _ half.le).symm
  obtain ⟨F,cF,F0,F1,Fn⟩ := spin_bridge (hP.comp (cs ρ)) (cA.comp (cs (ρ/2)))
    (fun x k => far hρ x ((alone _ (Counting.size x hρ.le).le).mp k)) (fun x k => far half x (A0 _ k)) e'
  let one : Rim 0 := onCircle 1 norm_one
  let dir (y : Space 0) : Rim 0 := if h : y = 0 then one else direct y h
  have dir_at {y : Space 0} (h : y ≠ 0) : dir y = direct y h := dif_neg h
  have dir_scale {y : Space 0} (h : y ≠ 0) : ‖y‖•(dir y).val = y := by
    rw [dir_at h]
    exact smul_inv_smul₀ (norm_ne_zero_iff.mpr h) y
  have cd : ContinuousOn dir {y | y ≠ 0} := by
    refine Topology.IsInducing.subtypeVal.continuousOn_iff.mpr ?_
    have : ContinuousOn (fun y : Space 0 => ‖y‖⁻¹•y) {y | y ≠ 0} :=
      (continuous_norm.continuousOn.inv₀ fun y hy => norm_ne_zero_iff.mpr hy).smul continuousOn_id
    refine this.congr fun y hy => ?_
    change (dir y).val = _
    rw [dir_at hy]; rfl
  let mid (y : Space 0) : Space 0 := F (2-2*‖y‖/ρ,dir y)
  let U (y : Space 0) : Space 0 := if ‖y‖ ≤ ρ/2 then A y else if ‖y‖ ≤ ρ then mid y else P y
  have big {y : Space 0} (h : ρ/2 ≤ ‖y‖) : y ≠ 0 := norm_pos_iff.mp (half.trans_le h)
  have U1 {y} (h : ‖y‖ ≤ ρ/2) : U y = A y := if_pos h
  have U2 {y} (h : ρ/2 ≤ ‖y‖) (k : ‖y‖ ≤ ρ) : U y = mid y := by
    rcases h.eq_or_lt with h | h
    · rw [U1 h.ge]
      change _ = F _
      have : 2-2*‖y‖/ρ = 1 := by rw [← h]; field_simp; norm_num
      rw [this,F1]
      change A y = A ((ρ/2)•(dir y).val)
      rw [h,dir_scale (big h.le)]
    · exact (if_neg (not_le.mpr h)).trans (if_pos k)
  have U3 {y} (h : ρ ≤ ‖y‖) : U y = P y := by
    rcases h.eq_or_lt with h | h
    · rw [U2 (by linarith) h.ge]
      change F _ = _
      have : 2-2*‖y‖/ρ = 0 := by rw [← h]; field_simp; norm_num
      rw [this,F0]
      change P (ρ•(dir y).val) = P y
      have l : ρ/2 ≤ ‖y‖ := by linarith
      have s := dir_scale (big l)
      rw [← h] at s
      rw [s]
    · exact (if_neg (not_le.mpr (by linarith))).trans (if_neg (not_le.mpr h))
  refine ⟨U,?_,fun y h => U3 h,fun y h => U1 h,fun y => ?_⟩
  · have c1 : ContinuousOn U {y | ‖y‖ ≤ ρ/2} := cA.continuousOn.congr fun y hy => U1 hy
    have c2 : ContinuousOn U {y | ρ/2 ≤ ‖y‖ ∧ ‖y‖ ≤ ρ} := by
      have : ContinuousOn mid {y | ρ/2 ≤ ‖y‖ ∧ ‖y‖ ≤ ρ} := by
        refine cF.comp_continuousOn (ContinuousOn.prodMk ?_ (cd.mono fun y hy => big hy.1))
        exact Continuous.continuousOn (by fun_prop)
      exact this.congr fun y hy => U2 hy.1 hy.2
    have c3 : ContinuousOn U {y | ρ ≤ ‖y‖} := hP.continuousOn.congr fun y hy => U3 hy
    have s1 : IsClosed {y : Space 0 | ‖y‖ ≤ ρ/2} := isClosed_le continuous_norm continuous_const
    have s2 : IsClosed {y : Space 0 | ρ/2 ≤ ‖y‖ ∧ ‖y‖ ≤ ρ} :=
      (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
    have s3 : IsClosed {y : Space 0 | ρ ≤ ‖y‖} := isClosed_le continuous_const continuous_norm
    refine continuousOn_univ.mp (((c1.union_of_isClosed c2 s1 s2).union_of_isClosed c3 (s1.union s2) s3).mono
      fun y _ => ?_)
    rcases le_total ‖y‖ (ρ/2) with h | h
    · exact .inl (.inl h)
    rcases le_total ‖y‖ ρ with k | k
    · exact .inl (.inr ⟨h,k⟩)
    · exact .inr k
  · rcases le_total ‖y‖ (ρ/2) with h | h
    · rw [U1 h,alone y (by linarith)]
      exact ⟨A0 y,fun k => k ▸ Az⟩
    rcases le_total ‖y‖ ρ with k | k
    · rw [U2 h k,alone y k]
      exact ⟨fun z => (Fn _ z).elim,fun z => (big h z).elim⟩
    · rw [U3 k]

variable {N : ℕ} {M : Set (Chapter02.Point N)}

/-- Near `p` the field is `A` in some smooth chart. -/
def LocalModel (v : M → Chapter02.Point N) (p : M) (A : Space 0 → Space 0) :=
  ∃ τ : Window (0+1+1) M, ∃ ρ : ℝ, 0 < ρ ∧ τ.map 0 = p ∧ ∀ y, ‖y‖ ≤ ρ → τ.pull v y = A y

lemma LocalModel.germ {v w : M → Chapter02.Point N} {p : M} {A : Space 0 → Space 0} (m : LocalModel v p A)
    (e : w =ᶠ[𝓝 p] v) : LocalModel w p A := by
  obtain ⟨τ,ρ,hρ,rfl,same⟩ := m
  have near := τ.opened.continuous.continuousAt.eventually e
  obtain ⟨r,hr,sub⟩ := nhds_basis_closedBall.mem_iff.mp near
  refine ⟨τ,min ρ r,lt_min hρ hr,rfl,fun y hy => ?_⟩
  rw [← same y (hy.trans (min_le_left _ _))]
  have k : w (τ.map y) = v (τ.map y) := sub (mem_closedBall_zero_iff.mpr (hy.trans (min_le_right _ _)))
  rw [Window.pull,Window.pull,k]

variable (h : SmoothSubmanifold 2 M) {v : M → Chapter02.Point N}

private lemma swap_one (hv : TangentVectorField h v) {p : M} (hp : v p = 0) (lone : Lone v p)
    {A : Space 0 → Space 0} (cA : Continuous A) (hom : ∀ r : ℝ, ∀ y, 0 ≤ r → A (r•y) = r•A y)
    (A0 : ∀ y, A y = 0 → y = 0) (e : site h v p = spin fun x : Rim 0 => A x.val) :
    ∃ w, TangentVectorField h w ∧ (∀ q, w q = 0 ↔ v q = 0) ∧ LocalModel w p A ∧
      ∀ q, v q = 0 → q ≠ p → w =ᶠ[𝓝 q] v := by
  have := h.1.1
  obtain ⟨τ,rfl⟩ := window_exists h p
  obtain ⟨ρ,hρ,al⟩ := τ.alone hv.2 lone
  have cP := τ.pull_cont hv.1
  have alone (y : Space 0) (hy : ‖y‖ ≤ ρ) : τ.pull v y = 0 ↔ y = 0 :=
    ⟨al y (mem_closedBall_zero_iff.mpr hy),fun k => k ▸ (τ.pull_zero 0 (hv.2 _)).mpr hp⟩
  have turn : spin (fun x : Rim 0 => τ.pull v (ρ•x.val)) = spin fun x : Rim 0 => A x.val := by
    rw [← e,site_eq h hv τ 0 lone,index_eq cP hρ al]
    exact congrArg spin (funext fun x : Rim 0 => congrArg (τ.pull v) (zero_add (ρ•x.val)).symm)
  obtain ⟨U,cU,out,inn,zer⟩ := planar_swap cP cA hom A0 hρ alone turn
  have off (y : Space 0) (hy : ρ ≤ ‖y‖) : U y - τ.pull v y = 0 := sub_eq_zero.mpr (out y hy)
  have tan := τ.push_tangent h (cU.sub cP) off
  let w (q : M) := v q + τ.push (fun y => U y - τ.pull v y) q
  have hw : TangentVectorField h w := ⟨hv.1.add tan.1,fun q => by
    have := tangent_mix h q (hv.2 q) (tan.2 q) 1 1
    rwa [one_smul,one_smul] at this⟩
  have pw (y : Space 0) : τ.pull w y = U y := by
    change τ.read y (v (τ.map y)+τ.push _ (τ.map y)) = _
    rw [Window.push,τ.spread_at,map_add,τ.read_slope]
    exact add_sub_cancel _ _
  refine ⟨w,hw,fun q => ?_,⟨τ,ρ/2,half_pos hρ,rfl,fun y hy => (pw y).trans (inn y hy)⟩,fun q hq ne => ?_⟩
  · by_cases k : q ∈ range τ.map
    · obtain ⟨y,rfl⟩ := k
      rw [← τ.pull_zero y (hw.2 _),← τ.pull_zero y (hv.2 _),pw,zer]
    · change v q+τ.push _ q = 0 ↔ _
      rw [Window.push,τ.spread_off _ k,add_zero]
  · have c : IsClosed (τ.map '' closedBall 0 ρ) :=
      ((isCompact_closedBall _ _).image τ.opened.continuous).isClosed
    have o : q ∉ τ.map '' closedBall 0 ρ := by
      rintro ⟨y,hy,rfl⟩
      exact ne (congrArg τ.map ((alone y (mem_closedBall_zero_iff.mp hy)).mp
        ((τ.pull_zero y (hv.2 _)).mpr hq)))
    filter_upwards [c.isOpen_compl.mem_nhds o] with z hz
    change v z+τ.push _ z = v z
    rw [Window.push,τ.spread_far (fun y hy => by
      change τ.slope y (U y-τ.pull v y) = 0
      rw [off y hy,map_zero]) fun k => hz (image_mono ball_subset_closedBall k),add_zero]

/-- All zeros can be given models of the right indices at once. -/
theorem swap_all (hv : TangentVectorField h v) (fin : {p | v p = 0}.Finite) {A : M → Space 0 → Space 0}
    (cA : ∀ p, Continuous (A p)) (hom : ∀ p, ∀ r : ℝ, ∀ y, 0 ≤ r → A p (r•y) = r•A p y)
    (A0 : ∀ p y, A p y = 0 → y = 0)
    (e : ∀ p, v p = 0 → site h v p = spin fun x : Rim 0 => A p x.val) :
    ∃ w, TangentVectorField h w ∧ (∀ q, w q = 0 ↔ v q = 0) ∧ ∀ q, v q = 0 → LocalModel w q (A q) := by
  classical
  have step (S : Finset M) (hS : ∀ p ∈ S, v p = 0) : ∃ w, TangentVectorField h w ∧
      (∀ q, w q = 0 ↔ v q = 0) ∧ (∀ q ∈ S, LocalModel w q (A q)) ∧
      ∀ q, v q = 0 → q ∉ S → w =ᶠ[𝓝 q] v := by
    induction S using Finset.induction_on with
    | empty => exact ⟨v,hv,fun _ => .rfl,fun _ k => (Finset.notMem_empty _ k).elim,fun _ _ _ => .rfl⟩
    | insert p S pS ih =>
      obtain ⟨w,hw,zer,mod,far⟩ := ih fun q hq => hS q (Finset.mem_insert_of_mem hq)
      have p0 := hS p (Finset.mem_insert_self _ _)
      have fw : {q | w q = 0}.Finite := fin.subset fun q hq => (zer q).mp hq
      obtain ⟨w',hw',zer',mod',far'⟩ := swap_one h hw ((zer p).mpr p0) (lone_of fw p) (cA p) (hom p) (A0 p)
        ((site_germ h hw hv (far p p0 pS)).trans (e p p0))
      refine ⟨w',hw',fun q => (zer' q).trans (zer q),fun q hq => ?_,fun q q0 hq => ?_⟩
      · rcases Finset.mem_insert.mp hq with rfl | hq
        · exact mod'
        · exact (mod q hq).germ (far' q ((zer q).mpr (hS q (Finset.mem_insert_of_mem hq)))
            fun k => pS (k ▸ hq))
      · rw [Finset.mem_insert,not_or] at hq
        exact (far' q ((zer q).mpr q0) hq.1).trans (far q q0 hq.2)
  obtain ⟨w,hw,zer,mod,-⟩ := step fin.toFinset fun p hp => fin.mem_toFinset.mp hp
  exact ⟨w,hw,zer,fun q hq => mod q (fin.mem_toFinset.mpr hq)⟩

/-- The field points away from the zero. -/
def Source (v : M → Chapter02.Point N) (p : M) := LocalModel v p fun y => y
/-- The field points to the zero. -/
def Sink (v : M → Chapter02.Point N) (p : M) := LocalModel v p fun y => -y
/-- The field points to the zero along one axis and away from it along the other. -/
def Hyperbolic (v : M → Chapter02.Point N) (p : M) :=
  LocalModel v p fun y => (WithLp.toLp 2 ![-y 0,y 1] : Space 0)

/-- Figure 11.26. -/
theorem figure_11_26 [CompactSpace M] {I V : Type} [Finite I] [Fintype V] [DecidableEq V]
    (T : Triangulation I V M) : ∃ w : M → Chapter02.Point N, TangentVectorField h w ∧
      (∀ p, w p = 0 ↔ ∃ t, ∃ ht : Simplex T.labels t, center T ht = p) ∧
      ∀ t, ∀ ht : Simplex T.labels t, (t.card = 3 → Sink w (center T ht)) ∧
        (t.card = 2 → Hyperbolic w (center T ht)) ∧ (t.card = 1 → Source w (center T ht)) := by
  classical
  obtain ⟨v,hv,z,ix⟩ := simplex_field h T
  have fin : {p | v p = 0}.Finite := by
    refine (finite_range fun t : {t // Simplex T.labels t} => center T t.2).subset fun p hp => ?_
    obtain ⟨t,ht,e⟩ := (z p).mp hp
    exact ⟨⟨t,ht⟩,e⟩
  let B (n : ℕ) (y : Space 0) : Space 0 :=
    if n = 3 then -y else if n = 2 then WithLp.toLp 2 ![-y 0,y 1] else y
  have cB (n) : Continuous (B n) := by
    unfold B
    split_ifs
    · exact continuous_neg
    · refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
      fin_cases i
      · change Continuous fun y : Space 0 => -y 0; fun_prop
      · change Continuous fun y : Space 0 => y 1; fun_prop
    · exact continuous_id
  have hB (n) (r : ℝ) (y) (_ : 0 ≤ r) : B n (r•y) = r•B n y := by
    unfold B
    split_ifs
    · exact (smul_neg _ _).symm
    · ext i
      fin_cases i
      · change -(r*y 0) = r*(-y 0); ring
      · rfl
    · rfl
  have B0 (n) (y) (k : B n y = 0) : y = 0 := by
    unfold B at k
    split_ifs at k
    · exact neg_eq_zero.mp k
    · have a : -y 0 = 0 := congrFun (congrArg WithLp.ofLp k) 0
      have b : y 1 = 0 := congrFun (congrArg WithLp.ofLp k) 1
      ext i
      fin_cases i
      · exact neg_eq_zero.mp a
      · exact b
    · exact k
  have sB {t : Finset V} (ht : Simplex T.labels t) :
      (-1)^(t.card-1) = spin fun x : Rim 0 => B t.card x.val := by
    have le := Finset.card_le_card ht.2.choose_spec
    rw [T.three] at le
    have pos := ht.1.card_pos
    rcases (show t.card = 1 ∨ t.card = 2 ∨ t.card = 3 by omega) with n | n | n
    · rw [n]
      exact (spin_id (m := 0)).symm
    · rw [n]
      refine Eq.trans (by norm_num) (mirror_spin.symm.trans (congrArg spin (funext fun x => ?_)))
      ext i
      fin_cases i
      · exact mirror_zero x
      · exact mirror_one x
    · rw [n]
      refine Eq.trans (by norm_num) (spin_id (m := 0)).symm |>.trans ?_
      exact (spin_neg continuous_subtype_val sphere_ne).symm
  let size (p : M) : ℕ := if k : ∃ t, ∃ ht : Simplex T.labels t, center T ht = p then k.choose.card else 1
  have at' {t : Finset V} (ht : Simplex T.labels t) : size (center T ht) = t.card := by
    have k : ∃ u, ∃ hu : Simplex T.labels u, center T hu = center T ht := ⟨t,ht,rfl⟩
    have : size (center T ht) = k.choose.card := dif_pos k
    rw [this]
    obtain ⟨hu,e⟩ := k.choose_spec
    exact congrArg Finset.card (center_inj T hu ht e)
  obtain ⟨w,hw,zer,mod⟩ := swap_all h hv fin (A := fun p => B (size p)) (fun p => cB _) (fun p => hB _)
    (fun p => B0 _) fun p hp => by
      obtain ⟨t,ht,rfl⟩ := (z p).mp hp
      rw [ix t ht,at' ht]
      exact sB ht
  refine ⟨w,hw,fun p => (zer p).trans (z p),fun t ht => ?_⟩
  have m := mod _ ((z _).mpr ⟨t,ht,rfl⟩)
  rw [at' ht] at m
  refine ⟨fun n => ?_,fun n => ?_,fun n => ?_⟩
  · rw [n] at m; exact m
  · rw [n] at m; exact m
  · rw [n] at m; exact m
abbrev TriangulationField := @figure_11_26

end
end Kinsey.TopologyOfSurfaces.Chapter11
