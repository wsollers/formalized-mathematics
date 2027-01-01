import Kinsey.TopologyOfSurfaces.Chapter05.Differences
import Kinsey.TopologyOfSurfaces.Chapter09.Loops
import Mathlib.Algebra.Module.Hom
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.UniformSpace.Compact
import Mathlib.Topology.UniformSpace.OfCompactT2

/-! Closed local differences on a compact space with simply connected neighborhoods are the
homomorphisms from its loop group to the field. -/

namespace Kinsey.TopologyOfSurfaces.Chapter09.LoopClasses
open Set Filter Topology MulOpposite Chapter05.Differences
noncomputable section

private abbrev I := unitInterval

variable {X : Type} [TopologicalSpace X] {K : Type*} [Field K]

private abbrev Kind (a b : X) := Path.Homotopic.Quotient a b
private abbrev kind {a b : X} (p : Path a b) : Kind a b := Path.Homotopic.Quotient.mk p

/-! ### Summation along a path -/

/-- The sum of a closed function along a path. -/
def total (f : C(I,X)) : Closed X K →ₗ[K] K :=
  (LinearMap.proj (R := K) (φ := fun _ : I => K) 1 - LinearMap.proj (R := K) (φ := fun _ : I => K) 0) ∘ₗ integral interval_simple 0 ∘ₗ pull f

lemma total_eq {f : C(I,X)} {s : Closed X K} {g : I → K} (hg : Primitive g (pull f s).val) :
    total f s = g 1 - g 0 := by
  have h := (integral_primitive interval_simple 0 (pull f s)).unique hg 1 0
  change integral interval_simple 0 (pull f s) 1 - integral interval_simple 0 (pull f s) 0 = _
  linear_combination h

lemma total_const (x : X) (s : Closed X K) : total (ContinuousMap.const I x) s = 0 := by
  rw [total_eq (g := 0) fun t => ⟨univ,univ_mem,fun _ _ _ _ => ?_⟩]
  · simp
  · simp [diag s.property]

/-- The first and second halves of the interval. -/
private def low : C(I,I) := ⟨fun t => ⟨(t:ℝ)/2,by linarith [t.2.1],by linarith [t.2.2]⟩,by fun_prop⟩
private def high : C(I,I) := ⟨fun t => ⟨(1+t:ℝ)/2,by linarith [t.2.1],by linarith [t.2.2]⟩,by fun_prop⟩

lemma total_trans {a b c : X} (p : Path a b) (q : Path b c) (s : Closed X K) :
    total (p.trans q).toContinuousMap s = total p.toContinuousMap s + total q.toContinuousMap s := by
  have g := integral_primitive interval_simple 0 (pull (p.trans q).toContinuousMap s)
  have hl (t) : (p.trans q) (low t) = p t := by
    have ht : ((low t : I) : ℝ) ≤ 1/2 := by change (t:ℝ)/2 ≤ _; linarith [t.2.2]
    rw [Path.trans_apply,dif_pos ht]
    congr 1; apply Subtype.ext; change 2*((t:ℝ)/2) = t; ring
  have hh (t) : (p.trans q) (high t) = q t := by
    rw [Path.trans_apply]
    split_ifs with h
    · have h' : (1+t:ℝ)/2 ≤ 1/2 := h
      have : t = 0 := Subtype.ext (le_antisymm (by change (t:ℝ) ≤ 0; linarith) t.2.1)
      subst this
      rw [q.source]
      convert p.target
      change 2*((1+0:ℝ)/2) = 1; norm_num
    · congr 1; apply Subtype.ext; change 2*((1+t:ℝ)/2)-1 = t; ring
  have e1 := total_eq (f := p.toContinuousMap) (s := s) ((g.pull low).same fun a b => by
    change s.val ((p.trans q) (low a)) ((p.trans q) (low b)) - _ = s.val (p a) (p b) - _
    rw [hl,hl])
  have e2 := total_eq (f := q.toContinuousMap) (s := s) ((g.pull high).same fun a b => by
    change s.val ((p.trans q) (high a)) ((p.trans q) (high b)) - _ = s.val (q a) (q b) - _
    rw [hh,hh])
  rw [total_eq g,e1,e2]
  have m0 : low 0 = 0 := Subtype.ext (by change (0:ℝ)/2 = 0; norm_num)
  have m1 : low 1 = high 0 := Subtype.ext (by change (1:ℝ)/2 = (1+0)/2; norm_num)
  have m2 : high 1 = 1 := Subtype.ext (by change (1+1:ℝ)/2 = 1; norm_num)
  simp only [Function.comp_apply,m0,m1,m2]
  ring

lemma total_homotopic {a b : X} {p q : Path a b} (h : p.Homotopic q) (s : Closed X K) :
    total p.toContinuousMap s = total q.toContinuousMap s := by
  obtain ⟨F⟩ := h
  let f : C(I × I,X) := ⟨fun x => F x,map_continuous F⟩
  obtain ⟨g,hg⟩ := square_simple (pull f s).val (pull f s).property
  let row (t : I) : C(I,I × I) := ⟨fun u => (t,u),by fun_prop⟩
  let col (t : I) : C(I,I × I) := ⟨fun u => (u,t),by fun_prop⟩
  have e1 := total_eq (f := p.toContinuousMap) (s := s) ((hg.pull (row 0)).same fun a b => by
    change s.val (F (0,a)) (F (0,b)) - _ = s.val (p a) (p b) - _
    rw [F.apply_zero,F.apply_zero]; rfl)
  have e2 := total_eq (f := q.toContinuousMap) (s := s) ((hg.pull (row 1)).same fun a b => by
    change s.val (F (1,a)) (F (1,b)) - _ = s.val (q a) (q b) - _
    rw [F.apply_one,F.apply_one]; rfl)
  have e3 := total_eq (f := ContinuousMap.const I a) (s := s) ((hg.pull (col 0)).same fun u v => by
    change s.val (F (u,0)) (F (v,0)) - _ = s.val a a - _
    rw [F.source,F.source])
  have e4 := total_eq (f := ContinuousMap.const I b) (s := s) ((hg.pull (col 1)).same fun u v => by
    change s.val (F (u,1)) (F (v,1)) - _ = s.val b b - _
    rw [F.target,F.target])
  rw [total_const] at e3 e4
  rw [e1,e2]
  change (0:K) = g (1,0) - g (0,0) at e3
  change (0:K) = g (1,1) - g (0,1) at e4
  change g (0,1) - g (0,0) = g (1,1) - g (1,0)
  linear_combination e4 - e3

/-- The sum along a homotopy class of paths. -/
def turn (s : Closed X K) {a b : X} : Kind a b → K :=
  _root_.Quotient.lift (fun p => total p.toContinuousMap s) fun _ _ h => total_homotopic h s

lemma turn_trans (s : Closed X K) {a b c : X} (p : Kind a b) (q : Kind b c) :
    turn s (p.trans q) = turn s p + turn s q := by
  induction p using Path.Homotopic.Quotient.ind with | mk p => ?_
  induction q using Path.Homotopic.Quotient.ind with | mk q => ?_
  exact total_trans p q s

variable (K) in
/-- The homomorphism on the loop group given by a closed function. -/
def holonomy (x : X) : Closed X K →ₗ[K] (Additive (definition_9_13 x) →+ K) where
  toFun s := AddMonoidHom.mk' (fun g => turn s (g.toMul.unop.toPath)) fun g h => turn_trans s _ _
  map_add' s t := by
    refine AddMonoidHom.ext fun g => ?_
    change turn (s+t) _ = turn s _ + turn t _
    induction (g.toMul.unop.toPath) using Path.Homotopic.Quotient.ind with | mk p => ?_
    exact map_add (total p.toContinuousMap) s t
  map_smul' r s := by
    refine AddMonoidHom.ext fun g => ?_
    change turn (r•s) _ = r • turn s _
    induction (g.toMul.unop.toPath) using Path.Homotopic.Quotient.ind with | mk p => ?_
    exact map_smul (total p.toContinuousMap) r s

/-- Inside a piece where the function adds up, the sum along a path is the value at its ends. -/
lemma total_near {s : Closed X K} {N : Set X} (hN : ∀ a ∈ N, ∀ b ∈ N, ∀ c ∈ N,
    s.val a b + s.val b c = s.val a c) {a b : X} (r : Path a b) (hr : ∀ t, r t ∈ N) :
    total r.toContinuousMap s = s.val a b := by
  have ha : a ∈ N := r.source ▸ hr 0
  rw [total_eq (g := fun t => s.val a (r t)) fun t => ⟨univ,univ_mem,fun u _ v _ => ?_⟩]
  · rw [r.target,r.source,diag s.property,sub_zero]
  · change s.val (r u) (r v) - (s.val a (r v) - s.val a (r u)) = 0
    rw [← hN a ha _ (hr u) _ (hr v)]; ring

/-- A closed function is exact when its sums along loops vanish. -/
theorem kernel [PathConnectedSpace X] [LocallyPathConnectedSpace X] (x : X) :
    LinearMap.ker (holonomy K x) = Exact X K := by
  ext s
  constructor
  · intro hs
    have loop (q : Kind x x) : turn s q = 0 :=
      DFunLike.congr_fun (LinearMap.mem_ker.mp hs) (Additive.ofMul (op (FundamentalGroup.fromPath q)))
    have same {y : X} (p q : Kind x y) : turn s p = turn s q := by
      have a := loop (p.trans q.symm)
      have b := loop (q.trans q.symm)
      rw [turn_trans] at a b
      exact add_right_cancel (a.trans b.symm)
    refine mem_exact.mpr ⟨fun y => turn s (kind (PathConnectedSpace.somePath x y)),fun y => ?_⟩
    obtain ⟨N,hN,add⟩ := s.property y
    obtain ⟨V,⟨hV,path⟩,sub⟩ := (path_connected_basis y).mem_iff.mp hN
    refine ⟨V,hV,fun a ha b hb => ?_⟩
    have j := path.joinedIn a ha b hb
    have t : turn s (kind j.somePath) = s.val a b :=
      total_near add j.somePath fun t => sub (j.somePath_mem t)
    change s.val a b - (turn s _ - turn s _) = 0
    rw [same (kind (PathConnectedSpace.somePath x b))
      ((kind (PathConnectedSpace.somePath x a)).trans (kind j.somePath)),turn_trans,t]
    ring
  · rintro ⟨g,hg⟩
    refine LinearMap.mem_ker.mpr (AddMonoidHom.ext fun q => ?_)
    change turn s _ = 0
    induction (q.toMul.unop.toPath) using Path.Homotopic.Quotient.ind with | mk p => ?_
    refine (total_eq (hg.pull p.toContinuousMap)).trans ?_
    change g (p 1) - g (p 0) = 0
    rw [p.source,p.target,sub_self]

/-! ### From homomorphisms to closed functions -/

private def ev {x : X} (ρ : Additive (definition_9_13 x) →+ K) (q : Kind x x) : K :=
  ρ (Additive.ofMul (op (FundamentalGroup.fromPath q)))

private lemma ev_trans {x : X} (ρ : Additive (definition_9_13 x) →+ K) (p q : Kind x x) :
    ev ρ (p.trans q) = ev ρ p + ev ρ q := map_add ρ _ _

private lemma ev_refl {x : X} (ρ : Additive (definition_9_13 x) →+ K) : ev ρ (.refl x) = 0 :=
  map_zero ρ

/-- The value of a homomorphism on any path, closed up through chosen paths from the base. -/
private def value [PathConnectedSpace X] {x : X} (ρ : Additive (definition_9_13 x) →+ K) {a b : X}
    (q : Kind a b) : K :=
  ev ρ ((kind (PathConnectedSpace.somePath x a)).trans
    (q.trans (kind (PathConnectedSpace.somePath x b)).symm))

private lemma value_trans [PathConnectedSpace X] {x : X} (ρ : Additive (definition_9_13 x) →+ K)
    {a b c : X} (p : Kind a b) (q : Kind b c) : value ρ (p.trans q) = value ρ p + value ρ q := by
  rw [value,value,value,← ev_trans]
  congr 1
  simp only [Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc (kind (PathConnectedSpace.somePath x b)).symm,
    Path.Homotopic.Quotient.symm_trans,Path.Homotopic.Quotient.refl_trans]

private lemma value_refl [PathConnectedSpace X] {x : X} (ρ : Additive (definition_9_13 x) →+ K)
    (a : X) : value ρ (Path.Homotopic.Quotient.refl a) = 0 := by
  have := value_trans ρ (Path.Homotopic.Quotient.refl a) (.refl a)
  rw [Path.Homotopic.Quotient.refl_trans] at this
  exact left_eq_add.mp this

private lemma value_loop [PathConnectedSpace X] {x : X} (ρ : Additive (definition_9_13 x) →+ K)
    (q : Kind x x) : value ρ q = ev ρ q := by
  have c := ev_trans ρ (kind (PathConnectedSpace.somePath x x))
    (kind (PathConnectedSpace.somePath x x)).symm
  rw [Path.Homotopic.Quotient.trans_symm,ev_refl] at c
  rw [value,ev_trans,ev_trans]
  linear_combination -c

/-- Every point has a simply connected open neighborhood. -/
def Tame (X : Type) [TopologicalSpace X] : Prop :=
  ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ SimplyConnectedSpace U

lemma small_pieces [CompactSpace X] [T2Space X] [LocallyPathConnectedSpace X] (h : Tame X) :
    ∃ W : X → Set X, (∀ a, a ∈ W a ∧ SimplyConnectedSpace (W a)) ∧
      ∀ x, ∃ V ∈ 𝓝 x, IsPathConnected V ∧ ∀ a ∈ V, V ⊆ W a := by
  letI : UniformSpace X := uniformSpaceOfCompactR1
  choose U op mem simple using h
  obtain ⟨R,hR,leb⟩ := lebesgue_number_lemma (isCompact_univ (X := X)) op
    fun x _ => mem_iUnion.mpr ⟨x,mem x⟩
  choose i hi using fun a => leb a (mem_univ a)
  refine ⟨fun a => U (i a),fun a => ⟨hi a (UniformSpace.mem_ball_self a hR),simple _⟩,fun x => ?_⟩
  have near : R ∈ 𝓝 (x,x) := nhds_le_uniformity x hR
  rw [nhds_prod_eq,mem_prod_same_iff] at near
  obtain ⟨N,hN,sub⟩ := near
  obtain ⟨V,⟨hV,path⟩,hVN⟩ := (path_connected_basis x).mem_iff.mp hN
  exact ⟨V,hV,path,fun a ha b hb => hi a (sub (mk_mem_prod (hVN ha) (hVN hb)))⟩

/-- Two paths inside a simply connected piece are homotopic. -/
lemma homotopic_inside {W : Set X} [SimplyConnectedSpace W] {a b : X} (p q : Path a b)
    (hp : ∀ t, p t ∈ W) (hq : ∀ t, q t ∈ W) : p.Homotopic q := by
  have ha : a ∈ W := p.source ▸ hp 0
  have hb : b ∈ W := p.target ▸ hp 1
  let p' : Path (⟨a,ha⟩ : W) ⟨b,hb⟩ :=
    ⟨⟨fun t => ⟨p t,hp t⟩,by fun_prop⟩,Subtype.ext p.source,Subtype.ext p.target⟩
  let q' : Path (⟨a,ha⟩ : W) ⟨b,hb⟩ :=
    ⟨⟨fun t => ⟨q t,hq t⟩,by fun_prop⟩,Subtype.ext q.source,Subtype.ext q.target⟩
  exact (SimplyConnectedSpace.paths_homotopic p' q').map ⟨Subtype.val,continuous_subtype_val⟩

instance interval_simply : SimplyConnectedSpace I :=
  haveI : ContractibleSpace I := (convex_Icc (0:ℝ) 1).contractibleSpace ⟨0,by simp⟩
  inferInstance

instance interval_locally : LocallyPathConnectedSpace I := (convex_Icc (0:ℝ) 1).locallyPathConnectedSpace

/-- Every homomorphism from the loop group comes from a closed function. -/
theorem onto [CompactSpace X] [T2Space X] [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    (h : Tame X) (x : X) : Function.Surjective (holonomy K x) := by
  classical
  intro ρ
  obtain ⟨W,hW,small⟩ := small_pieces h
  have inst (a) : SimplyConnectedSpace (W a) := (hW a).2
  have join (a b) (hb : b ∈ W a) : JoinedIn (W a) a b :=
    (isPathConnected_iff_pathConnectedSpace.mpr inferInstance).joinedIn a (hW a).1 b hb
  let s (a b : X) : K := if hb : b ∈ W a then value ρ (kind (join a b hb).somePath) else 0
  have s_path {a b : X} (r : Path a b) (hr : ∀ t, r t ∈ W a) : s a b = value ρ (kind r) := by
    have hb : b ∈ W a := r.target ▸ hr 1
    simp only [s,dif_pos hb]
    congr 1
    exact Quotient.sound (homotopic_inside (W := W a) _ r (join a b hb).somePath_mem hr)
  have s_near {V : Set X} (path : IsPathConnected V) (sub : ∀ a ∈ V, V ⊆ W a) {a b : X}
      (r : Path a b) (hr : ∀ t, r t ∈ V) : s a b = value ρ (kind r) :=
    s_path r fun t => sub a (r.source ▸ hr 0) (hr t)
  have closed : s ∈ Closed X K := fun y => by
    obtain ⟨V,hV,path,sub⟩ := small y
    refine ⟨V,hV,fun a ha b hb c hc => ?_⟩
    have p := path.joinedIn a ha b hb
    have q := path.joinedIn b hb c hc
    rw [s_near path sub p.somePath p.somePath_mem,s_near path sub q.somePath q.somePath_mem,
      s_near path sub (p.somePath.trans q.somePath) ?_,← value_trans]
    · rfl
    · intro t
      have := mem_range_self (f := p.somePath.trans q.somePath) t
      rw [Path.trans_range] at this
      rcases this with ⟨u,hu⟩ | ⟨u,hu⟩
      · exact hu ▸ p.somePath_mem u
      · exact hu ▸ q.somePath_mem u
  have sum {a b : X} (p : Path a b) : total p.toContinuousMap (⟨s,closed⟩ : Closed X K) =
      value ρ (kind p) := by
    obtain ⟨f,ha,hb⟩ := p
    change f 0 = a at ha
    change f 1 = b at hb
    subst ha hb
    let run (t : I) : Path (0:I) t := PathConnectedSpace.somePath 0 t
    have step {t u : I} (e : Path t u) : value ρ (kind ((run u).map f.continuous)) =
        value ρ (kind ((run t).map f.continuous)) + value ρ (kind (e.map f.continuous)) := by
      rw [← value_trans]
      congr 1
      have := (SimplyConnectedSpace.paths_homotopic (run u) ((run t).trans e)).map f
      refine (Quotient.sound this).trans ?_
      change kind (((run t).trans e).map f.continuous) = _
      rw [Path.map_trans]; rfl
    refine (total_eq (f := f) (g := fun t => value ρ (kind ((run t).map f.continuous))) fun t => ?_).trans ?_
    · obtain ⟨V,hV,path,sub⟩ := small (f t)
      obtain ⟨M,⟨hM,pathM⟩,hMV⟩ := (path_connected_basis t).mem_iff.mp (f.continuous.continuousAt hV)
      refine ⟨M,hM,fun u hu v hv => ?_⟩
      have j := pathM.joinedIn u hu v hv
      change s (f u) (f v) - (value ρ _ - value ρ _) = 0
      rw [s_near path sub (j.somePath.map f.continuous) (fun t => hMV (j.somePath_mem t)),
        step j.somePath]
      ring
    · let whole : Path (0:I) 1 := ⟨.id I,rfl,rfl⟩
      have := step whole
      change value ρ (kind ((run 1).map f.continuous)) - value ρ (kind ((run 0).map f.continuous)) = _
      rw [this]
      exact add_sub_cancel_left _ _
  refine ⟨⟨s,closed⟩,AddMonoidHom.ext fun q => ?_⟩
  obtain ⟨p,hp⟩ := Path.Homotopic.Quotient.mk_surjective q.toMul.unop.toPath
  change turn _ q.toMul.unop.toPath = ρ q
  rw [← hp]
  refine (sum p).trans ((value_loop ρ _).trans ?_)
  rw [show kind p = _ from hp]; rfl

variable (K) in
/-- Classes of closed local differences are the homomorphisms from the loop group. -/
def classes_homs [CompactSpace X] [T2Space X] [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    (h : Tame X) (x : X) : Classes X K ≃ₗ[K] (Additive (definition_9_13 x) →+ K) :=
  Submodule.quotEquivOfEq _ _ (kernel x).symm ≪≫ₗ
    LinearMap.quotKerEquivOfSurjective _ (onto h x)

/-- Spaces with isomorphic loop groups have equally many independent classes. -/
theorem same_dimension {Y : Type} [TopologicalSpace Y] [CompactSpace X] [T2Space X]
    [PathConnectedSpace X] [LocallyPathConnectedSpace X] [CompactSpace Y] [T2Space Y]
    [PathConnectedSpace Y] [LocallyPathConnectedSpace Y] (hX : Tame X) (hY : Tame Y) {x : X} {y : Y}
    (e : definition_9_13 x ≃* definition_9_13 y) :
    Module.finrank K (Classes X K) = Module.finrank K (Classes Y K) := by
  have u : (Additive (definition_9_13 x) →+ K) ≃ₗ[K] (Additive (definition_9_13 y) →+ K) :=
    { toFun := fun f => f.comp e.symm.toAdditive.toAddMonoidHom
      invFun := fun f => f.comp e.toAdditive.toAddMonoidHom
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun f => by ext g; exact congrArg f (e.toAdditive.symm_apply_apply g)
      right_inv := fun f => by ext g; exact congrArg f (e.toAdditive.apply_symm_apply g) }
  exact (classes_homs K hX x ≪≫ₗ u ≪≫ₗ (classes_homs K hY y).symm).finrank_eq

end
end Kinsey.TopologyOfSurfaces.Chapter09.LoopClasses
