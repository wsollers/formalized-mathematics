import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.PlaneBranches
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.HypersurfaceComponents
import Mathlib.RingTheory.RootsOfUnity.Complex

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Chapter01 Set Filter Function Metric Polynomial SheetSelection PlaneBranches
open scoped Topology

namespace BranchProduct

abbrev Plane := Space 1 × ℂ

structure Branch where
  degree : ℕ
  positive : 0 < degree
  height : ℂ → ℂ
  zero : height 0 = 0
  hol : ∀ᶠ x in 𝓝 (0:ℂ), DifferentiableAt ℂ height x
  simple : ∃ D ∈ 𝓝 (0:ℂ), InjOn (fun z => (z ^ degree,height z)) D

def Branch.chart (b : Branch) (t : ℂ) : Plane :=
  (scalar.symm (t ^ b.degree),b.height t)

def Represented (f : Plane → ℂ) :=
  ∃ (ι : Type) (_ : Finite ι) (b : ι → Branch),
    ∀ᶠ z in 𝓝 (0:Plane), f z = 0 ↔ ∃ i, z ∈ range (b i).chart

def equation {k : ℕ} (c : Space 1 → Space k) (z : Plane) :=
  (universal (c z.1)).eval z.2

lemma irreducible {k : ℕ} (c : Space 1 → Space k)
    (d : ∀ᶠ x in 𝓝 0, DifferentiableAt ℂ c x) (z : c 0 = 0)
    (irr : Irreducible (X^k + lowPoly c d)) :
    ¬ definition_6_7_1 (curve fun x => universal (c x)) 0 := by
  let s := @AdaptedCylinder.split 1
  have a : s 0 = 0 := Prod.ext (map_zero _) rfl
  have b : s.symm 0 = 0 := s.symm_apply_eq.mpr a.symm
  have ds : Differentiable ℂ s := AdaptedCylinder.split_diff
  have db : Differentiable ℂ s.symm := AdaptedCylinder.join_diff
  have la : Tendsto s (𝓝 0) (𝓝 0) := by simpa [a] using ds.continuous.tendsto 0
  have lb : Tendsto s.symm (𝓝 0) (𝓝 0) := by simpa [b] using db.continuous.tendsto 0
  let L := exercise_6_4_3 s s.symm la lb (Eventually.of_forall ds) (Eventually.of_forall db)
    (Eventually.of_forall s.apply_symm_apply) (Eventually.of_forall s.symm_apply_apply)
  have prime := (MulEquiv.irreducible_iff L).mpr
    (exercise_6_4_7 (Preparation.distinguished c d z) irr)
  have diff : ∀ᶠ x in 𝓝 (0:Plane), DifferentiableAt ℂ (equation c) x := by
    filter_upwards [(continuous_fst.tendsto (0:Plane)).eventually d] with x hx
    exact (universal_eval_diff k (c x.1,x.2)).comp x
      ((hx.comp _ differentiableAt_fst).prodMk differentiableAt_snd)
  have equal : evaluate 1 (X ^ k + lowPoly c d) = germ 0 (equation c) diff :=
    Subtype.ext (evaluate_monic c d)
  rw [equal] at prime
  have pull : ∀ᶠ x in 𝓝 (0 : Space 2), DifferentiableAt ℂ (equation c ∘ s) x :=
    (la.eventually diff).mono fun x hx => hx.comp _ (ds x)
  exact (HypersurfaceComponents.ideal pull prime).2

lemma single {k : ℕ} (c : Space 1 → Space k)
    (d : ∀ᶠ x in 𝓝 0, DifferentiableAt ℂ c x) (z : c 0 = 0)
    (irr : Irreducible (X^k + lowPoly c d)) : Represented (equation c) := by
  have kp : 0 < k := by
    by_contra! h
    have e : k = 0 := by omega
    subst k
    exact irr.not_isUnit (by simp [lowPoly])
  obtain ⟨r,pos,g,dg,zero,inj,onto⟩ := exercise_6_7_5 c d z irr (irreducible c d z irr)
  let D := {t : ℂ | t ^ k ∈ ball (0:ℂ) r}
  have op : IsOpen D := isOpen_ball.preimage (continuous_id.pow k)
  have m : 0 ∈ D := by simp [D,zero_pow kp.ne',pos]
  let b : Branch := ⟨k,kp,g,zero,(op.eventually_mem m).mono
    (fun _ ht => dg.differentiableAt (op.mem_nhds ht)),D,op.mem_nhds m,inj⟩
  refine ⟨Unit,inferInstance,fun _ => b,?_⟩
  have small : ∀ᶠ y in 𝓝 (0:Plane), scalar y.1 ∈ ball 0 r :=
    (scalar.continuous.comp continuous_fst).continuousAt.preimage_mem_nhds (ball_mem_nhds _ pos)
  filter_upwards [small] with y hy
  have root : equation c y = 0 ↔ (scalar y.1,y.2) ∈ zeros (fun x => universal (c x)) r := by
    simp only [zeros,mem_setOf_eq,hy,true_and,Homeomorph.symm_apply_apply,equation]
  rw [root,← onto]
  constructor
  · rintro ⟨t,_,e⟩
    have snd := congrArg Prod.snd e
    exact ⟨(),t,Prod.ext (scalar.symm_apply_eq.mpr (congrArg Prod.fst e)) snd⟩
  · rintro ⟨_,t,rfl⟩
    have h : scalar (b.chart t).1 = t ^ k := scalar.apply_symm_apply _
    exact ⟨t,show t ^ k ∈ ball (0:ℂ) r from h ▸ hy,Prod.ext h.symm rfl⟩


lemma combine {f g h : Plane → ℂ} (left : Represented g) (right : Represented h)
    (eq : f =ᶠ[𝓝 0] g * h) : Represented f := by
  obtain ⟨ι,fin,b,good⟩ := left
  obtain ⟨κ,finite,c,valid⟩ := right
  refine ⟨ι ⊕ κ,inferInstance,Sum.elim b c,?_⟩
  filter_upwards [good,valid,eq] with z l r e
  rw [e,Pi.mul_apply,mul_eq_zero,l,r]
  exact ⟨fun h => h.elim (fun ⟨i,x⟩ => ⟨.inl i,x⟩) (fun ⟨j,y⟩ => ⟨.inr j,y⟩),
    fun h => by
      rcases h with ⟨i|j,h⟩
      · exact .inl ⟨i,h⟩
      · exact .inr ⟨j,h⟩⟩

lemma decompose {k : ℕ} {P : (BaseRing 1)[X]} (dist : DistinguishedGerm k P)
    {f : Plane → ℂ} (rep : (evaluate 1 P).val = p167_l09 0 f) : Represented f := by
  letI := exercise_6_1_3_a (0 : Space 1)
  induction k using Nat.strong_induction_on generalizing P f with
  | h k ih =>
    by_cases one : P = 1
    · rw [one,map_one] at rep
      have eq : f =ᶠ[𝓝 0] 1 := Germ.coe_eq.mp rep.symm
      refine ⟨Empty,inferInstance,Empty.elim,?_⟩
      filter_upwards [eq] with z e
      simp [e]
    by_cases irr : Irreducible P
    · obtain ⟨c,d,z,rfl⟩ := Preparation.shape dist
      have eq : f =ᶠ[𝓝 0] equation c := Germ.coe_eq.mp (rep.symm.trans (evaluate_monic c d))
      obtain ⟨ι,fin,b,good⟩ := single c d z irr
      exact ⟨ι,fin,b,(eq.and good).mono fun _ h => (congrArg (· = 0) h.1).to_iff.trans h.2⟩
    rw [irreducible_of_monic dist.1 one] at irr
    push Not at irr
    obtain ⟨Q,R,q,r,eq,nq,nr⟩ := irr
    have deg := q.natDegree_mul r
    rw [eq,dist.2.1] at deg
    have pq := mt q.natDegree_eq_zero.mp nq
    have pr := mt r.natDegree_eq_zero.mp nr
    obtain ⟨g,_,germG⟩ := represent (evaluate 1 Q)
    obtain ⟨h,_,germH⟩ := represent (evaluate 1 R)
    refine combine
      (ih Q.natDegree (by omega) (Factoriality.factor dist q (eq ▸ dvd_mul_right Q R))
        (f := g) (congrArg Subtype.val germG))
      (ih R.natDegree (by omega) (Factoriality.factor dist r (eq ▸ dvd_mul_left R Q))
        (f := h) (congrArg Subtype.val germH)) ?_
    rw [← eq,map_mul,germG,germH] at rep
    exact Germ.coe_eq.mp rep.symm

lemma verticalOrder {f : Plane → ℂ} {k : ℕ} (d : ∀ᶠ z in 𝓝 0, DifferentiableAt ℂ f z)
    (ord : analyticOrderAt (fun t => f (0,t)) 0 = k) : Represented f := by
  obtain ⟨c,u,⟨z,h,eq⟩,_⟩ := exercise_6_2_9 d ord
  obtain ⟨ι,fin,b,good⟩ := decompose (Preparation.distinguished c h z)
    (f := equation c) (evaluate_monic c h)
  refine ⟨ι,fin,b,?_⟩
  filter_upwards [eq,good] with x e all
  rw [e.2.2,mul_eq_zero,or_iff_right e.2.1]
  exact all


variable {Y : Set (Space 2)}

@[simp] lemma Branch.center (b : Branch) : b.chart 0 = 0 := by
  simp [chart,zero_pow b.positive.ne',b.zero]

lemma Branch.differentiable (b : Branch) :
    ∀ᶠ t in 𝓝 0, DifferentiableAt ℂ b.chart t := by
  filter_upwards [b.hol] with t ht
  exact ((tuple_diff _).comp t (differentiableAt_id.pow b.degree)).prodMk ht

lemma Branch.small (b : Branch) {p : ℂ → Prop} (h : ∀ᶠ t in 𝓝 0, p t) :
    ∀ᶠ z in 𝓝 (0:Plane), ∀ t, b.chart t = z → p t := by
  obtain ⟨s,sp,incl⟩ := Metric.mem_nhds_iff.mp h
  have near : ∀ᶠ z in 𝓝 (0:Plane), scalar z.1 ∈ ball 0 (s ^ b.degree) :=
    (scalar.continuous.comp continuous_fst).continuousAt.preimage_mem_nhds
      (ball_mem_nhds _ (pow_pos sp _))
  filter_upwards [near] with z hz
  rintro t rfl
  simp only [chart,Homeomorph.apply_symm_apply,mem_ball,dist_zero_right,norm_pow] at hz
  apply incl
  rw [mem_ball,dist_zero_right]
  exact lt_of_not_ge fun a => hz.not_ge (pow_le_pow_left₀ sp.le a _)

lemma dichotomy {N : ℕ} {Y : Set (Space N)} {γ : ℂ → Space N} (a : EquationsAt 0 Y)
    (center : γ 0 = 0) (d : ∀ᶠ t in 𝓝 0, DifferentiableAt ℂ γ t) :
    (∀ᶠ t in 𝓝 0, γ t ∈ Y) ∨ (∀ᶠ t in 𝓝 0, t ≠ 0 → γ t ∉ Y) := by
  obtain ⟨V,F,op,m,diff,cut⟩ := a
  have lim : Tendsto γ (𝓝 0) (𝓝 0) := by simpa [center] using d.self_of_nhds.continuousAt.tendsto
  obtain ⟨s,sp,sub⟩ := Metric.mem_nhds_iff.mp (d.and (lim.eventually (op.eventually_mem m)))
  have hol (f) (hf : f ∈ F) : DifferentiableOn ℂ (f ∘ γ) (ball 0 s) :=
    (diff _ hf).comp (fun _ h => (sub h).1.differentiableWithinAt) fun _ h => (sub h).2
  by_cases all : ∀ f ∈ F, (f ∘ γ) =ᶠ[𝓝 0] 0
  · left
    filter_upwards [ball_mem_nhds 0 sp] with t ht
    apply (cut _ (sub ht).2).mpr
    intro f hf
    exact ((hol f hf).analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
      analyticOnNhd_const (isConnected_ball sp).isPreconnected (mem_ball_self sp) (all _ hf) ht
  · right
    push Not at all
    obtain ⟨f,hf,bad⟩ := all
    have away := (((hol f hf).analyticAt (ball_mem_nhds 0 sp)).eventually_eq_zero_or_eventually_ne_zero).resolve_left bad
    filter_upwards [ball_mem_nhds 0 sp,eventually_nhdsWithin_iff.mp away] with t ht ne
    exact fun nz mem => ne nz ((cut _ (sub ht).2).mp mem _ hf)

lemma nonisolated {N : ℕ} {Y : Set (Space N)} (dim : LocalDimension Y 0 1) :
    ¬ ∀ᶠ z in 𝓝 0, z ∈ Y → z = 0 := by
  intro isolated
  have zero := p185_l20 dim.1 isolated
  have unique := (p186_l28 zero).2.unique dim.2
  omega


lemma select {ι : Type} [Finite ι] (b : ι → Branch) (a : EquationsAt 0 Y)
    (dim : LocalDimension Y 0 1) (L : Plane ≃L[ℂ] Space 2)
    (cover : ∀ᶠ z in 𝓝 (0:Plane), L z ∈ Y → ∃ i, z ∈ range (b i).chart) :
    ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (B : J → Branch),
      ∀ᶠ z in 𝓝 (0:Plane), L z ∈ Y ↔ ∃ i, z ∈ range (B i).chart := by
  classical
  let keep (i : ι) := ∀ᶠ t in 𝓝 0, L ((b i).chart t) ∈ Y
  let J := {i // keep i}
  let B (i : J) := b i.val
  have pick (i : ι) : ∀ᶠ z in 𝓝 (0:Plane), ∀ t, (b i).chart t = z →
      ((L ((b i).chart t) ∈ Y → keep i ∨ t = 0) ∧ (keep i → L ((b i).chart t) ∈ Y)) := by
    apply (b i).small
    by_cases yes : keep i
    · filter_upwards [yes] with t ht using ⟨fun _ => .inl yes,fun _ => ht⟩
    have d : ∀ᶠ t in 𝓝 0, DifferentiableAt ℂ (fun x => L ((b i).chart x)) t :=
      (b i).differentiable.mono fun t ht => (L.differentiable _).comp t ht
    have outside := (dichotomy a (by simp) d).resolve_left yes
    filter_upwards [outside] with t ht using
      ⟨fun mem => .inr (Classical.byContradiction fun nz => ht nz mem),fun h => (yes h).elim⟩
  have sub : ∀ᶠ z in 𝓝 (0:Plane), L z ∈ Y → (∃ i, z ∈ range (B i).chart) ∨ z = 0 := by
    filter_upwards [cover,eventually_all.mpr pick] with z hz all
    intro mem
    obtain ⟨i,t,rfl⟩ := hz mem
    rcases (all i t rfl).1 mem with valid | zero
    · exact .inl ⟨⟨i,valid⟩,t,rfl⟩
    · exact .inr (by simp [zero])
  have ne : Nonempty J := by
    by_contra empty
    apply nonisolated dim
    have lim : Tendsto L.symm (𝓝 0) (𝓝 0) := by simpa using L.symm.continuous.tendsto 0
    filter_upwards [lim.eventually sub] with y h
    intro mem
    rcases h (by simpa using mem) with ⟨i,_⟩ | z
    · exact (empty ⟨i⟩).elim
    · simpa using congrArg L z
  refine ⟨J,Fintype.ofFinite J,ne,B,?_⟩
  filter_upwards [sub,eventually_all.mpr pick] with z hz all
  constructor
  · intro mem
    rcases hz mem with h | rfl
    · exact h
    · exact ⟨ne.some,0,(B ne.some).center⟩
  · rintro ⟨i,t,rfl⟩
    exact (all i.val t rfl).2 i.property


open scoped Real

def rotate (d : ℕ) := Complex.exp (2 * π * Complex.I / d)

lemma rotations {d : ℕ} (pos : 0 < d) {x t : ℂ} :
    t ^ d = x ↔ ∃ m : Fin d, rotate d ^ m.val * x ^ ((d : ℂ)⁻¹) = t := by
  letI : NeZero d := ⟨pos.ne'⟩
  have primitive : IsPrimitiveRoot (rotate d) d := Complex.isPrimitiveRoot_exp d pos.ne'
  let a := x ^ ((d : ℂ)⁻¹)
  have root : a ^ d = x := Complex.cpow_nat_inv_pow _ pos.ne'
  constructor
  · intro eq
    by_cases zero : a = 0
    · have e : x = 0 := by rw [← root,zero,zero_pow pos.ne']
      have h : t = 0 := eq_zero_of_pow_eq_zero (eq.trans e)
      exact ⟨⟨0,pos⟩,show rotate d ^ (0:ℕ) * a = t by rw [zero,mul_zero,h]⟩
    have unity : (t / a) ^ d = 1 := by
      rw [div_pow,eq,← root]
      exact div_self (pow_ne_zero _ zero)
    obtain ⟨m,lt,power⟩ := primitive.eq_pow_of_pow_eq_one unity
    exact ⟨⟨m,lt⟩,(eq_div_iff zero).mp power⟩
  · rintro ⟨m,rfl⟩
    rw [mul_pow,← pow_mul,mul_comm m.val,pow_mul,primitive.pow_eq_one,one_pow,one_mul]
    exact root

lemma product {ι : Type} [Fintype ι] (B : ι → Branch) (z : Plane) :
    (∃ i, z ∈ range (B i).chart) ↔
      (∏ i, ∏ m : Fin (B i).degree, (z.2 - (B i).height
        (rotate (B i).degree ^ m.val * scalar z.1 ^ (((B i).degree : ℂ)⁻¹)))) = 0 := by
  classical
  simp only [Finset.prod_eq_zero_iff,Finset.mem_univ,true_and,sub_eq_zero]
  constructor
  · rintro ⟨i,t,rfl⟩
    obtain ⟨m,h⟩ := (rotations (B i).positive (x := scalar ((B i).chart t).1) (t := t)).mp
      (scalar.apply_symm_apply _).symm
    exact ⟨i,m,by rw [h]; rfl⟩
  · rintro ⟨i,m,eq⟩
    refine ⟨i,_,Prod.ext ?_ eq.symm⟩
    exact scalar.symm_apply_eq.mpr ((rotations (B i).positive).mpr ⟨m,rfl⟩)


lemma chooseDirection (a : EquationsAt 0 Y) (dim : LocalDimension Y 0 1) :
    ∃ (L : Plane ≃L[ℂ] Space 2) (ι : Type) (_ : Fintype ι) (_ : Nonempty ι)
      (B : ι → Branch),
      ∀ᶠ z in 𝓝 (0:Plane), L z ∈ Y ↔ ∃ i, z ∈ range (B i).chart := by
  have boundary : Y ∉ 𝓝 0 := by
    intro inside
    have eq := (p186_l28 (interior_chart inside)).2.unique dim.2
    omega
  obtain ⟨f,localEq,nonzero⟩ := AdaptedCylinder.equationAtBoundary a boundary
  obtain ⟨A,_,_,_,⟨L,affine⟩,k,_,ord⟩ := AdaptedCylinder.coordinates
    (localEq.mono fun _ h => h.1) (localEq.self_of_nhds.2 dim.1) nonzero
  have e : (A : Plane → Space 2) = L := funext fun z => (affine z).trans (zero_add _)
  rw [e] at ord
  have lim : Tendsto L (𝓝 0) (𝓝 0) := by simpa using L.continuous.tendsto 0
  have d : ∀ᶠ z in 𝓝 0, DifferentiableAt ℂ (f ∘ L) z :=
    (lim.eventually localEq).mono fun z h => h.1.comp _ (L.differentiable z)
  obtain ⟨ι,fin,b,h⟩ := verticalOrder d ord
  refine ⟨L,select b a dim L ?_⟩
  filter_upwards [h,lim.eventually localEq] with z hz eq
  exact fun mem => hz.mp (eq.2 mem)

end BranchProduct
open BranchProduct
open scoped Real

/-- Exercise 6.7.6. Factor one containing equation after a single
linear change and keep precisely the branches on which all equations
vanish. The inner product ranges over every determination of the root. -/
theorem exercise_6_7_6 {Y : Set (Space 2)} (a : EquationsAt 0 Y)
    (dim : LocalDimension Y 0 1) :
    ∃ (L : Plane ≃L[ℂ] Space 2) (ι : Type) (_ : Fintype ι) (_ : Nonempty ι)
      (d : ι → ℕ) (c : ι → ℂ → ℂ),
      (∀ i, 0 < d i ∧ c i 0 = 0 ∧ ∀ᶠ t in 𝓝 0, DifferentiableAt ℂ (c i) t) ∧
      ∀ᶠ z in 𝓝 (0:Plane), L z ∈ Y ↔
        (∏ i, ∏ m : Fin (d i), (z.2 - c i
          (Complex.exp (2 * π * Complex.I / d i) ^ m.val *
            scalar z.1 ^ ((d i : ℂ)⁻¹)))) = 0 := by
  obtain ⟨L,ι,fin,ne,B,cover⟩ := chooseDirection a dim
  exact ⟨L,ι,fin,ne,fun i => (B i).degree,fun i => (B i).height,
    fun i => ⟨(B i).positive,(B i).zero,(B i).hol⟩,
    cover.mono fun z h => h.trans (BranchProduct.product B z)⟩
abbrev PlaneCurvePuiseuxProduct := @exercise_6_7_6


end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
