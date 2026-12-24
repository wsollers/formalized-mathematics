import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.SingleCycle
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.LocalProjection
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.GenericRoots

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Chapter01 Set Filter Function Polynomial Metric SheetSelection Puiseux
open scoped Topology

namespace PlaneBranches

variable {k : ℕ} {r : ℝ} {P : Space 1 → ℂ[X]}

def scalar : Space 1 ≃ₜ ℂ where
  toFun x := x 0
  invFun z := fun _ => z
  left_inv x := by ext i; exact congrArg x (Subsingleton.elim _ _)
  right_inv _ := rfl
  continuous_toFun := continuous_apply 0
  continuous_invFun := continuous_pi fun _ => continuous_id

lemma scalar_diff : Differentiable ℂ scalar := differentiable_apply 0

lemma tuple_diff : Differentiable ℂ scalar.symm :=
  differentiable_pi.mpr fun _ => differentiable_id

@[simp] lemma scalar_zero : scalar 0 = 0 := rfl
@[simp] lemma tuple_zero : scalar.symm 0 = 0 := rfl

lemma norm_scalar (x : Space 1) : ‖scalar x‖ = ‖x‖ := by
  rw [← scalar.symm_apply_apply x]
  simp only [Homeomorph.apply_symm_apply]
  exact (pi_norm_const _).symm

lemma scalar_ball (x : Space 1) : scalar x ∈ ball 0 r ↔ x ∈ ball 0 r := by
  simp only [mem_ball,dist_zero_right,norm_scalar]

lemma simpleNear (c : Space 1 → Space k)
    (d : ∀ᶠ x in 𝓝 0, DifferentiableAt ℂ c x) (z : c 0 = 0)
    (irr : Irreducible (X^k + lowPoly c d)) :
    ∀ᶠ x in 𝓝 (0:Space 1), x ≠ 0 → (universal (c x)).roots.Nodup := by
  obtain ⟨g,ne,good⟩ := GenericRoots.simpleOff c d z irr
  obtain ⟨s,sp,h⟩ := Metric.mem_nhds_iff.mp good
  have hol : DifferentiableOn ℂ (g ∘ scalar.symm) (ball 0 s) := by
    apply DifferentiableOn.comp (t := ball 0 s)
      (fun x hx => (h hx).1.differentiableWithinAt) tuple_diff.differentiableOn
    intro y hy
    rwa [← scalar_ball,Homeomorph.apply_symm_apply]
  have lim : Tendsto scalar (𝓝 0) (𝓝 0) := scalar.continuous.tendsto 0
  have nonzero : ¬ (g ∘ scalar.symm) =ᶠ[𝓝 0] 0 := by
    intro eq
    apply ne
    filter_upwards [lim.eventually eq] with x hx
    simpa using hx
  have away := ((hol.analyticAt (ball_mem_nhds 0 sp)).eventually_eq_zero_or_eventually_ne_zero).resolve_left nonzero
  filter_upwards [good,lim.eventually (eventually_nhdsWithin_iff.mp away)] with x hx a
  intro nz
  apply hx.2
  have b := a (show scalar x ≠ 0 from fun e => nz (scalar.injective e))
  simpa using b


def disk (r : ℝ) := ball (0 : Space 1) r
def vertical := ball (0:ℂ) 1
def off (r : ℝ) := regularSet (disk r) scalar
def curve (P : Space 1 → ℂ[X]) :=
  {z : Space 2 | (P (base z)).eval (z 0) = 0}
def patch (P : Space 1 → ℂ[X]) (r : ℝ) := tube (disk r) vertical ∩ curve P
def sheet (P : Space 1 → ℂ[X]) (r : ℝ) := patch P r ∩ tube (off r) vertical

lemma project_mem (x : Space 1) : scalar x ∈ punctured r ↔ x ∈ off r :=
  and_congr (scalar_ball x) Iff.rfl

lemma central (kp : 0 < k) (poly : WeierstrassPolynomial (disk r) k P) (t : ℂ) :
    (P 0).eval t = 0 ↔ t = 0 := by
  rw [poly.2.2.2.1,eval_pow,eval_X]
  exact ⟨eq_zero_of_pow_eq_zero,fun e => by rw [e,zero_pow kp.ne']⟩

lemma cylinder (c : Space 1 → Space k)
    (d : ∀ᶠ x in 𝓝 0, DifferentiableAt ℂ c x) (z : c 0 = 0)
    (irr : Irreducible (X^k + lowPoly c d)) (big : 1 < k) :
    let P := fun x => universal (c x)
    ∃ r : ℝ, 0 < r ∧ WeierstrassPolynomial (disk r) k P ∧
      (∀ x ∈ disk r, ∀ t, (P x).eval t = 0 → t ∈ vertical) ∧
      p178_l09 (disk r) vertical (fun z => (P z.1).eval z.2) k scalar := by
  classical
  intro P
  have uni := universal_distinguished k
  have confined : ∀ᶠ x in 𝓝 0, ∀ t ∈ (P x).roots, t ∈ vertical :=
    (show Tendsto c (𝓝 0) (𝓝 0) by simpa [z] using d.self_of_nhds.continuousAt.tendsto).eventually
      (p170_l18 uni one_pos)
  obtain ⟨r,pos,h⟩ := Metric.mem_nhds_iff.mp (d.and (confined.and (simpleNear c d z irr)))
  have poly : WeierstrassPolynomial (disk r) k P := by
    refine ⟨isOpen_ball,mem_ball_self pos,fun x _ => uni.2.2.1 (c x) trivial,
      by simp [P,z,universal,low_zero],?_⟩
    intro i hi
    have a : DifferentiableOn ℂ c (disk r) := fun _ hx => (h hx).1.differentiableWithinAt
    exact (uni.2.2.2.2 i hi).comp a (mapsTo_univ _ _)
  have inside (x) (hx : x ∈ disk r) (t) (root : (P x).eval t = 0) : t ∈ vertical :=
    (h hx).2.1 t ((mem_roots (poly.2.2.1 _ hx).1.ne_zero).mpr root)
  refine ⟨r,pos,poly,inside,scalar_diff.differentiableOn,?_,?_⟩
  · intro eq
    have all : ∀ᶠ x in 𝓝 (0:Space 1), x = 0 := by
      filter_upwards [ball_mem_nhds 0 pos] with x hx using scalar.injective (eq hx)
    obtain ⟨x,hx,ne⟩ := ((all.filter_mono
      (nhdsWithin_le_nhds (s := {0}ᶜ))).and self_mem_nhdsWithin).exists
    exact ne hx
  intro x hx
  let Z := p176_l46 vertical (fun t => (P x).eval t)
  have roots : Z = ((P x).roots.toFinset : Set ℂ) := by
    ext t
    rw [Finset.mem_coe,Multiset.mem_toFinset,mem_roots (poly.2.2.1 _ hx).1.ne_zero]
    exact ⟨fun h => h.2,fun h => ⟨inside _ hx _ h,h⟩⟩
  refine ⟨show Z.Finite by rw [roots]; exact Finset.finite_toSet _,?_,?_⟩
  · intro ne
    change Z.ncard = k
    rw [roots,ncard_coe_finset,Multiset.toFinset_card_of_nodup
      ((h hx).2.2 (fun e => ne (e ▸ scalar_zero))),← (IsAlgClosed.splits _).natDegree_eq_card_roots]
    exact (poly.2.2.1 _ hx).2
  · intro zero
    have e : x = 0 := scalar.injective zero
    subst x
    have one : Z = {0} := by
      ext t
      exact ⟨fun h => (central (by omega) poly t).mp h.2,fun h =>
        ⟨h.symm ▸ mem_ball_self one_pos,(central (by omega) poly t).mpr h⟩⟩
    change Z.ncard < k
    rwa [one,ncard_singleton]


lemma connected (pos : 0 < r) (kp : 0 < k) (poly : WeierstrassPolynomial (disk r) k P)
    (discr : p178_l09 (disk r) vertical (fun z => (P z.1).eval z.2) k scalar)
    (irr : ¬ definition_6_7_1 (curve P) 0) : IsConnected (sheet P r) := by
  let W := tube (disk r) vertical
  let Z := patch P r
  have dom : Chapter00.Domain (disk r) := ⟨isOpen_ball,isConnected_ball pos⟩
  have vert : Chapter00.Domain vertical := ⟨isOpen_ball,isConnected_ball one_pos⟩
  have opened : IsOpen W := openTube dom.1 vert.1
  have origin : 0 ∈ W := ⟨by rw [map_zero]; exact mem_ball_self pos,mem_ball_self one_pos⟩
  have zero : 0 ∈ Z :=
    ⟨origin,by change (P (base 0)).eval 0 = 0; rw [map_zero]; exact (central kp poly 0).mpr rfl⟩
  have conn : IsConnected W := by
    have image : W = (@AdaptedCylinder.split 1).symm '' (disk r ×ˢ vertical) := by
      rw [Equiv.image_symm_eq_preimage]
      rfl
    rw [image]
    exact (dom.2.prod vert.2).image _ AdaptedCylinder.join_diff.continuous.continuousOn
  have diff : DifferentiableOn ℂ (fun z : Space 2 => (P (base z)).eval (z 0)) W :=
    (weier_diff poly vertical).comp AdaptedCylinder.split_diff.differentiableOn fun _ h => h
  obtain ⟨variety,_,_,trichotomy⟩ := theorem_6_5_9 ⟨opened,conn⟩ diff
  have pure : p186_l44 Z 1 := by
    rcases trichotomy with empty|⟨_,pure⟩|full
    · exact ((Set.nonempty_iff_ne_empty.mp ⟨_,zero⟩) empty).elim
    · exact pure
    · have near : ∀ᶠ t in 𝓝 (0:ℂ), t = 0 := by
        filter_upwards [ball_mem_nhds (0:ℂ) one_pos] with t ht
        have a : graph (fun _ => t) (0:Space 1) ∈ W :=
          ⟨by rw [project]; exact mem_ball_self pos,ht⟩
        have root := (full.symm.subset a).2
        rw [project,height] at root
        exact (central kp poly t).mp root
      obtain ⟨t,eq,ne⟩ := ((near.filter_mono
        (nhdsWithin_le_nhds (s := {0}ᶜ))).and self_mem_nhdsWithin).exists
      exact (ne eq).elim
  have ir : ¬ definition_6_7_1 Z 0 := by
    rintro ⟨⟨O,F,o,m,d,e⟩,A,B,a,b,union,ne⟩
    apply irr
    have eq : curve P =ᶠ[𝓝 0] Z :=
      (opened.eventually_mem origin).mono fun _ hz => propext (and_iff_right hz).symm
    refine ⟨⟨O ∩ W,F,o.inter opened,⟨m,origin⟩,fun _ hf => (d _ hf).mono inter_subset_left,?_⟩,
      A,B,a,b,eq.trans union,ne⟩
    exact fun x hx => (and_iff_right hx.2).symm.trans (e x hx.1)
  exact (LocalProjection.connected variety zero ir (Equiv.refl _) rfl differentiable_id
    differentiable_id dom vert origin isBounded_ball poly ⟨variety,pure⟩
    (by exact (inter_eq_self_of_subset_right variety.2.1).symm)
    (fun _ hz => hz.2) discr).2.1


def projection (y : sheet P r) := scalar (base y.val)
def heightOf (y : sheet P r) := y.val 0

lemma above (y : sheet P r) : projection y ∈ punctured r :=
  (project_mem _).mpr y.property.2.1

lemma distinct : Injective (fun y : sheet P r => (projection y,heightOf y)) := by
  intro y t h
  apply Subtype.ext
  have fst := congrArg Prod.fst h
  have snd := congrArg Prod.snd h
  exact AdaptedCylinder.split.injective (Prod.ext (scalar.injective fst) snd)

lemma fiber {x : Space 1} (hx : x ∈ off r) (t : ℂ) :
    t ∈ values (sheet P r) x ↔ t ∈ vertical ∧ (P x).eval t = 0 := by
  change graph (fun _ => t) x ∈ sheet P r ↔ _
  simp only [sheet,patch,tube,curve,mem_inter_iff,mem_setOf_eq,project,height]
  exact ⟨fun h => ⟨h.2.2,h.1.2⟩,fun h => ⟨⟨⟨hx.1,h.1⟩,h.2⟩,hx,h.1⟩⟩

lemma number {x : Space 1} : Nat.card {y : sheet P r // projection y = scalar x} =
    (values (sheet P r) x).ncard := by
  let g : values (sheet P r) x → {y : sheet P r // projection y = scalar x} :=
    fun t => ⟨⟨graph (fun _ => t.val) x,t.property⟩,congrArg scalar (project (fun _ => t.val) x)⟩
  have bij : Bijective g := by
    constructor
    · intro a b h
      exact Subtype.ext (congrArg (fun y : {y : sheet P r // projection y = scalar x} => heightOf y.val) h)
    · rintro ⟨y,h⟩
      have e : base y.val = x := scalar.injective h
      have join : graph (fun _ => y.val 0) x = y.val := by
        rw [← e]
        exact ComponentFactor.join_base y.val
      have mem : graph (fun _ => y.val 0) x ∈ sheet P r := join.symm ▸ y.property
      exact ⟨⟨y.val 0,mem⟩,Subtype.ext (Subtype.ext join)⟩
  exact (Nat.card_congr (Equiv.ofBijective g bij)).symm

lemma graphs (pos : 0 < r) (poly : WeierstrassPolynomial (disk r) k P)
    (inside : ∀ x ∈ disk r, ∀ t, (P x).eval t = 0 → t ∈ vertical)
    (discr : p178_l09 (disk r) vertical (fun z => (P z.1).eval z.2) k scalar) :
    IsCoveringMapOn (projection (P := P) (r := r)) (punctured r) ∧
    (∀ z ∈ punctured r, Nat.card {y : sheet P r // projection y = z} = k) ∧
    branches (projection (P := P) (r := r)) heightOf r := by
  let F := fun z : Space 1 × ℂ => (P z.1).eval z.2
  have op : IsOpen (off r) := (p041_l37 ⟨isOpen_ball,isConnected_ball pos⟩
    (of_joint isOpen_ball discr.1) discr.2.1).1
  have diff : DifferentiableOn ℂ F (off r ×ˢ vertical) :=
    (weier_diff poly vertical).mono (Set.prod_mono inter_subset_left Subset.rfl)
  have count (x) (hx : x ∈ off r) : (zerosAt F vertical x).Finite ∧
      (zerosAt F vertical x).ncard = k :=
    ⟨(discr.2.2 x hx.1).1,(discr.2.2 x hx.1).2.1 hx.2⟩
  have roots (x) (hx : x ∈ off r) (t : ℂ) :
      (P x).eval t = 0 ↔ t ∈ values (sheet P r) x := by
    rw [fiber hx]
    exact ⟨fun h => ⟨inside _ hx.1 _ h,h⟩,And.right⟩
  have values_eq (x) (hx : x ∈ off r) : values (sheet P r) x = zerosAt F vertical x :=
    Set.ext (fiber hx)
  have ord (x) (hx : x ∈ off r) : (values (sheet P r) x).ncard = k ∧
      ∃ W, Chapter00.Domain W ∧ x ∈ W ∧ W ⊆ off r ∧ ordered (sheet P r) W k := by
    obtain ⟨W,T,α,_,_,dom,m,sub,dis,all,each⟩ :=
      exercise_6_3_2 op (show IsOpen vertical from isOpen_ball) diff hx count
    refine ⟨by rw [values_eq x hx]; exact (count _ hx).2,
      W,dom,m,sub,α,fun i => (each i).2.2.2.1,?_⟩
    intro y hy
    refine ⟨?_,(values_eq y (sub hy)).trans (all y hy)⟩
    intro i j eq
    by_contra ne
    exact disjoint_left.mp (dis ne) ((each i).2.2.1 hy) (by rw [show α i y = α j y from eq]; exact (each j).2.2.1 hy)
  refine ⟨?_,?_,?_⟩
  · have cov := (LocalProjection.covering op isOpen_ball inter_subset_right diff roots ord).homeomorph_comp scalar
    have eq : scalar.symm ⁻¹' off r = punctured r := by
      ext x
      rw [mem_preimage,← project_mem,Homeomorph.apply_symm_apply]
    rwa [eq] at cov
  · intro z hz
    obtain ⟨x,rfl⟩ := scalar.surjective z
    rw [number]
    exact (ord _ ((project_mem _).mp hz)).1
  · intro y _
    obtain ⟨W,T,α,_,_,dom,m,_,_,all,each⟩ :=
      exercise_6_3_2 op (show IsOpen vertical from isOpen_ball) diff y.property.2.1 count
    obtain ⟨i,eq⟩ := (all _ m).subset (show y.val 0 ∈ zerosAt F vertical (base y.val) from
      ⟨y.property.2.2,y.property.1.2⟩)
    have d := (each i).2.2.2.1.differentiableAt (dom.1.mem_nhds m)
    refine ⟨α i ∘ scalar.symm,?_,?_⟩
    · apply DifferentiableAt.comp _ _ (tuple_diff _)
      simpa [projection] using d
    have b : Continuous (fun z : sheet P r => base z.val) :=
      base.continuous.comp continuous_subtype_val
    have c : Continuous (fun z : sheet P r => z.val 0) :=
      (continuous_apply 0).comp continuous_subtype_val
    have t : y.val 0 ∈ T i := eq ▸ (each i).2.2.1 m
    filter_upwards [b.continuousAt.preimage_mem_nhds (dom.1.mem_nhds m),
      c.continuousAt.preimage_mem_nhds ((each i).1.mem_nhds t)] with z hz ht
    obtain ⟨_,unit,fac⟩ := (each i).2.2.2.2.2 _ hz _ ht
    have root : F (base z.val,z.val 0) = 0 := z.property.1.2
    rw [fac] at root
    simpa [heightOf,projection] using sub_eq_zero.mp
      (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp root).resolve_left unit))


def zeros (P : Space 1 → ℂ[X]) (r : ℝ) :=
  {z : ℂ × ℂ | z.1 ∈ ball (0:ℂ) r ∧ (P (scalar.symm z.1)).eval z.2 = 0}

lemma centralLimit (pos : 0 < r) (kp : 0 < k) (poly : WeierstrassPolynomial (disk r) k P)
    (t : ℂ) (mem : ((0,t) : ℂ × ℂ) ∈ closure
      ((fun y : sheet P r => (projection y,heightOf y)) '' (projection ⁻¹' punctured r))) :
    t = 0 := by
  let F := fun z : ℂ × ℂ => (P (scalar.symm z.1)).eval z.2
  have c : ContinuousAt F (0,t) := by
    have d : DifferentiableOn ℂ F (ball (0:ℂ) r ×ˢ univ) := by
      apply (weier_diff poly univ).comp
        ((tuple_diff.comp differentiable_fst).prodMk differentiable_snd).differentiableOn
      intro z hz
      exact ⟨(scalar_ball _).mp (by simpa using hz.1),trivial⟩
    exact d.continuousOn.continuousAt
      ((isOpen_ball.prod isOpen_univ).mem_nhds ⟨mem_ball_self pos,trivial⟩)
  apply (central kp poly t).mp
  by_contra ne
  have off : F (0,t) ≠ 0 := ne
  apply mem_closure_iff_frequently.mp mem
  filter_upwards [c.eventually_ne off] with z hz
  rintro ⟨y,_,rfl⟩
  apply hz
  simpa [F,projection,heightOf] using
    (show (P (base y.val)).eval (y.val 0) = 0 from y.property.1.2)

lemma image (pos : 0 < r) (kp : 0 < k) (poly : WeierstrassPolynomial (disk r) k P)
    (inside : ∀ x ∈ disk r, ∀ t, (P x).eval t = 0 → t ∈ vertical) :
    insert (0,0) (range fun y : sheet P r => (projection y,heightOf y)) = zeros P r := by
  ext z
  constructor
  · rintro (rfl | ⟨y,rfl⟩)
    · exact ⟨mem_ball_self pos,(central kp poly _).mpr rfl⟩
    · refine ⟨(above y).1,?_⟩
      change (P (scalar.symm (scalar (base y.val)))).eval (y.val 0) = 0
      rw [Homeomorph.symm_apply_apply]
      exact y.property.1.2
  · rintro ⟨hz,root⟩
    by_cases e : z.1 = 0
    · rw [e,tuple_zero] at root
      exact Or.inl (Prod.ext e ((central kp poly _).mp root))
    have hx : scalar.symm z.1 ∈ off r := (project_mem _).mp
      (by rw [Homeomorph.apply_symm_apply]; exact ⟨hz,e⟩)
    have value := (fiber (P := P) hx z.2).mpr ⟨inside _ hx.1 _ root,root⟩
    refine Or.inr ⟨⟨graph (fun _ => z.2) (scalar.symm z.1),value⟩,Prod.ext ?_ rfl⟩
    simp [projection]


def Parametrized (P : Space 1 → ℂ[X]) (k : ℕ) :=
  ∃ r : ℝ, 0 < r ∧
    let D := {z : ℂ | z ^ k ∈ ball (0:ℂ) r}
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g D ∧ g 0 = 0 ∧
      InjOn (fun z => (z ^ k,g z)) D ∧
      (fun z => (z ^ k,g z)) '' D = zeros P r

lemma linear (c : Space 1 → Space 1)
    (d : ∀ᶠ x in 𝓝 0, DifferentiableAt ℂ c x) (z : c 0 = 0) :
    Parametrized (fun x => universal (c x)) 1 := by
  let g := fun t => -c (scalar.symm t) 0
  obtain ⟨r,pos,h⟩ := Metric.mem_nhds_iff.mp
    ((show Tendsto scalar.symm (𝓝 0) (𝓝 0) from scalar.symm.continuous.tendsto 0).eventually d)
  refine ⟨r,pos,g,?_,by simp [g,z],?_,?_⟩
  · intro t ht
    have mem : t ∈ ball (0:ℂ) r := by simpa using (show t ^ 1 ∈ ball (0:ℂ) r from ht)
    exact (((differentiable_apply 0 : Differentiable ℂ (fun x : Space 1 => x 0)) _).comp _
      ((h mem).comp _ (tuple_diff _))).neg.differentiableWithinAt
  · intro a _ b _ e
    simpa using congrArg Prod.fst e
  · have root (x w : ℂ) : (universal (c (scalar.symm x))).eval w = 0 ↔ w = g x := by
      simp [universal,low,monomial_zero_left,g,eq_neg_iff_add_eq_zero]
    ext ⟨x,w⟩
    simp only [mem_image,mem_setOf_eq,pow_one,Prod.mk.injEq,zeros,root]
    exact ⟨fun ⟨t,ht,e,hg⟩ => e ▸ ⟨ht,hg.symm⟩,fun ⟨hx,e⟩ => ⟨x,hx,rfl,e.symm⟩⟩

end PlaneBranches
open PlaneBranches

/-- Exercise 6.7.5. The parameter disc maps bijectively onto the whole
zero set over a sufficiently small base disc. In particular its image
is a relative neighborhood of the origin in the plane curve. -/
theorem exercise_6_7_5 {k : ℕ} (c : Space 1 → Space k)
    (d : ∀ᶠ x in 𝓝 0, DifferentiableAt ℂ c x) (z : c 0 = 0)
    (irr : Irreducible (X^k + lowPoly c d))
    (germIrr : ¬ definition_6_7_1 (curve fun x => universal (c x)) 0) :
    Parametrized (fun x => universal (c x)) k := by
  have kp : 0 < k := by
    by_contra! h
    have e : k = 0 := by omega
    subst k
    exact irr.not_isUnit (by simp [lowPoly])
  by_cases one : k = 1
  · subst k
    exact linear c d z
  obtain ⟨r,pos,poly,inside,discr⟩ := cylinder c d z irr (by omega)
  let P := fun x => universal (c x)
  haveI : ConnectedSpace (sheet P r) :=
    isConnected_iff_connectedSpace.mp (connected pos kp poly discr germIrr)
  obtain ⟨cov,card,charts⟩ := graphs pos poly inside discr
  have bound : ∃ M : ℝ, ∀ y : sheet P r, projection y ∈ punctured r → ‖heightOf y‖ ≤ M := by
    refine ⟨1,fun y _ => ?_⟩
    simpa [heightOf,dist_zero_right] using (mem_ball.mp y.property.2.2).le
  obtain ⟨g,dg,zero,inj,onto⟩ := Puiseux.parametrize pos cov above card kp charts distinct bound
    (centralLimit pos kp poly)
  exact ⟨r,pos,g,dg,zero,inj,onto.trans (PlaneBranches.image pos kp poly inside)⟩
abbrev IrreduciblePlaneParametrization := @exercise_6_7_5


end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
