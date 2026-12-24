import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.DiscImage

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Chapter01 Set Filter Function Metric Polynomial SheetSelection
open scoped Topology

namespace FiniteProjection

variable {m k n : ℕ} {U : Set (Space n)} {P : Space n → ℂ[X]}
  {Q : Fin m → Space n → ℂ[X]}

def combination (Q : Fin m → ℂ[X]) (a : ℂ) := ∑ i, C (a ^ i.val) * Q i

/-- A finite union of finite exceptional sets cannot exhaust the
scalar parameters. Thus one combination detects all the roots at
which at least one equation fails. -/
lemma simultaneous (p : ℂ[X]) (q : Fin m → ℂ[X]) (mon : p.Monic)
    (deg : p.natDegree = k) (small : ∀ i, (q i).natDegree ≤ k) :
    (∀ a, resultant p (combination q a) k k = 0) ↔
      ∃ t : ℂ, p.eval t = 0 ∧ ∀ i, (q i).eval t = 0 := by
  classical
  have test (a) := Elimination.common mon deg (q := combination q a)
    (natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_le _ _).trans (small i))
  let R := fun t => low (fun i => (q i).eval t)
  have value (a t : ℂ) : (combination q a).eval t = (R t).eval a := by
    simp [combination,R,low,eval_finsetSum,eval_monomial,mul_comm]
  constructor
  · intro all
    have fin : (⋃ t ∈ (p.roots.toFinset : Set ℂ), ((R t).roots.toFinset : Set ℂ)).Finite :=
      (Finset.finite_toSet _).biUnion fun _ _ => Finset.finite_toSet _
    obtain ⟨a,ha⟩ := fin.exists_notMem
    obtain ⟨t,root,van⟩ := (test a).mp (all a)
    have zero : R t = 0 := by
      by_contra ne
      apply ha
      exact mem_iUnion₂.mpr ⟨t,Multiset.mem_toFinset.mpr ((mem_roots mon.ne_zero).mpr root),
        Multiset.mem_toFinset.mpr ((mem_roots ne).mpr ((value a t).symm.trans van))⟩
    have eq := low_injective (zero.trans low_zero.symm)
    exact ⟨t,root,fun i => congrFun eq i⟩
  · rintro ⟨t,root,van⟩ a
    exact (test a).mpr ⟨t,root,by simp [combination,eval_finsetSum,van]⟩

def projected (P : Space n → ℂ[X]) (Q : Fin m → Space n → ℂ[X]) :=
  {x | ∃ t : ℂ, (P x).eval t = 0 ∧ ∀ i, (Q i x).eval t = 0}

lemma analytic (poly : WeierstrassPolynomial U k P)
    (deg : ∀ i, ∀ x ∈ U, (Q i x).natDegree ≤ k)
    (diff : ∀ i j, DifferentiableOn ℂ (fun x => (Q i x).coeff j) U) :
    EquationsAt 0 (projected P Q) := by
  let R := fun a x => combination (fun i => Q i x) a
  let h := fun a x => resultant (P x) (R a x) k k
  refine ⟨U,range h,poly.1,poly.2.1,?_,?_⟩
  · rintro _ ⟨a,rfl⟩
    apply Elimination.holomorphic k (Elimination.coefficients poly)
    intro j
    simp only [R,combination,finsetSum_coeff,coeff_C_mul]
    exact DifferentiableOn.fun_sum fun i _ => (differentiableOn_const _).mul (diff i j)
  intro x hx
  simp only [forall_mem_range]
  exact (simultaneous _ _ (poly.2.2.1 x hx).1 (poly.2.2.1 x hx).2 (fun i => deg i x hx)).symm


def join (y : Space n × ℂ) := AdaptedCylinder.split.symm y

@[simp] lemma base_join (x : Space n) (t : ℂ) : base (join (x,t)) = x :=
  project (fun _ => t) x

@[simp] lemma height_join (x : Space n) (t : ℂ) : join (x,t) 0 = t := rfl

@[simp] lemma join_split (z : Space (n+1)) : join (base z,z 0) = z :=
  AdaptedCylinder.split.symm_apply_apply _

@[simp] lemma join_zero : join ((0:Space n),0) = 0 := by
  simpa only [map_zero,Pi.zero_apply] using join_split (0:Space (n+1))

lemma join_diff : Differentiable ℂ (@join n) := AdaptedCylinder.join_diff

lemma join_lim : Tendsto (@join n) (𝓝 0) (𝓝 0) := by
  have e : @join n 0 = 0 := join_zero
  simpa [e] using join_diff.continuous.tendsto (0:Space n × ℂ)

lemma split_lim : Tendsto (@AdaptedCylinder.split n) (𝓝 0) (𝓝 0) := by
  have e : @AdaptedCylinder.split n 0 = 0 := Prod.ext (map_zero _) rfl
  simpa [e] using AdaptedCylinder.split_diff.continuous.tendsto (0:Space (n+1))

lemma vertical {Y : Set (Space (n+1))} (mbr : 0 ∈ Y)
    (a : EquationsAt 0 Y) (isolated : ∀ᶠ t in 𝓝 (0:ℂ), join ((0:Space n),t) ∈ Y → t = 0) :
    ∃ (m : ℕ) (f : Fin m → Space n × ℂ → ℂ) (i : Fin m),
      (∀ j, ∀ᶠ y in 𝓝 0, DifferentiableAt ℂ (f j) y) ∧
      (∀ᶠ y in 𝓝 0, join y ∈ Y ↔ ∀ j, f j y = 0) ∧
      f i 0 = 0 ∧ ¬ (fun t => f i (0,t)) =ᶠ[𝓝 (0:ℂ)] 0 := by
  obtain ⟨m,⟨A⟩⟩ := present 0 (VanishingIdeal 0 Y)
  let f := fun i => A.f i ∘ join
  have eq : ∀ᶠ y in 𝓝 0, join y ∈ Y ↔ ∀ i, f i y = 0 :=
    (join_lim.eventually (exercise_6_5_2 a A)).mono fun _ h => iff_of_eq h
  have origin : @join n 0 ∈ Y := join_zero.symm ▸ mbr
  suffices ∃ i, ¬ (fun t => f i (0,t)) =ᶠ[𝓝 (0:ℂ)] 0 by
    obtain ⟨i,ne⟩ := this
    exact ⟨m,f,i,fun j => (join_lim.eventually (A.d j)).mono
      fun y d => d.comp _ (join_diff y),eq,eq.self_of_nhds.mp origin i,ne⟩
  by_contra! all
  have lim : Tendsto (fun t : ℂ => ((0:Space n),t)) (𝓝 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have allZero : ∀ᶠ t in 𝓝 (0:ℂ), t = 0 := by
    filter_upwards [isolated,lim.eventually eq,eventually_all.mpr all] with t iso h van
    exact iso (h.mpr van)
  obtain ⟨t,e,ne⟩ := ((allZero.filter_mono
    (nhdsWithin_le_nhds (s := {0}ᶜ))).and self_mem_nhdsWithin).exists
  exact ne e

structure Cylinder (Y : Set (Space (n+1))) where
  count : ℕ
  degree : ℕ
  positive : 0 < degree
  domain : Set (Space n)
  poly : Space n → ℂ[X]
  remainder : Fin count → Space n → ℂ[X]
  distinguished : WeierstrassPolynomial domain degree poly
  baseAnalytic : EquationsAt 0 (projected poly remainder)
  equations : ∀ᶠ z in 𝓝 (0 : Space n × ℂ), join z ∈ Y ↔
    (poly z.1).eval z.2 = 0 ∧ ∀ j, (remainder j z.1).eval z.2 = 0


/-- Prepare one equation and divide each of the finitely many
local defining equations. A single base neighborhood works for
all remainders and hence for all scalar combinations. -/
lemma prepare {Y : Set (Space (n+1))} (mbr : 0 ∈ Y)
    (a : EquationsAt 0 Y) (isolated : ∀ᶠ t in 𝓝 (0:ℂ), join ((0:Space n),t) ∈ Y → t = 0) :
    Nonempty (Cylinder Y) := by
  obtain ⟨m,f,i,d,eq,van,ne⟩ := vertical mbr a isolated
  have lim : Tendsto (fun t : ℂ => ((0:Space n),t)) (𝓝 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hol : AnalyticAt ℂ (fun t => f i (0,t)) 0 :=
    Complex.analyticAt_iff_eventually_differentiableAt.mpr
      ((lim.eventually (d i)).mono fun _ h => h.comp _ (by fun_prop))
  obtain ⟨k,v,p,dv,e⟩ := hol.exists_eventuallyEq_pow_smul_nonzero_iff.mpr ne
  obtain ⟨s,r,P,u,sp,rp,poly,_,_,prep⟩ :=
    theorem_6_2_3 (d i) (hol.analyticOrderAt_eq_natCast.mpr ⟨v,p,dv,e⟩)
  have kp : 0 < k := by
    by_contra! h
    have t : k = 0 := by omega
    obtain ⟨unit,h⟩ := prep 0 ⟨mem_ball_self sp,mem_ball_self rp⟩
    rw [van] at h
    exact unit (by simpa [poly.2.2.2.1,t] using h.symm)
  choose V q Q data using fun j => theorem_6_2_5 poly (d j)
  have near : ∀ᶠ y in 𝓝 (0:Space n × ℂ), ∀ j, y ∈ V j :=
    eventually_all.mpr fun j => (data j).1.1.eventually_mem (data j).2.1
  have horizontal : Tendsto (fun x : Space n => (x,(0:ℂ))) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  obtain ⟨b,bp,small⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (ball_mem_nhds (0:Space n) sp) (horizontal.eventually near))
  have sub : ball (0:Space n) b ⊆ ball 0 s := fun _ hx => (small hx).1
  have restricted : WeierstrassPolynomial (ball 0 b) k P :=
    ⟨isOpen_ball,mem_ball_self bp,fun x hx => poly.2.2.1 x (sub hx),poly.2.2.2.1,
      fun i hi => (poly.2.2.2.2 i hi).mono sub⟩
  refine ⟨⟨m,k,kp,ball 0 b,P,Q,restricted,analytic restricted ?_ ?_,?_⟩⟩
  · intro j x hx
    exact natDegree_le_of_degree_le ((data j).2.2.2.2.1 x (sub hx)).le
  · intro j l
    exact ((data j).2.2.2.2.2.1 l).comp
      (by fun_prop : DifferentiableOn ℂ (fun x : Space n => (x,(0:ℂ))) _)
      fun _ hx => (small hx).2 j
  filter_upwards [eq,near,(isOpen_ball.prod isOpen_ball).mem_nhds
    (show (0:Space n × ℂ) ∈ ball 0 s ×ˢ ball 0 r from ⟨mem_ball_self sp,mem_ball_self rp⟩)]
    with y cut hV hy
  obtain ⟨unit,factor⟩ := prep y hy
  have div (j) := (data j).2.2.2.2.2.2 y (hV j)
  rw [cut]
  constructor
  · intro all
    have root := (mul_eq_zero.mp (factor.symm.trans (all i))).resolve_left unit
    exact ⟨root,fun j => by simpa [root,all j] using (div j).symm⟩
  · rintro ⟨root,all⟩ j
    rw [div,root,all,mul_zero,zero_add]


namespace Cylinder

variable {Y : Set (Space (n+1))} (A : Cylinder Y)

def lower := projected A.poly A.remainder

lemma origin (mem : 0 ∈ Y) : 0 ∈ A.lower :=
  ⟨0,A.equations.self_of_nhds.mp (show @join n 0 ∈ Y from join_zero.symm ▸ mem)⟩

lemma projectNear : ∀ᶠ z in 𝓝 (0:Space (n+1)), z ∈ Y → base z ∈ A.lower := by
  filter_upwards [split_lim.eventually A.equations] with z hz
  intro h
  exact ⟨z 0,hz.mp (by change join (base z,z 0) ∈ Y; rwa [join_split])⟩

lemma small {p : Space n × ℂ → Prop} (h : ∀ᶠ z in 𝓝 0, p z) :
    ∀ᶠ x in 𝓝 0, ∀ t : ℂ, (A.poly x).eval t = 0 → p (x,t) := by
  obtain ⟨s,sp,sub⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [A.distinguished.1.eventually_mem A.distinguished.2.1,
    ball_mem_nhds 0 sp,p170_l18 A.distinguished sp] with x hx d roots
  intro t root
  apply sub
  rw [mem_ball,Prod.dist_eq]
  exact max_lt d (roots _ ((mem_roots (A.distinguished.2.2.1 _ hx).1.ne_zero).mpr root))

lemma liftNear {p : Space n × ℂ → Prop} (h : ∀ᶠ z in 𝓝 0, p z) :
    ∀ᶠ x in 𝓝 0, x ∈ A.lower → ∃ t, join (x,t) ∈ Y ∧ (A.poly x).eval t = 0 ∧ p (x,t) := by
  filter_upwards [A.small (A.equations.and h)] with x hx
  rintro ⟨t,root,all⟩
  exact ⟨t,(hx t root).1.mpr ⟨root,all⟩,root,(hx t root).2⟩

lemma notIsolated (acc : ¬ ∀ᶠ z in 𝓝 0, z ∈ Y → z = 0) :
    ¬ ∀ᶠ x in 𝓝 0, x ∈ A.lower → x = 0 := by
  intro iso
  apply acc
  have lim : Tendsto (@base n) (𝓝 0) (𝓝 0) := by simpa using base.continuous.tendsto (0:Space (n+1))
  filter_upwards [A.projectNear,lim.eventually iso,split_lim.eventually A.equations] with z hz i h
  intro mem
  have e := i (hz mem)
  have root : (A.poly (base z)).eval (z 0) = 0 :=
    (h.mp (by change join (base z,z 0) ∈ Y; rwa [join_split])).1
  rw [e,A.distinguished.2.2.2.1,eval_pow,eval_X] at root
  exact (join_split z).symm.trans (by rw [e,eq_zero_of_pow_eq_zero root,join_zero])

end Cylinder
end FiniteProjection


end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
