import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.FiniteProjection

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Chapter01 Set Filter Function Metric Polynomial SheetSelection BranchProduct
open scoped Topology

namespace FiniteProjection

variable {n k : ℕ} {Y : Set (Space (n+1))} {γ : ℂ → Space n}

def OnCurve (Y : Set (Space n)) (γ : ℂ → Space n) :=
  γ 0 = 0 ∧ ∀ᶠ t in 𝓝 0, DifferentiableAt ℂ γ t ∧ γ t ∈ Y

lemma OnCurve.limit {X : Set (Space n)} (h : OnCurve X γ) :
    Tendsto γ (𝓝 0) (𝓝 0) := by simpa [h.1] using h.2.self_of_nhds.1.continuousAt.tendsto

namespace Cylinder

variable (A : Cylinder Y)

def along (A : Cylinder Y) (γ : ℂ → Space n) (z : Plane) :=
  (A.poly (γ (PlaneBranches.scalar z.1))).eval z.2

lemma planeEquation (path : OnCurve A.lower γ) : Represented (A.along γ) := by
  let F := fun z : Space n × ℂ => (A.poly z.1).eval z.2
  let G := fun z : Plane => (γ (PlaneBranches.scalar z.1),z.2)
  have h : Tendsto (fun z : Plane => PlaneBranches.scalar z.1) (𝓝 0) (𝓝 0) :=
    (PlaneBranches.scalar.continuous.comp continuous_fst).tendsto 0
  have lim : Tendsto G (𝓝 0) (𝓝 0) :=
    (path.limit.comp h).prodMk_nhds continuousAt_snd
  have near : A.domain ×ˢ (univ : Set ℂ) ∈ 𝓝 (0:Space n × ℂ) :=
    (A.distinguished.1.prod isOpen_univ).mem_nhds ⟨A.distinguished.2.1,trivial⟩
  have d : ∀ᶠ z in 𝓝 0, DifferentiableAt ℂ (A.along γ) z := by
    filter_upwards [h.eventually path.2,lim.eventually
      (eventually_mem_set.mpr near)] with z hz mem
    have dg : DifferentiableAt ℂ G z :=
      (hz.1.comp z (show DifferentiableAt ℂ (fun p : Plane => PlaneBranches.scalar p.1) z from (PlaneBranches.scalar_diff _).comp z differentiableAt_fst)).prodMk
        differentiableAt_snd
    exact ((weier_diff A.distinguished univ).differentiableAt
      ((A.distinguished.1.prod isOpen_univ).mem_nhds mem)).comp z dg
  apply verticalOrder (k := A.degree) d
  have eq : (fun t => A.along γ (0,t)) = (fun t : ℂ => t ^ A.degree) := by
    funext t
    simp [along,path.1,A.distinguished.2.2.2.1]
  rw [eq]
  change analyticOrderAt ((id : ℂ → ℂ) ^ A.degree) 0 = _
  rw [analyticOrderAt_pow analyticAt_id,analyticOrderAt_id,nsmul_eq_mul,mul_one]

def lifted (γ : ℂ → Space n) (b : Branch) (t : ℂ) :=
  join (γ (t ^ b.degree),b.height t)

lemma lift (a : EquationsAt 0 Y) (path : OnCurve A.lower γ) :
    ∃ b : Branch, OnCurve Y (lifted γ b) := by
  obtain ⟨ι,fin,B,roots⟩ := A.planeEquation path
  have center (b : Branch) : lifted γ b 0 = 0 := by
    simp [lifted,zero_pow b.positive.ne',b.zero,path.1]
  have d (b : Branch) : ∀ᶠ t in 𝓝 0, DifferentiableAt ℂ (lifted γ b) t := by
    have lim : Tendsto (fun t : ℂ => t ^ b.degree) (𝓝 0) (𝓝 0) := by
      simpa [zero_pow b.positive.ne'] using! (continuous_id.pow b.degree).tendsto (0:ℂ)
    filter_upwards [b.hol,lim.eventually path.2] with t ht h
    exact (join_diff _).comp t ((h.1.comp t (differentiableAt_id.pow _)).prodMk ht)
  by_contra none
  have fail (i) : ∀ᶠ t in 𝓝 0, t ≠ 0 → lifted γ (B i) t ∉ Y := by
    apply (dichotomy a (center _) (d _)).resolve_left
    exact fun h => none ⟨B i,center _,(d _).and h⟩
  have tiny := roots.and (eventually_all.mpr fun i => (B i).small (fail i))
  obtain ⟨r,rp,sub⟩ := Metric.mem_nhds_iff.mp tiny
  have lower := A.liftNear (p := fun z => z.2 ∈ ball (0:ℂ) r)
    (continuousAt_snd.preimage_mem_nhds (ball_mem_nhds _ rp))
  have choices : ∀ᶠ t in 𝓝 (0:ℂ), ∃ w ∈ ball (0:ℂ) r,
      join (γ t,w) ∈ Y ∧ (A.poly (γ t)).eval w = 0 := by
    filter_upwards [path.2,path.limit.eventually lower] with t ht h
    obtain ⟨w,y,z,hw⟩ := h ht.2
    exact ⟨w,hw,y,z⟩
  obtain ⟨t,⟨⟨w,hw,y,z⟩,ht⟩,ne⟩ := (((choices.and (eventually_mem_set.mpr
    (ball_mem_nhds 0 rp))).filter_mono (nhdsWithin_le_nhds (s := {0}ᶜ))).and self_mem_nhdsWithin).exists
  let u : Plane := (PlaneBranches.scalar.symm t,w)
  have small : u ∈ ball (0:Plane) r := by
    rw [mem_ball,Prod.dist_eq]
    exact max_lt ((PlaneBranches.scalar_ball _).mp (by simpa [u] using ht)) hw
  obtain ⟨i,x,eq⟩ := (sub small).1.mp (by simpa [along,u] using z)
  have px : x ^ (B i).degree = t := by
    simpa [Branch.chart,u] using congrArg (fun p : Plane => PlaneBranches.scalar p.1) eq
  have ex : (B i).height x = w := congrArg Prod.snd eq
  have nx : x ≠ 0 := fun h => ne (px.symm.trans (by rw [h,zero_pow (B i).positive.ne']))
  exact (sub small).2 i x eq nx (by simpa [lifted,px,ex] using y)
end Cylinder


lemma last_join (x : Space (n+1)) (t : ℂ) :
    join (x,t) (Fin.last (n+1)) = x (Fin.last n) := by
  exact congrFun (base_join x t) (Fin.last n)

/-- Project out one vertical coordinate, construct a curve downstairs
and lift it by applying the plane result to the prepared equation.
Additional equations are imposed on every lifted branch. -/
theorem selectCurve (a : EquationsAt 0 Y) (mem : 0 ∈ Y)
    (acc : ¬ ∀ᶠ z in 𝓝 0, z ∈ Y → z = 0)
    (central : ∀ᶠ z in 𝓝 0, z ∈ Y → z (Fin.last n) = 0 → z = 0) :
    ∃ (k : ℕ) (γ : ℂ → Space (n+1)), 0 < k ∧ OnCurve Y γ ∧
      ∀ᶠ t in 𝓝 0, γ t (Fin.last n) = t ^ k := by
  induction n with
  | zero =>
    have lim : Tendsto PlaneBranches.scalar (𝓝 0) (𝓝 0) :=
      PlaneBranches.scalar.continuous.tendsto 0
    have all := (dichotomy (γ := PlaneBranches.scalar.symm) a rfl
      (Eventually.of_forall PlaneBranches.tuple_diff)).resolve_right (by
        intro none
        apply acc
        filter_upwards [lim.eventually none] with z h
        intro hz
        by_contra ne
        exact h (fun e => ne (PlaneBranches.scalar.injective e)) (by simpa using hz))
    exact ⟨1,PlaneBranches.scalar.symm,one_pos,⟨rfl,(Eventually.of_forall
      PlaneBranches.tuple_diff).and all⟩,Eventually.of_forall fun t => (pow_one t).symm⟩
  | succ n ih =>
    have vl : Tendsto (fun t : ℂ => ((0:Space (n+1)),t)) (𝓝 0) (𝓝 0) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    have iso : ∀ᶠ t in 𝓝 (0:ℂ), join ((0:Space (n+1)),t) ∈ Y → t = 0 := by
      filter_upwards [vl.eventually (join_lim.eventually central)] with t vanish
      intro hit
      exact congrFun (vanish hit (last_join _ _)) 0
    obtain ⟨A⟩ := prepare mem a iso
    have center : ∀ᶠ x in 𝓝 0, x ∈ A.lower → x (Fin.last n) = 0 → x = 0 := by
      filter_upwards [A.liftNear (join_lim.eventually central)] with x hx
      intro hit zero
      obtain ⟨t,inside,_,vanish⟩ := hx hit
      have e := vanish inside ((last_join _ _).trans zero)
      simpa using congrArg base e
    obtain ⟨k,g,kp,path,power⟩ :=
      ih A.baseAnalytic (A.origin mem) (A.notIsolated acc) center
    obtain ⟨b,lift⟩ := A.lift a path
    have lim : Tendsto (fun t : ℂ => t ^ b.degree) (𝓝 0) (𝓝 0) := by
      simpa [zero_pow b.positive.ne'] using! (continuous_id.pow b.degree).tendsto (0:ℂ)
    refine ⟨b.degree * k,_,Nat.mul_pos b.positive kp,lift,?_⟩
    filter_upwards [lim.eventually power] with t ht
    exact (last_join _ _).trans (ht.trans (pow_mul _ _ _).symm)

end FiniteProjection


open FiniteProjection

lemma mapZeros {ℓ n : ℕ} {U : Set (Space n)} {f : Space n → Space ℓ}
    (op : IsOpen U) (d : DifferentiableOn ℂ f U) :
    Subvariety U {z ∈ U | f z = 0} := by
  refine eqns op (fun _ h => h.1) (fun i z => f z i)
    (fun i => (differentiable_apply i : Differentiable ℂ (fun z : Space ℓ => z i)).comp_differentiableOn d) ?_
  intro z hz
  exact (and_iff_right hz).trans (funext_iff)

/-- Theorem 6.7.6 for a one-dimensional germ. Store the distinguished
base coordinate in the last slot so projection removes the first
vertical coordinate. Each plane lift uses the sheet continuation
and removable-singularity argument on pp. 195–196. -/
theorem theorem_6_7_6_local {n ℓ : ℕ} {U : Set (Space (n+1))}
    {f : Space (n+1) → Space ℓ} (op : IsOpen U) (d : DifferentiableOn ℂ f U)
    (dim : LocalDimension {z ∈ U | f z = 0} 0 1)
    (isolated : ∀ᶠ z in 𝓝 0, f z = 0 → z (Fin.last n) = 0 → z = 0) :
    ∃ (k : ℕ) (g : ℂ → Space n), 0 < k ∧ g 0 = 0 ∧
      ∀ᶠ t in 𝓝 0, DifferentiableAt ℂ g t ∧
        (Fin.snoc (g t) (t ^ k) : Space (n+1)) ∈ U ∧
        f (Fin.snoc (g t) (t ^ k)) = 0 := by
  obtain ⟨k,γ,kp,path,power⟩ := selectCurve ((mapZeros op d).2.2 0 dim.1.1)
    dim.1 (nonisolated dim) (isolated.mono fun _ h y => h y.2)
  let g := fun t (i : Fin n) => γ t i.castSucc
  refine ⟨k,g,kp,by funext i; simp [g,path.1],?_⟩
  filter_upwards [path.2,power] with t ht e
  have eq : (Fin.snoc (g t) (t ^ k) : Space (n+1)) = γ t := by
    rw [← e]
    exact Fin.snoc_init_self (γ t)
  rw [eq]
  exact ⟨differentiableAt_pi.mpr fun i => (differentiableAt_pi.mp ht.1) i.castSucc,ht.2⟩
abbrev LocalPuiseuxTheorem := @theorem_6_7_6_local


namespace IsolatedPoint

/-- The line with last coordinate one, together with the origin. -/
def system (z : Space 2) : Space 2 := fun i => (z 1 - 1) * z i

def locus := {z ∈ (univ : Set (Space 2)) | system z = 0}

lemma description (z : Space 2) : z ∈ locus ↔ z = 0 ∨ z 1 = 1 := by
  change (z ∈ univ ∧ system z = 0) ↔ _
  rw [and_iff_right (mem_univ z)]
  constructor
  · intro h
    by_cases eq : z 1 = 1
    · exact .inr eq
    exact .inl (funext fun i => (mul_eq_zero.mp (congrFun h i)).resolve_left
      (sub_ne_zero.mpr eq))
  · rintro (rfl|eq) <;> ext i <;> simp [system, *]

lemma atOrigin : GraphAt locus 0 0 := by
  apply p185_l20 ((description _).mpr (.inl rfl))
  filter_upwards [(continuous_apply (A := fun _ : Fin 2 => ℂ) 1).continuousAt.eventually_ne
    (show (0 : Space 2) 1 ≠ 1 from zero_ne_one)] with z hz
  exact fun h => ((description z).mp h).resolve_right hz

lemma atLine {z : Space 2} (h : z 1 = 1) : GraphAt locus z 1 := by
  let i : Fin 1 ↪ Fin 2 := ⟨fun _ => 0,fun _ _ _ => Subsingleton.elim _ _⟩
  let g := fun x : Space 1 => (![x 0,(1:ℂ)] : Space 2)
  have diff : Differentiable ℂ g := by
    apply differentiable_pi.mpr
    intro j
    fin_cases j
    · exact differentiable_apply 0
    · exact differentiable_const _
  refine ⟨(description z).mpr (.inr h),i,g,Eventually.of_forall fun x =>
    ⟨diff _,(description _).mpr (.inr rfl),?_⟩,?_⟩
  · funext j
    exact congrArg x (Subsingleton.elim 0 j)
  · have ne : z ≠ 0 := fun e => one_ne_zero (h.symm.trans (congrFun e 1))
    filter_upwards [isOpen_ne.mem_nhds ne] with y hy
    intro mem
    have one := ((description y).mp mem).resolve_left hy
    funext j
    fin_cases j
    · rfl
    · exact one.symm

lemma global : GlobalDimension locus 1 := by
  refine ⟨⟨![0,1],atLine rfl⟩,?_⟩
  rintro k ⟨z,chart⟩
  rcases (description z).mp chart.1 with rfl | eq
  · exact (chart_dimension_le chart atOrigin).trans (by decide)
  · exact chart_dimension_le chart (atLine eq)
end IsolatedPoint

open IsolatedPoint in
/-- A global dimension assumption would allow a separate isolated
point at the origin, even for polynomial equations. -/
theorem theorem_6_7_6_counterexample :
    Differentiable ℂ system ∧ Subvariety univ locus ∧ GlobalDimension locus 1 ∧
    (0 : Space 2) ∈ locus ∧ LocalDimension locus 0 0 ∧
    (∀ z : Space 2, system z = 0 → z 1 = 0 → z = 0) ∧
    ¬ ∃ (k : ℕ) (g : ℂ → Space 1), 0 < k ∧ g 0 = 0 ∧
      ∀ᶠ t in 𝓝 (0:ℂ), DifferentiableAt ℂ g t ∧
        system (Fin.snoc (g t) (t ^ k)) = 0 := by
  have d : Differentiable ℂ system := by
    unfold system
    fun_prop
  refine ⟨d,mapZeros isOpen_univ d.differentiableOn,global,atOrigin.1,
    p186_l28 atOrigin,?_,?_⟩
  · intro z h zero
    exact ((description z).mp ⟨trivial,h⟩).resolve_right (by simp [zero])
  · rintro ⟨k,g,kp,_,near⟩
    have small : ∀ᶠ t in 𝓝 (0:ℂ), t ^ k ≠ 1 :=
      (show Continuous (fun t : ℂ => t ^ k) by fun_prop).continuousAt.eventually_ne
        (by simp [zero_pow kp.ne'])
    obtain ⟨t,⟨h,ne⟩,nz⟩ := (((near.and small).filter_mono
      (nhdsWithin_le_nhds (s := {0}ᶜ))).and self_mem_nhdsWithin).exists
    have last : (Fin.snoc (g t) (t ^ k) : Space 2) 1 = t ^ k := Fin.snoc_last _ _
    rcases (description _).mp ⟨trivial,h.2⟩ with eq|eq
    · exact pow_ne_zero k nz (last.symm.trans (congrFun eq 1))
    · exact ne (last.symm.trans eq)
abbrev GlobalDimensionPuiseuxObstruction := @theorem_6_7_6_counterexample


end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
