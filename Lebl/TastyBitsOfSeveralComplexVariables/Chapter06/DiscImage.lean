import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.BranchProduct
import Mathlib.RingTheory.Polynomial.Resultant.Basic

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Chapter01 Set Filter Function Polynomial Metric
open scoped Topology

namespace Elimination
variable {k n : ℕ} {U : Set (Space n)} {P Q : Space n → ℂ[X]}

lemma coefficients (poly : WeierstrassPolynomial U k P) (i : ℕ) :
    DifferentiableOn ℂ (fun x => (P x).coeff i) U := by
  rcases lt_trichotomy i k with h | e | h
  · exact poly.2.2.2.2 i h
  · apply (differentiableOn_const 1).congr
    intro x hx
    rw [e,← (poly.2.2.1 x hx).2]
    exact (poly.2.2.1 x hx).1
  · apply (differentiableOn_const 0).congr
    intro x hx
    exact coeff_eq_zero_of_natDegree_lt ((poly.2.2.1 x hx).2.trans_lt h)

lemma holomorphic (k : ℕ) (p : ∀ i, DifferentiableOn ℂ (fun x => (P x).coeff i) U)
    (q : ∀ i, DifferentiableOn ℂ (fun x => (Q x).coeff i) U) :
    DifferentiableOn ℂ (fun x => resultant (P x) (Q x) k k) U := by
  have entry (i j : Fin (k+k)) : DifferentiableOn ℂ
      (fun x => sylvester (P x) (Q x) k k i j) U := by
    cases j using Fin.addCases with
    | left j =>
      simp only [sylvester,Matrix.of_apply,Fin.addCases_left]
      split
      · exact q _
      · exact differentiableOn_const _
    | right j =>
      simp only [sylvester,Matrix.of_apply,Fin.addCases_right]
      split
      · exact p _
      · exact differentiableOn_const _
  simp only [resultant,Matrix.det_apply']
  apply DifferentiableOn.fun_sum
  intro σ _
  apply (differentiableOn_const _).mul
  generalize (Finset.univ : Finset (Fin (k+k))) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih =>
    simp only [Finset.prod_insert h]
    exact (entry _ _).mul ih

lemma common {p q : ℂ[X]} (mon : p.Monic) (deg : p.natDegree = k) (small : q.natDegree ≤ k) :
    resultant p q k k = 0 ↔ ∃ t : ℂ, p.eval t = 0 ∧ q.eval t = 0 := by
  have h := resultant_eq_prod_eval p q k small (IsAlgClosed.splits _)
  rw [deg,mon.leadingCoeff,one_pow,one_mul] at h
  rw [h,Multiset.prod_eq_zero_iff,Multiset.mem_map]
  simp only [mem_roots mon.ne_zero,IsRoot]


/-- In a small parameter disc the first equation has finitely many
solutions and the second may be replaced by its Weierstrass remainder.
The product of the remainders at the roots is holomorphic on the base. -/
lemma eliminate {f g : Space n × ℂ → ℂ} {R : ℝ} (rp : 0 < R)
    (df : ∀ᶠ y in 𝓝 0, DifferentiableAt ℂ f y)
    (dg : ∀ᶠ y in 𝓝 0, DifferentiableAt ℂ g y)
    (nonzero : ¬ (fun t => f (0,t)) =ᶠ[𝓝 (0:ℂ)] 0) :
    ∃ (s r : ℝ) (h : Space n → ℂ), 0 < s ∧ 0 < r ∧ r ≤ R ∧
      DifferentiableOn ℂ h (ball 0 s) ∧
      {t ∈ ball (0:ℂ) r | f (0,t) = 0} ⊆ {0} ∧
      ∀ x ∈ ball 0 s, h x = 0 ↔ ∃ t ∈ ball (0:ℂ) r, f (x,t) = 0 ∧ g (x,t) = 0 := by
  have a : AnalyticAt ℂ (fun t => f (0,t)) 0 :=
    Complex.analyticAt_iff_eventually_differentiableAt.mpr
      (((show Tendsto (fun t : ℂ => ((0:Space n),t)) (𝓝 0) (𝓝 0) from
        tendsto_const_nhds.prodMk_nhds tendsto_id).eventually df).mono
          fun _ h => h.comp _ (by fun_prop))
  obtain ⟨k,v,p,d,e⟩ := a.exists_eventuallyEq_pow_smul_nonzero_iff.mpr nonzero
  obtain ⟨b,c,P,u,bp,cp,poly,_,_,prep⟩ :=
    theorem_6_2_3 df (a.analyticOrderAt_eq_natCast.mpr ⟨v,p,d,e⟩)
  obtain ⟨V,w,Q,dom,mem,_,_,deg,diff,division⟩ := theorem_6_2_5 poly dg
  obtain ⟨δ,dp,near⟩ := Metric.mem_nhds_iff.mp (dom.1.mem_nhds mem)
  let r := min R (min c δ)
  have positive : 0 < r := lt_min rp (lt_min cp dp)
  obtain ⟨s,sp,small⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (inter_mem (ball_mem_nhds (0:Space n) bp) (ball_mem_nhds _ dp))
      (p170_l18 poly positive))
  have sub {x} (hx : x ∈ ball (0:Space n) s) : x ∈ ball 0 b := (small hx).1.1
  have both {x t} (hx : x ∈ ball (0:Space n) s) (ht : t ∈ ball (0:ℂ) r) :
      (x,t) ∈ V := by
    apply near
    rw [mem_ball,Prod.dist_eq]
    exact max_lt (small hx).1.2
      (lt_of_lt_of_le (mem_ball.mp ht) ((min_le_right _ _).trans (min_le_right _ _)))
  have root {x t} (hx : x ∈ ball (0:Space n) s) (ht : t ∈ ball (0:ℂ) r) :
      f (x,t) = 0 ↔ (P x).eval t = 0 := by
    obtain ⟨unit,eq⟩ := prep (x,t)
      ⟨sub hx,ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) ht⟩
    rw [eq,mul_eq_zero,or_iff_right unit]
  refine ⟨s,r,fun x => resultant (P x) (Q x) k k,sp,positive,min_le_left _ _,?_,?_,?_⟩
  · apply holomorphic k (fun i => (coefficients poly i).mono (fun _ h => sub h))
    intro i
    exact (diff i).comp (by fun_prop : DifferentiableOn ℂ (fun x : Space n => (x,(0:ℂ))) _)
      fun _ hx => both hx (mem_ball_self positive)
  · rintro t ⟨ht,van⟩
    have h := (root (mem_ball_self sp) ht).mp van
    rw [poly.2.2.2.1,eval_pow,eval_X] at h
    exact eq_zero_of_pow_eq_zero h
  · intro x hx
    obtain ⟨monic,degree⟩ := poly.2.2.1 x (sub hx)
    have less : (Q x).natDegree ≤ k := natDegree_le_of_degree_le (deg x (sub hx)).le
    rw [common monic degree less]
    constructor
    · rintro ⟨t,pz,qz⟩
      have ht := (small hx).2 t ((mem_roots monic.ne_zero).mpr pz)
      refine ⟨t,ht,(root hx ht).mpr pz,?_⟩
      rw [division (x,t) (both hx ht)]
      simp [pz,qz]
    · rintro ⟨t,ht,zero,other⟩
      have pz := (root hx ht).mp zero
      refine ⟨t,pz,?_⟩
      rw [division (x,t) (both hx ht)] at other
      simpa [pz] using other


end Elimination

namespace DiscImage

variable {p : ℂ} {f : ℂ → Space 2} {V : Set ℂ}

lemma coordinate (a : Chapter00.Domain V) (h : DifferentiableOn ℂ f V) (m : p ∈ V)
    (nonconstant : ¬ EqOn f (fun _ => f p) V) :
    ∃ i : Fin 2, ¬ (fun t => f (p+t) i - f p i) =ᶠ[𝓝 (0:ℂ)] 0 := by
  by_contra! all
  apply nonconstant
  have lim : Tendsto (fun z => z-p) (𝓝 p) (𝓝 0) := by
    simpa using! (continuous_id.sub continuous_const : Continuous (fun z => z - p)).tendsto p
  refine (h.analyticOnNhd a.1).eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const a.2.isPreconnected m ?_
  filter_upwards [lim.eventually (eventually_all.mpr all)] with z hz
  exact funext fun i => sub_eq_zero.mp (by simpa [add_comm p] using hz i)

lemma two (i : Fin 2) : ∃ j : Fin 2, i ≠ j ∧ ∀ k, k = i ∨ k = j := by
  fin_cases i
  · exact ⟨1,by decide,by decide⟩
  · exact ⟨0,by decide,by decide⟩

def difference (f : ℂ → Space 2) (p : ℂ) (i : Fin 2) (z : Space 2 × ℂ) :=
  f (p + z.2) i - f p i - z.1 i

lemma analytic (a : IsOpen V) (h : DifferentiableOn ℂ f V) (m : p ∈ V) (i : Fin 2) :
    ∀ᶠ z in 𝓝 0, DifferentiableAt ℂ (difference f p i) z := by
  have lim : Tendsto (fun z : Space 2 × ℂ => p + z.2) (𝓝 0) (𝓝 p) := by
    simpa using! (continuous_const.add continuous_snd :
      Continuous (fun z : Space 2 × ℂ => p + z.2)).tendsto 0
  filter_upwards [lim.eventually (a.eventually_mem m)] with z hz
  have d : DifferentiableAt ℂ (fun y : Space 2 × ℂ => f (p + y.2)) z :=
    (h.differentiableAt (a.mem_nhds hz)).comp z
      (by fun_prop : DifferentiableAt ℂ (fun y : Space 2 × ℂ => p + y.2) z)
  exact ((((differentiable_apply i : Differentiable ℂ (fun x : Space 2 => x i)) _).comp z d).sub_const _).sub
    (by fun_prop : DifferentiableAt ℂ (fun x : Space 2 × ℂ => x.1 i) z)


/-- Use one nonconstant coordinate for preparation. The two equations
in the single parameter then have a simultaneous solution precisely
on the zero locus of the resultant. -/
lemma localImage (a : Chapter00.Domain V) (h : DifferentiableOn ℂ f V) (m : p ∈ V)
    (nonconstant : ¬ EqOn f (fun _ => f p) V) :
    ∃ Δ : Set ℂ, IsOpen Δ ∧ p ∈ Δ ∧ Δ ⊆ V ∧
      ∃ W : Set (Space 2), f p ∈ W ∧ Hypervariety W (f '' Δ) ∧
        LocalDimension (f '' Δ) (f p) 1 := by
  obtain ⟨i,ne⟩ := coordinate a h m nonconstant
  obtain ⟨j,different,both⟩ := two i
  obtain ⟨R,rp,sub⟩ := Metric.mem_nhds_iff.mp (a.1.mem_nhds m)
  obtain ⟨s,r,H,sp,pr,le,d,unique,cut⟩ := Elimination.eliminate rp
    (analytic a.1 h m i) (analytic a.1 h m j) (by simpa [difference] using ne)
  let W := ball (f p) s
  let Δ := ball p r ∩ f ⁻¹' W
  have adm : ball p r ⊆ V := (ball_subset_ball le).trans sub
  have op : IsOpen Δ := (h.continuousOn.mono adm).isOpen_inter_preimage isOpen_ball isOpen_ball
  have center : f p ∈ W := mem_ball_self sp
  have hit : p ∈ Δ := ⟨mem_ball_self pr,center⟩
  have shift (y) (hy : y ∈ W) : y - f p ∈ ball (0:Space 2) s := by
    simpa [mem_ball,dist_eq_norm,W] using hy
  let G := fun y => H (y - f p)
  have dg : DifferentiableOn ℂ G W := d.comp
    (by fun_prop : DifferentiableOn ℂ (fun y => y - f p) W) shift
  have eq : f '' Δ = {y ∈ W | G y = 0} := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      refine ⟨hz.2,(cut _ (shift _ hz.2)).mpr ⟨z-p,?_,?_,?_⟩⟩
      · simpa [mem_ball,dist_eq_norm] using hz.1
      · simp [difference,add_comm p]
      · simp [difference,add_comm p]
    · rintro ⟨hy,zero⟩
      obtain ⟨t,ht,x,yj⟩ := (cut _ (shift _ hy)).mp zero
      have val : f (p+t) = y := by
        funext k
        rcases both k with rfl|rfl
        · simpa [difference,sub_eq_zero] using x
        · simpa [difference,sub_eq_zero] using yj
      exact ⟨p+t,⟨by simpa [mem_ball] using ht,show f (p+t) ∈ W by rwa [val]⟩,val⟩
  have proper : f '' Δ ≠ W := by
    intro full
    let v : Space 2 := fun k => if k = i then 0 else 1
    have lim : Tendsto (fun t : ℂ => f p + t • v) (𝓝 0) (𝓝 (f p)) := by
      simpa using (show Continuous (fun t : ℂ => f p + t • v) by fun_prop).tendsto 0
    obtain ⟨t,ht,nt⟩ := (((lim.eventually (isOpen_ball.eventually_mem center)).filter_mono
      (nhdsWithin_le_nhds (s := {0}ᶜ))).and self_mem_nhdsWithin).exists
    obtain ⟨z,hz,e⟩ := full.symm.subset ht
    have zero : z - p = 0 := by
      apply unique
      exact ⟨by simpa [mem_ball,dist_eq_norm] using hz.1,
        by simp [difference,add_comm p,e,v]⟩
    rw [sub_eq_zero.mp zero] at e
    apply nt
    simpa [v,different.symm] using (congrFun e j).symm
  have mem : f p ∈ f '' Δ := mem_image_of_mem _ hit
  obtain ⟨variety,_,dense,cases⟩ := theorem_6_5_9 ⟨isOpen_ball,isConnected_ball sp⟩ dg
  rw [← eq] at variety dense cases
  have pure : p186_l44 (f '' Δ) 1 :=
    (cases.resolve_left (nonempty_iff_ne_empty.mp ⟨_,mem⟩)).resolve_right proper |>.2
  refine ⟨Δ,op,hit,inter_subset_left.trans adm,W,center,⟨variety,pure⟩,mem,
    closure_mono (fun z hz => pure z hz) (dense mem),?_⟩
  intro k hk
  obtain ⟨z,_,reg⟩ := mem_closure_iff_nhds.mp hk _ univ_mem
  exact chart_dimension_le reg (pure z ⟨k,reg⟩)


end DiscImage

/-- Exercise 6.7.11. Supplied proof by preparation and division in
the parameter. A critical point need not have a local inverse. -/
theorem exercise_6_7_11 {f : ℂ → Space 2} {p : ℂ}
    (h : DifferentiableOn ℂ f (ball 0 1)) (m : p ∈ ball 0 1)
    (nonconstant : ¬ EqOn f (fun _ => f p) (ball 0 1)) :
    ∃ Δ : Set ℂ, IsOpen Δ ∧ p ∈ Δ ∧ Δ ⊆ ball 0 1 ∧
      ∃ W : Set (Space 2), f p ∈ W ∧ Hypervariety W (f '' Δ) ∧
        LocalDimension (f '' Δ) (f p) 1 :=
  DiscImage.localImage ⟨isOpen_ball,isConnected_ball one_pos⟩ h m nonconstant
abbrev AnalyticDiscLocalImage := @exercise_6_7_11


end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
