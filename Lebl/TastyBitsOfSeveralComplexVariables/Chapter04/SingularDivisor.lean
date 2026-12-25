import Lebl.TastyBitsOfSeveralComplexVariables.Chapter04.Divisors
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.Pivot
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.AdaptedCylinder
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.ReducedProduct

/-!
# Singular hypersurfaces and the second Cousin problem

The footnote on p. 155 dispenses with the derivative condition.
Equations cutting out the same set may have different multiplicities,
as z and z² do. Before taking the quotients of §4.6, replace them by
equations which divide every local function vanishing on the set.

This supplied proof uses the Weierstrass preparation and division
theorems of §6.2, the discriminant of §6.3, and the component product
of §6.6. Its division property must hold throughout a neighborhood
because two different neighborhoods have to be compared on overlaps.
-/

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter04
open Chapter01 Chapter06 Chapter06.SheetSelection Filter Set Metric Polynomial
open scoped Topology

namespace SingularDivisor
variable {n k : ℕ} {U B : Set (Space n)} {P : Space n → ℂ[X]}

-- A prepared polynomial with generically simple roots is still reduced
-- at every point of the cylinder, including a multiple root of one fiber.
lemma divide_at (poly : WeierstrassPolynomial U k P)
    (dense : U ⊆ closure B) (simple : ∀ x ∈ B, (P x).roots.Nodup)
    {a : Space n × ℂ} (inside : a.1 ∈ U) {G : Space n × ℂ → ℂ}
    (hol : ∀ᶠ z in 𝓝 a, DifferentiableAt ℂ G z)
    (van : ∀ᶠ z in 𝓝 a, (P z.1).eval z.2 = 0 → G z = 0) :
    ∃ H, (∀ᶠ z in 𝓝 a, DifferentiableAt ℂ H z) ∧
      ∀ᶠ z in 𝓝 a, G z = (P z.1).eval z.2 * H z := by
  obtain ⟨s,r,S,Q,sp,rp,prepared,baseDense,roots,zeros⟩ :=
    Pivot.prepare poly inside dense simple a.2 (one_ne_zero : (1:ℂ) ≠ 0)
  let F (z : Space n × ℂ) := (P z.1).eval z.2
  let T (z : Space n × ℂ) := a + z
  have dT : Differentiable ℂ T := by unfold T; fun_prop
  have shift : Tendsto T (𝓝 0) (𝓝 a) := by simpa [T] using dT.continuous.tendsto 0
  have dF : ∀ᶠ z in 𝓝 a, DifferentiableAt ℂ F z :=
    ((poly.1.prod isOpen_univ).eventually_mem (show a ∈ U ×ˢ univ from ⟨inside,trivial⟩)).mono
      fun _ h => (weier_diff poly univ).differentiableAt ((poly.1.prod isOpen_univ).mem_nhds h)
  have localZero : ∀ᶠ z in 𝓝 (0 : Space n × ℂ), (Q z.1).eval z.2 = 0 → (F ∘ T) z = 0 := by
    filter_upwards [(isOpen_ball.prod isOpen_ball).eventually_mem
      (show (0:Space n × ℂ) ∈ ball 0 s ×ˢ ball 0 r from ⟨mem_ball_self sp,mem_ball_self rp⟩)]
      with z hz
    simpa [F,T,Pivot.normalized] using (zeros z hz).mp
  obtain ⟨v,dv,factor⟩ := ReducedProduct.divide prepared baseDense roots
    ((shift.eventually dF).mono fun z h => h.comp z (dT z)) localZero
  obtain ⟨q,dq,split⟩ := ReducedProduct.divide prepared baseDense roots
    ((shift.eventually hol).mono fun z h => h.comp z (dT z))
    ((localZero.and (shift.eventually van)).mono fun _ h zero => h.2 (h.1 zero))
  -- Both polynomials have the same order in the distinguished
  -- variable. The quotient v is therefore a unit at the center.
  have along : Tendsto (fun t : ℂ => ((0:Space n),t)) (𝓝 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have analytic : AnalyticAt ℂ (fun t => v (0,t)) 0 :=
    Complex.analyticAt_iff_eventually_differentiableAt.mpr ((along.eventually dv).mono fun t h =>
      h.comp t ((differentiableAt_const _).prodMk differentiableAt_id))
  have eq : (fun t => (P a.1).eval (a.2 + 1*t)) =ᶠ[𝓝 0]
      (id : ℂ → ℂ) ^ (P a.1).rootMultiplicity a.2 * (fun t => v (0,t)) := by
    filter_upwards [along.eventually factor] with t ht
    simpa [prepared.2.2.2.1,F,T] using ht
  have order := Pivot.scaled (P a.1) (poly.2.2.1 _ inside).1 (one_ne_zero : (1:ℂ) ≠ 0) a.2 0
  rw [analyticOrderAt_congr eq,analyticOrderAt_mul (analyticAt_id.pow _) analytic,
    analyticOrderAt_pow analyticAt_id,analyticOrderAt_id,nsmul_eq_mul,mul_one,
    mul_zero,add_zero] at order
  have unit : v 0 ≠ 0 := by
    have ord : analyticOrderAt (fun t => v (0,t)) 0 = 0 := by
      exact ENat.add_right_injective_of_ne_top (ENat.coe_ne_top _) (order.trans (add_zero _).symm)
    exact (analyticOrderAt_eq_zero.mp ord).resolve_left (not_not.mpr analytic)
  let S (z : Space n × ℂ) := z - a
  have dS : Differentiable ℂ S := by unfold S; fun_prop
  have back : Tendsto S (𝓝 a) (𝓝 0) := by simpa [S] using dS.continuous.tendsto a
  have near := dv.self_of_nhds.continuousAt.eventually_ne unit
  refine ⟨fun z => q (S z) / v (S z),?_,?_⟩
  · filter_upwards [back.eventually dq,back.eventually dv,back.eventually near] with z hq hv nz
    simp only [div_eq_mul_inv]
    exact (hq.comp z (dS z)).mul ((hv.comp z (dS z)).inv nz)
  filter_upwards [back.eventually factor,back.eventually split,back.eventually near]
    with z hf hg nz
  have recover : T (S z) = z := by simp [T,S]
  change F (T (S z)) = _ at hf
  change G (T (S z)) = _ at hg
  rw [recover] at hf hg
  change G z = F z * _
  rw [hf,hg,mul_assoc,mul_div_cancel₀ _ nz]

/-- The local equation generates the vanishing ideal at each point
of the patch. This is the reduced condition used at singular points. -/
def Generates (W M : Set (Space n)) (f : Space n → ℂ) : Prop :=
  DifferentiableOn ℂ f W ∧ (∀ z ∈ W, f z = 0 ↔ z ∈ M) ∧
  ∀ z ∈ W, ∀ g : Space n → ℂ, (∀ᶠ x in 𝓝 z, DifferentiableAt ℂ g x) →
    (∀ᶠ x in 𝓝 z, x ∈ M → g x = 0) →
    ∃ h, (∀ᶠ x in 𝓝 z, DifferentiableAt ℂ h x) ∧ ∀ᶠ x in 𝓝 z, g x = f x * h x

-- Theorem 6.6.1 describes a germ. Here we use its component product
-- on the full cylinder, with each component included exactly once.
lemma on_cylinder {V X : Set (Space (n+1))} {p : Space (n+1)}
    (analytic : Subvariety V X) (pure : p186_l44 X n) (member : p ∈ X) :
    ∃ W, IsOpen W ∧ p ∈ W ∧ ∃ f, Generates W X f := by
  obtain ⟨A,s,r,m,P,k,Δ,center,da,db,sp,rp,poly,discr,⟨variety,dim⟩,cut⟩ :=
    AdaptedCylinder.prepare analytic pure member
  let D := ball (0:Space n) s
  let E := ball (0:ℂ) r
  have domain : Chapter00.Domain D := ⟨isOpen_ball,isConnected_ball sp⟩
  obtain ⟨l,Q,dist,simple,zeros⟩ := ReducedProduct.reduced domain
    ⟨isOpen_ball,isConnected_ball rp⟩ isBounded_ball poly variety dim cut discr
  let F := fun z : Space n × ℂ => (Q z.1).eval z.2
  have op : IsOpen (D ×ˢ E) := isOpen_ball.prod isOpen_ball
  have eq (z) (hz : z ∈ D ×ˢ E) : F z = 0 ↔ A z ∈ X := by
    let w := (@AdaptedCylinder.split n).symm z
    have same : AdaptedCylinder.split w = z := Equiv.apply_symm_apply _ _
    have tubeMem : w ∈ tube D E := by
      change AdaptedCylinder.split w ∈ D ×ˢ E
      rwa [same]
    have result := zeros w tubeMem
    change F (AdaptedCylinder.split w) = 0 ↔
      w ∈ tube D E ∧ A (AdaptedCylinder.split w) ∈ X at result
    rwa [and_iff_right tubeMem,same] at result
  have centerIn : A.symm p ∈ D ×ˢ E := by
    rw [← center,Equiv.symm_apply_apply]
    exact ⟨mem_ball_self sp,mem_ball_self rp⟩
  refine ⟨A.symm ⁻¹' (D ×ˢ E),op.preimage db.continuous,centerIn,F ∘ A.symm,
    (weier_diff dist E).comp db.differentiableOn (mapsTo_preimage _ _),?_,?_⟩
  · intro z hz
    simpa only [Function.comp_apply,Equiv.apply_symm_apply] using eq _ hz
  intro z hz g dg van
  have forward : Tendsto A (𝓝 (A.symm z)) (𝓝 z) := by
    simpa using da.continuous.tendsto (A.symm z)
  have pullback : ∀ᶠ x in 𝓝 (A.symm z), DifferentiableAt ℂ (g ∘ A) x :=
    (forward.eventually dg).mono fun x h => h.comp x (da x)
  have zero : ∀ᶠ x in 𝓝 (A.symm z), F x = 0 → (g ∘ A) x = 0 := by
    filter_upwards [op.eventually_mem hz,forward.eventually van] with x hx h
    exact fun e => h ((eq _ hx).mp e)
  obtain ⟨H,dH,factor⟩ := divide_at dist
    (p041_l37 domain (of_joint domain.1 discr.1) discr.2.1).2 simple hz.1 pullback zero
  have back := db.continuous.tendsto z
  refine ⟨H ∘ A.symm,(back.eventually dH).mono fun x h => h.comp x (db x),?_⟩
  filter_upwards [back.eventually factor] with x h
  simpa [F] using h

variable {W M : Set (Space n)} {p : Space n} {f g : Space n → ℂ}

lemma restrict {V N : Set (Space n)} (gen : Generates W M f) (op : IsOpen V)
    (sub : V ⊆ W) (same : ∀ z ∈ V, z ∈ M ↔ z ∈ N) : Generates V N f := by
  refine ⟨gen.1.mono sub,fun z h => (gen.2.1 z (sub h)).trans (same z h),?_⟩
  intro z hz g dg van
  apply gen.2.2 z (sub hz) g dg
  filter_upwards [op.eventually_mem hz,van] with x hx e
  exact fun m => e ((same x hx).mp m)

-- Outside M take the unit equation. At a point of M with no
-- neighborhood contained in M, Theorem 6.5.9 gives pure codimension one.
lemma local_equation (op : IsOpen W) (member : p ∈ W) (hol : DifferentiableOn ℂ f W)
    (zeros : ∀ z ∈ W, f z = 0 ↔ z ∈ M) (thin : M ∉ 𝓝 p) :
    ∃ V ⊆ W, IsOpen V ∧ p ∈ V ∧ ∃ r, Generates V M r := by
  by_cases outside : p ∉ M
  · let V := W ∩ f ⁻¹' {0}ᶜ
    have opened : IsOpen V := hol.continuousOn.isOpen_inter_preimage op
      isClosed_singleton.isOpen_compl
    refine ⟨V,inter_subset_left,opened,⟨member,fun e => outside ((zeros p member).mp e)⟩,
      fun _ => 1,differentiableOn_const _,?_,fun z _ g dg _ => ⟨g,dg,Eventually.of_forall
        (fun x => (one_mul _).symm)⟩⟩
    exact fun z hz => iff_of_false one_ne_zero fun h => hz.2 ((zeros z hz.1).mpr h)
  have onM : p ∈ M := not_not.mp outside
  cases n with
  | zero =>
    apply (thin _).elim
    exact mem_of_superset univ_mem fun x _ => Subsingleton.elim p x ▸ onM
  | succ n =>
    obtain ⟨s,sp,sub⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds member)
    let D := ball p s
    let X := {z ∈ D | f z = 0}
    have inside : p ∈ X := ⟨mem_ball_self sp,(zeros p member).mpr onM⟩
    obtain ⟨analytic,_,_,tri⟩ := theorem_6_5_9
      ⟨isOpen_ball,isConnected_ball sp⟩ (hol.mono sub)
    have pure : p186_l44 X n := by
      rcases tri with empty|proper|full
      · exact (Set.nonempty_iff_ne_empty.mp ⟨p,inside⟩ empty).elim
      · exact proper.2
      change X = D at full
      apply (thin _).elim
      apply mem_of_superset (ball_mem_nhds p sp)
      intro x hx
      exact (zeros x (sub hx)).mp (show x ∈ X from full.symm ▸ hx).2
    obtain ⟨V,vo,hv,r,gen⟩ := on_cylinder analytic pure inside
    refine ⟨V ∩ D,inter_subset_right.trans sub,vo.inter isOpen_ball,
      ⟨hv,inside.1⟩,r,restrict gen (vo.inter isOpen_ball) inter_subset_left ?_⟩
    intro z hz
    exact (and_iff_right hz.2).trans (zeros z (sub hz.2))

-- On a connected domain a locally principal zero set either fills
-- the domain or has dense complement, by the identity theorem.
lemma no_interior (domain : Chapter00.Domain U)
    (equations : ∀ p ∈ U, ∃ V, IsOpen V ∧ p ∈ V ∧
      ∃ f : Space n → ℂ, DifferentiableOn ℂ f V ∧ ∀ z ∈ V, f z = 0 ↔ z ∈ M)
    (proper : ¬ U ⊆ M) (p) (hp : p ∈ U) : M ∉ 𝓝 p := by
  intro inside
  apply proper
  apply Subset.trans _ (interior_subset (s := M))
  refine domain.2.isPreconnected.subset_of_closure_inter_subset isOpen_interior
    ⟨p,hp,mem_interior_iff_mem_nhds.mpr inside⟩ ?_
  rintro x ⟨limit,hx⟩
  obtain ⟨V,op,hv,f,df,eq⟩ := equations x hx
  obtain ⟨r,rp,sub⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds hv)
  obtain ⟨y,hy,hm⟩ := mem_closure_iff_nhds.mp limit _ (ball_mem_nhds x rp)
  have vanish : f =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [op.eventually_mem (sub hy),mem_interior_iff_mem_nhds.mp hm] with z hz m
    exact (eq z hz).mpr m
  have all := p025_l23 ⟨isOpen_ball,isConnected_ball rp⟩ (of_joint isOpen_ball (df.mono sub))
    (of_joint isOpen_ball (differentiableOn_const _)) hy vanish
  exact mem_interior_iff_mem_nhds.mpr
    (mem_of_superset (ball_mem_nhds x rp) fun z hz => (eq z (sub hz)).mp (all hz))

lemma cancel (thin : ∀ z ∈ U, M ∉ 𝓝 z) (op : IsOpen W) (sub : W ⊆ U)
    {u v : Space n → ℂ} (du : DifferentiableOn ℂ u W) (dv : DifferentiableOn ℂ v W)
    (off : ∀ z ∈ W, z ∉ M → u z = v z) : EqOn u v W := by
  refine dense_identity op du dv (E := W \ M) ?_ fun z hz => off z hz.1 hz.2.2
  intro z hz
  by_contra miss
  apply thin z (sub hz)
  filter_upwards [op.eventually_mem hz,isClosed_closure.isOpen_compl.eventually_mem miss]
    with x hx outside
  exact Classical.byContradiction fun h => outside (subset_closure ⟨hx,h⟩)

-- Divide locally by the generator and use agreement off the
-- hypersurface to obtain a single holomorphic quotient on the overlap.
lemma quotient (thin : ∀ z ∈ U, M ∉ 𝓝 z) (op : IsOpen W) (sub : W ⊆ U)
    (gen : Generates W M f) (dg : DifferentiableOn ℂ g W)
    (zero : ∀ z ∈ W, z ∈ M → g z = 0) :
    ∃ h, DifferentiableOn ℂ h W ∧ EqOn g (fun z => f z * h z) W := by
  have patch (z : W) : ∃ (V : Set (Space n)) (h : Space n → ℂ),
      IsOpen V ∧ z.val ∈ V ∧ V ⊆ W ∧ DifferentiableOn ℂ h V ∧
      EqOn g (fun x => f x * h x) V := by
    have near := op.eventually_mem z.property
    obtain ⟨h,dh,factor⟩ := gen.2.2 z z.property g
      (near.mono fun x hx => dg.differentiableAt (op.mem_nhds hx))
      (near.mono fun x hx => zero x hx)
    obtain ⟨V,localData,vo,member⟩ := _root_.mem_nhds_iff.mp (near.and (dh.and factor))
    exact ⟨V,h,vo,member,fun _ hz => (localData hz).1,
      fun _ hz => (localData hz).2.1.differentiableWithinAt,fun _ hz => (localData hz).2.2⟩
  choose V h vo member inside dh factor using patch
  obtain ⟨q,eq⟩ := glue V h (by
    intro i j
    apply cancel thin ((vo i).inter (vo j)) (inter_subset_left.trans ((inside i).trans sub))
      ((dh i).mono inter_subset_left) ((dh j).mono inter_subset_right)
    intro z hz outside
    exact mul_left_cancel₀ (fun e => outside ((gen.2.1 z (inside i hz.1)).mp e))
      ((factor i hz.1).symm.trans (factor j hz.2)))
  refine ⟨q,fun z hz => ?_,fun z hz => ?_⟩
  · let i : W := ⟨z,hz⟩
    exact (((dh i).congr (eq i)).differentiableAt
      ((vo i).mem_nhds (member i))).differentiableWithinAt
  let i : W := ⟨z,hz⟩
  dsimp only
  rw [eq i (member i)]
  exact factor i (member i)

-- Away from M these transitions are ordinary quotients. The product
-- identities persist across M and show that the quotients are units.
lemma transitions {ι : Type*} (A : Cover U ι) (thin : ∀ z ∈ U, M ∉ 𝓝 z)
    {r : ι → Space n → ℂ} (gen : ∀ i, Generates (A.W i) M (r i)) :
    ∃ h, definition_4_6_7 A h ∧
      ∀ i j, EqOn (r i) (fun z => r j z * h i j z) (A.W i ∩ A.W j) := by
  have op (i j) := (A.op i).inter (A.op j)
  choose h dh factor using fun i j =>
    quotient thin (op i j) (inter_subset_left.trans (A.sub i))
      (restrict (gen j) (op i j) inter_subset_right (fun _ _ => Iff.rfl))
      ((gen i).1.mono inter_subset_left) (fun z hz => ((gen i).2.1 z hz.1).mpr)
  have ratio (i j z) (hi : z ∈ A.W i) (hj : z ∈ A.W j) (outside : z ∉ M) :
      h i j z = r i z / r j z := by
    refine (eq_div_iff (fun e => outside (((gen j).2.1 z hj).mp e))).mpr ?_
    rw [mul_comm]
    exact (factor i j ⟨hi,hj⟩).symm
  have ne (i z) (hi : z ∈ A.W i) (outside : z ∉ M) : r i z ≠ 0 :=
    fun e => outside (((gen i).2.1 z hi).mp e)
  refine ⟨h,⟨dh,?_,?_⟩,factor⟩
  · intro i j x hi hj
    have inverse : EqOn (fun z => h i j z * h j i z) (fun _ => 1) (A.W i ∩ A.W j) := by
      apply cancel thin (op i j) (inter_subset_left.trans (A.sub i))
        ((dh i j).mul ((dh j i).mono fun _ hz => ⟨hz.2,hz.1⟩)) (differentiableOn_const _)
      intro z hz outside
      simp only [Pi.mul_apply]
      rw [ratio i j z hz.1 hz.2 outside,ratio j i z hz.2 hz.1 outside]
      field_simp [ne i z hz.1 outside,ne j z hz.2 outside]
    have unit : h i j x * h j i x = 1 := inverse ⟨hi,hj⟩
    exact ⟨left_ne_zero_of_mul_eq_one unit,unit⟩
  intro i j k x hi hj hk
  have cycle : EqOn (fun z => h i j z * h j k z * h k i z) (fun _ => 1)
      ((A.W i ∩ A.W j) ∩ A.W k) := by
    apply cancel thin ((op i j).inter (A.op k)) (inter_subset_right.trans (A.sub k))
      ((((dh i j).mono inter_subset_left).mul ((dh j k).mono fun _ h => ⟨h.1.2,h.2⟩)).mul
        ((dh k i).mono fun _ h => ⟨h.2,h.1.1⟩)) (differentiableOn_const _)
    rintro z ⟨⟨a,b⟩,c⟩ outside
    simp only [Pi.mul_apply]
    rw [ratio i j z a b outside,ratio j k z b c outside,ratio k i z c a outside]
    field_simp [ne i z a outside,ne j z b outside,ne k z c outside]
  exact cycle ⟨⟨hi,hj⟩,hk⟩

-- As in Proposition 4.6.8, divide by the units from the Cousin II
-- solution. This preserves the local generators on every patch.
lemma assemble {ι : Type*} (A : Cover U ι) {r : ι → Space n → ℂ}
    (gen : ∀ i, Generates (A.W i) M (r i)) {h : ι → ι → Space n → ℂ}
    (factor : ∀ i j, EqOn (r i) (fun z => r j z * h i j z) (A.W i ∩ A.W j))
    (solve : p154_l32 A h) : ∃ F, Generates U M F := by
  obtain ⟨v,dv,unit,agree⟩ := solve
  obtain ⟨F,eq⟩ := glue A.W (fun i z => r i z / v i z) (by
    intro i j z hz
    dsimp only
    rw [factor i j hz]
    dsimp only
    rw [← agree i j hz]
    field_simp [unit i z hz.1,unit j z hz.2])
  refine ⟨F,?_,?_,?_⟩
  · intro z hz
    obtain ⟨i,hi⟩ := A.hit _ hz
    have df : DifferentiableOn ℂ F (A.W i) := by
      apply DifferentiableOn.congr _ (eq i)
      simp only [div_eq_mul_inv]
      exact (gen i).1.mul ((dv i).inv (unit i))
    exact (df.differentiableAt ((A.op i).mem_nhds hi)).differentiableWithinAt
  · intro z hz
    obtain ⟨i,hi⟩ := A.hit _ hz
    rw [eq i hi,div_eq_zero_iff]
    simp [(gen i).2.1 z hi,unit i z hi]
  intro z hz g dg zero
  obtain ⟨i,hi⟩ := A.hit _ hz
  obtain ⟨q,dq,product⟩ := (gen i).2.2 z hi g dg zero
  refine ⟨fun x => v i x * q x,?_,?_⟩
  · filter_upwards [(A.op i).eventually_mem hi,dq] with x hx d
    exact ((dv i).differentiableAt ((A.op i).mem_nhds hx)).mul d
  filter_upwards [(A.op i).eventually_mem hi,product] with x hx e
  rw [eq i hx,e,← mul_assoc,div_mul_cancel₀ _ (unit i x hx)]

-- One neighborhood per point suffices. Hence solvability on all
-- covers in particular gives the point-indexed solution used below.
lemma global_generator {n : ℕ} {U M : Set (Space n)} (domain : Chapter00.Domain U)
    (solve : ∀ (A : Cover U U) h, definition_4_6_7 A h → p154_l32 A h)
    (equations : ∀ p ∈ U, ∃ V, IsOpen V ∧ p ∈ V ∧
      ∃ f : Space n → ℂ, DifferentiableOn ℂ f V ∧ ∀ z ∈ V, f z = 0 ↔ z ∈ M) :
    ∃ F, Generates U M F := by
  by_cases full : U ⊆ M
  · refine ⟨fun _ => 0,differentiableOn_const _,fun z hz => iff_of_true rfl (full hz),
      fun z hz g _ zero => ⟨fun _ => 0,Eventually.of_forall fun _ => differentiableAt_const _,?_⟩⟩
    filter_upwards [domain.1.eventually_mem hz,zero] with x hx vanish
    rw [vanish (full hx),zero_mul]
  have thin := no_interior domain equations full
  have chart (p : U) : ∃ W ⊆ U, IsOpen W ∧ p.val ∈ W ∧ ∃ r, Generates W M r := by
    obtain ⟨V,op,hp,f,df,eq⟩ := equations p p.property
    obtain ⟨W,_,wo,hw,r,gen⟩ := local_equation op hp df eq (thin p p.property)
    exact ⟨W ∩ U,inter_subset_right,wo.inter domain.1,⟨hw,p.property⟩,r,
      restrict gen (wo.inter domain.1) inter_subset_left (fun _ _ => Iff.rfl)⟩
  choose W sub op center r gen using chart
  let A : Cover U U := ⟨W,op,sub,fun z hz => ⟨⟨z,hz⟩,center ⟨z,hz⟩⟩⟩
  obtain ⟨h,data,factor⟩ := transitions A thin gen
  exact assemble A gen factor (solve A h data)
/-- A generator has nonzero differential at every point where some
local equation has nonzero differential. -/
lemma regular (op : IsOpen U) (gen : Generates U M f) (hp : p ∈ U) (hm : p ∈ M)
    {V : Set (Space n)} (vo : IsOpen V) (hv : p ∈ V) (dg : DifferentiableOn ℂ g V)
    (zero : ∀ z ∈ V, z ∈ M → g z = 0) (nonzero : fderiv ℂ g p ≠ 0) :
    fderiv ℂ f p ≠ 0 := by
  have near := vo.eventually_mem hv
  obtain ⟨h,dh,factor⟩ := gen.2.2 p hp g
    (near.mono fun _ h => dg.differentiableAt (vo.mem_nhds h))
    (near.mono fun z h => zero z h)
  obtain ⟨W,sub,wo,hw⟩ := _root_.mem_nhds_iff.mp
    (((op.inter vo).eventually_mem ⟨hp,hv⟩).and (dh.and factor))
  intro van
  apply nonzero
  exact derivative_product_zero wo (dg.mono fun _ hx => (sub hx).1.2)
    (gen.1.mono fun _ hx => (sub hx).1.1)
    (v := h) (fun _ hx => (sub hx).2.1.differentiableWithinAt)
    (fun _ hx => (sub hx).2.2) hw ((gen.2.1 p hp).mpr hm) (Or.inr van)

end SingularDivisor

open SingularDivisor in
/-- Footnote on p. 155, line 44. Local holomorphic equations suffice
to give a single global equation when Cousin II is solvable. Its
differential is nonzero at each point admitting a regular equation. -/
theorem p155_l44 {n : ℕ} {U M : Set (Space n)} (domain : Chapter00.Domain U)
    (solve : ∀ (A : Cover U U) h, definition_4_6_7 A h → p154_l32 A h)
    (equations : ∀ p ∈ U, ∃ V, IsOpen V ∧ p ∈ V ∧
      ∃ f : Space n → ℂ, DifferentiableOn ℂ f V ∧ ∀ z ∈ V, f z = 0 ↔ z ∈ M) :
    ∃ F : Space n → ℂ, DifferentiableOn ℂ F U ∧ (∀ z ∈ U, F z = 0 ↔ z ∈ M) ∧
      ∀ p ∈ U, p ∈ M → ∀ V, IsOpen V → p ∈ V →
        ∀ g : Space n → ℂ, DifferentiableOn ℂ g V →
          (∀ z ∈ V, z ∈ M → g z = 0) → fderiv ℂ g p ≠ 0 → fderiv ℂ F p ≠ 0 := by
  obtain ⟨F,gen⟩ := global_generator domain solve equations
  exact ⟨F,gen.1,gen.2.1,fun _ hp hm _ op hv _ dg van nonzero =>
    regular domain.1 gen hp hm op hv dg van nonzero⟩
abbrev CousinIIGluesSingularHypersurfaces := @p155_l44

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter04
