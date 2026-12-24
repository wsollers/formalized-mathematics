import Lebl.TastyBitsOfSeveralComplexVariables.Chapter01.Kernels
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.HullExamples
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.Oka
import Mathlib.Analysis.Complex.Convex

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter02
open Chapter01 Set Metric Filter Function Complex
open scoped Topology
variable {n : ℕ} {U K V : Set (Space n)} {f : Space n → ℂ} {x : Space n}

-- Differentiate the auxiliary scalar variable first. Both changes of
-- parameter below are holomorphic: moving the centre and moving the vector.
private lemma parameter_derivative (o : IsOpen U) (df : DifferentiableOn ℂ f U)
    (A : Space n → ℂ → Space n)
    (da : Differentiable ℂ (fun z : Space (n+1) => A (fun i => z i.succ) (z 0)))
    (s : ∀ y ∈ V, A y 0 ∈ U) (k : ℕ) :
    DifferentiableOn ℂ (fun y => iteratedDeriv k (f ∘ A y) 0) V := by
  let P (z : Space (n+1)) := A (fun i => z i.succ) (z 0)
  let B (y : Space n) : Space (n+1) := Fin.cons 0 y
  have db : Differentiable ℂ B := by
    apply differentiable_pi.mpr
    intro i; cases i using Fin.cases <;> simp [B] <;> fun_prop
  have m : MapsTo B V (P ⁻¹' U) := by
    intro y hy; simpa [P,B] using s y hy
  have op : IsOpen (P ⁻¹' U) := o.preimage da.continuous
  have h := df.comp da.differentiableOn (mapsTo_preimage P U)
  have d : definition_1_1_2 (P ⁻¹' U) ((p015_l05 0)^[k] (f ∘ P)) := by
    induction k with
    | zero => exact of_joint op h
    | succ k ih => rw [iterate_succ_apply']; exact partial_holo op ih 0
  refine ((joint op d).comp db.differentiableOn m).congr ?_
  intro y hy
  obtain ⟨r,hr,t⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds (m hy))
  rw [← p013_l21 _ hr] at t
  have e := one_axis (of_joint (box_open _ _) (h.mono t))
    (show B y ∈ definition_1_1_1 (B y) ⟨fun _ => r,fun _ => hr⟩ from
      fun _ => mem_ball_self hr) 0 k
  have eq : slice (f ∘ P) (B y) 0 = f ∘ A y := by
    funext z; simp [slice,P,B,Fin.update_cons_zero]
  rw [eq,show B y 0 = 0 by simp [B]] at e
  exact e.symm

private def distToBoundary (U : Set (Space n)) (z : Space n) :=
  infDist (euclid n z) (euclid n '' frontier U)

private lemma translate_inside (o : IsOpen U) (hx : x ∈ U) {v : Space n}
    (l : ‖euclid n v‖ < distToBoundary U x) : x + v ∈ U := by
  let D := (euclid n) ⁻¹' ball (euclid n x) (distToBoundary U x)
  have c : IsConnected D := (euclid n).toHomeomorph.isConnected_preimage.mpr
    (isConnected_ball ((norm_nonneg _).trans_lt l))
  have s : D ⊆ U := by
    apply c.isPreconnected.subset_of_closure_inter_subset o
      ⟨x,mem_ball_self ((norm_nonneg _).trans_lt l),hx⟩
    rintro z ⟨hz,zd⟩
    by_contra e
    have b : z ∈ frontier U := by rwa [frontier,o.interior_eq,Set.mem_sdiff,and_iff_right hz]
    exact (mem_ball.mp zd).not_ge ((infDist_le_dist_of_mem
      (mem_image_of_mem (euclid n) b)).trans_eq (dist_comm _ _))
  apply s
  simpa [D,mem_ball,dist_eq_norm] using l

section RotatedBoxes

-- Align one coordinate axis with the given displacement. The
-- unitary condition uses the Euclidean norm on the coordinate tuple.
private lemma alignAxis {v : Space n} (nonzero : v ≠ 0) :
    ∃ (T : Space n ≃L[ℂ] Space n) (i : Fin n) (z : Space n),
      (∀ w, ‖euclid n (T w)‖ = ‖euclid n w‖) ∧ T z = v ∧ ∀ j ≠ i, z j = 0 := by
  obtain ⟨i,_⟩ := Function.ne_iff.mp nonzero
  let y := euclid n v
  have hy : y ≠ 0 := fun h => nonzero ((euclid n).injective (h.trans (map_zero _).symm))
  let unit := (‖y‖ : ℂ)⁻¹ • y
  have norm : ‖unit‖ = 1 := norm_smul_inv_norm hy
  let axes := fun _ : Fin n => unit
  have single : Orthonormal ℂ (({i} : Set (Fin n)).restrict axes) :=
    ⟨fun _ => norm,fun _ _ ne => (ne (Subsingleton.elim _ _)).elim⟩
  obtain ⟨B,eq⟩ := single.exists_orthonormalBasis_extension_of_card_eq (by simp)
  let T := (euclid n).trans (B.repr.symm.toContinuousLinearEquiv.trans (euclid n).symm)
  have applyT (w) : euclid n (T w) = B.repr.symm (euclid n w) :=
    (euclid n).apply_symm_apply _
  let z : Space n := (‖y‖ : ℂ) • (euclid n).symm (EuclideanSpace.single i 1)
  refine ⟨T,i,z,fun w => by rw [applyT,LinearIsometryEquiv.norm_map],?_,?_⟩
  · apply (euclid n).injective
    rw [applyT]
    unfold z
    rw [map_smul,(euclid n).apply_symm_apply,map_smul,B.repr_symm_single,eq i (mem_singleton i)]
    exact smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hy)) y
  · intro j ne
    change (‖y‖ : ℂ) * EuclideanSpace.single i (1 : ℂ) j = 0
    simp [ne]

-- Enlarge all coordinate moduli by the same positive amount. Even the
-- closed box stays within the available Euclidean distance.
private lemma thickenCoordinates (z : Space n) {d : ℝ} (small : ‖euclid n z‖ < d) :
    ∃ r : Radius n, z ∈ definition_1_1_1 0 r ∧
      ∀ w ∈ closure (definition_1_1_1 0 r), ‖euclid n w‖ < d := by
  let corner (t : ℝ) : Space n := fun i => ((‖z i‖ + t : ℝ) : ℂ)
  have cont : Continuous (fun t => ‖euclid n (corner t)‖) := by unfold corner; fun_prop
  have atZero : ‖euclid n (corner 0)‖ < d := by
    rw [norm_euclid] at small ⊢
    simpa [p013_l45,corner] using small
  obtain ⟨t,ht,below⟩ := (eventually_mem_nhdsWithin.and
    ((cont.continuousAt.eventually (gt_mem_nhds atZero)).filter_mono
      (nhdsWithin_le_nhds (a := 0) (s := Ioi 0)))).exists
  have positive : 0 < t := ht
  let r : Radius n := ⟨fun i => ‖z i‖ + t,fun i => by positivity⟩
  refine ⟨r,fun i => mem_ball_zero_iff.mpr (lt_add_of_pos_right _ positive),?_⟩
  intro w hw
  rw [closed_box] at hw
  refine lt_of_le_of_lt ?_ (show ‖euclid n (corner t)‖ < d from below)
  rw [norm_euclid,norm_euclid]
  apply Real.sqrt_le_sqrt
  refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ _
  have upper : ‖w i‖ ≤ ‖z i‖ + t := mem_closedBall_zero_iff.mp (hw i)
  simpa only [corner,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (show 0 < ‖z i‖ + t by positivity)] using upper

-- Page 100, Figure 2.17. The hypothesis is the failure of the
-- lower-bound formulation of (ii) at the given hull point.
theorem p100_l12 (o : IsOpen U) (proper : U ≠ univ) (k : p090_l48 K U)
    (hx : x ∈ definition_2_6_1 U K) {d : ℝ}
    (bound : ∀ y ∈ K, d ≤ infDist (euclid n y) (euclid n '' frontier U))
    (closer : infDist (euclid n x) (euclid n '' frontier U) < d) :
    ∃ (T : Space n ≃L[ℂ] Space n) (r : Radius n) (i : Fin n) (z : Space n),
      (∀ w, ‖euclid n (T w)‖ = ‖euclid n w‖) ∧ (∀ j ≠ i, z j = 0) ∧
      z ∈ definition_1_1_1 0 r ∧ x + T z ∈ frontier U ∧
      p090_l48 ((fun p : Space n × Space n => p.1 + T p.2) ''
        (K ×ˢ definition_1_1_1 0 r)) U := by
  obtain ⟨q,hq,_⟩ := exists_mem_frontier_infDist_compl_eq_dist hx.1 proper
  have ne : (euclid n '' frontier U).Nonempty := ⟨_,mem_image_of_mem _ hq⟩
  obtain ⟨_,⟨y,hy,rfl⟩,near⟩ := (infDist_lt_iff ne).mp closer
  have different : y ≠ x := fun e => hy.2 (by rw [o.interior_eq,e]; exact hx.1)
  obtain ⟨T,i,z,unitary,align,axis⟩ := alignAxis (sub_ne_zero.mpr different)
  have close : ‖euclid n z‖ < d := by
    rw [← unitary,align,map_sub,← dist_eq_norm,dist_comm]
    exact near
  obtain ⟨r,hit,within⟩ := thickenCoordinates z close
  refine ⟨T,r,i,z,unitary,axis,hit,by simpa [align] using hy,?_⟩
  let translate (p : Space n × Space n) := p.1 + T p.2
  let C := translate '' (closure K ×ˢ closure (definition_1_1_1 0 r))
  have compact : IsCompact C := (k.1.prod (compact_box _ _)).image (by unfold translate; fun_prop)
  have all : closure K ⊆ {y | d ≤ distToBoundary U y} :=
    closure_minimal bound
      (isClosed_le continuous_const ((continuous_infDist_pt _).comp (euclid n).continuous))
  have fit : C ⊆ U := by
    rintro _ ⟨⟨p,w⟩,⟨hp,hw⟩,rfl⟩
    apply translate_inside o (k.2 hp)
    rw [unitary]
    exact (within w hw).trans_le (all hp)
  have safe : p090_l48 C U := by
    rw [p090_l48,compact.isClosed.closure_eq]
    exact ⟨compact,fit⟩
  exact safe.mono (image_mono (prod_mono subset_closure subset_closure))

abbrev RotatedBoundaryPolydisc := @p100_l12

-- The Cauchy bound is needed only at the center to obtain absolute
-- convergence. The geometric series in the coordinate ratios is its
-- majorant. Chapter 1 then gives holomorphy and normal convergence.
private lemma seriesFromCenter {a : Space n} {r : Radius n} {M : ℝ}
    (bound : ∀ α, ‖p018_l62 α f a‖ ≤ (p018_l82 α : ℝ) * M / ∏ i, r.val i ^ α i) :
    ∃ F, DifferentiableOn ℂ F (definition_1_1_1 a r) ∧
      (∀ z ∈ definition_1_1_1 a r, p019_l57 (p022_l31 f a) a z (F z)) ∧
      ∀ L ⊆ definition_1_1_1 a r, IsCompact L →
        p020_l03 (fun α z => p019_l30 (p022_l31 f a) a z α) L := by
  let F (z) := ∑' α, p019_l30 (p022_l31 f a) a z α
  have sums (z) (hz : z ∈ definition_1_1_1 a r) : p019_l57 (p022_l31 f a) a z (F z) := by
    let q : Space n := fun i => (z i - a i) / (r.val i : ℂ)
    have ratio (i) : ‖q i‖ = ‖z i - a i‖ / r.val i := by
      simp [q,abs_of_pos (r.property i)]
    have inside : q ∈ UnitPolydisc n := p013_l32.mpr fun i => by
      rw [ratio,div_lt_one (r.property i)]
      exact mem_ball_iff_norm.mp (hz i)
    apply Summable.hasSum
    apply Summable.of_norm_bounded ((p020_l05 inside).summable.norm.mul_left M)
    intro α
    have positive : 0 < (p018_l82 α : ℝ) := by
      unfold p018_l82
      exact_mod_cast Finset.prod_pos fun i _ => Nat.factorial_pos _
    rw [p019_l30,p022_l31,norm_mul,norm_mul,norm_inv,Complex.norm_natCast,p018_l40,p018_l40]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (bound α)
      (by positivity)) (by positivity)).trans_eq ?_
    simp only [ratio,Pi.sub_apply,div_pow,Finset.prod_div_distrib]
    simp only [div_eq_mul_inv]
    field_simp
  have hol := exercise_1_2_2 sums
  refine ⟨F,joint (box_open _ _) hol,sums,fun L sub compact => ?_⟩
  rw [p022_l39 sums]
  exact (exercise_1_2_3 (ordinary a r) hol L sub compact).2

-- In rotated coordinates the mixed partial is holomorphic as a
-- function of the center. Compose it with the inverse rotation before
-- applying the defining bound of the original hull.
private lemma transferCauchy (o : IsOpen U) (hx : x ∈ definition_2_6_1 U K)
    (T : Space n ≃L[ℂ] Space n) (r : Radius n)
    (safe : p090_l48 ((fun p : Space n × Space n => p.1 + T p.2) ''
      (K ×ˢ definition_1_1_1 0 r)) U) (df : DifferentiableOn ℂ f U) :
    ∃ M : ℝ, 0 < M ∧ ∀ α, ∀ y ∈ insert x K,
      ‖p018_l62 α (f ∘ T) (T.symm y)‖ ≤ (p018_l82 α : ℝ) * M / ∏ i, r.val i ^ α i := by
  let W := (fun p : Space n × Space n => p.1 + T p.2) '' (K ×ˢ definition_1_1_1 0 r)
  obtain ⟨A,bd⟩ := safe.1.exists_bound_of_continuousOn (df.continuousOn.mono safe.2)
  let M := max A 1
  have op : IsOpen (T ⁻¹' U) := o.preimage T.continuous
  have regular : DifferentiableOn ℂ (f ∘ T) (T ⁻¹' U) :=
    df.comp T.differentiable.differentiableOn (fun _ h => h)
  have fit (y) (hy : y ∈ K) : MapsTo T (closure (definition_1_1_1 (T.symm y) r)) (closure W) := by
    apply MapsTo.closure _ T.continuous
    intro z hz
    have hit : z - T.symm y ∈ definition_1_1_1 0 r := by
      intro i
      rw [Pi.zero_apply,mem_ball_zero_iff]
      exact mem_ball_iff_norm.mp (hz i)
    exact ⟨(y,z - T.symm y),⟨hy,hit⟩,by simp⟩
  refine ⟨M,zero_lt_one.trans_le (le_max_right _ _),fun α => ?_⟩
  have mixed : definition_1_1_2 (T ⁻¹' U) (p018_l62 α (f ∘ T)) := by
    unfold p018_l62
    induction word α with
    | nil => exact of_joint op regular
    | cons i l ih => exact partial_holo op ih i
  have derivative : DifferentiableOn ℂ (p018_l62 α (f ∘ T) ∘ T.symm) U := by
    apply (joint op mixed).comp T.symm.differentiable.differentiableOn
    exact fun _ hy => by simpa using hy
  have estimate (y) (hy : y ∈ K) :
      ‖p018_l62 α (f ∘ T) (T.symm y)‖ ≤ (p018_l82 α : ℝ) * M / ∏ i, r.val i ^ α i := by
    have sub : closure (definition_1_1_1 (T.symm y) r) ⊆ T ⁻¹' U :=
      fun _ hz => safe.2 (fit y hy hz)
    refine proposition_1_2_2_estimate (regular.continuousOn.mono sub)
      (of_joint (box_open _ _) (regular.mono (subset_closure.trans sub))) α ?_
    intro z hz
    have closed : z ∈ closure (definition_1_1_1 (T.symm y) r) := by
      rw [closed_box]
      exact fun i => sphere_subset_closedBall (hz i)
    exact (bd _ (fit y hy closed)).trans (le_max_left _ _)
  rintro y (rfl|hy)
  · exact hx.2 _ derivative _ estimate
  · exact estimate y hy

-- Pages 100–101. The small patch used for agreement depends only
-- on the box and U. The series and its Cauchy constant depend on f.
theorem p100_l41 (o : IsOpen U) (hx : x ∈ definition_2_6_1 U K)
    (T : Space n ≃L[ℂ] Space n) (r : Radius n)
    (safe : p090_l48 ((fun p : Space n × Space n => p.1 + T p.2) ''
      (K ×ˢ definition_1_1_1 0 r)) U) :
    let a := T.symm x
    let D := definition_1_1_1 a r
    ∃ V, x ∈ V ∧ patch U (T.symm ⁻¹' D) V ∧
      ∀ f : Space n → ℂ, DifferentiableOn ℂ f U → ∃ (M : ℝ) (F : Space n → ℂ), 0 < M ∧
        (∀ α, ∀ y ∈ insert x K, ‖p018_l62 α (f ∘ T) (T.symm y)‖ ≤
          (p018_l82 α : ℝ) * M / ∏ i, r.val i ^ α i) ∧
        DifferentiableOn ℂ F D ∧ EqOn (F ∘ T.symm) f V ∧
        (∀ z ∈ D, p019_l57 (p022_l31 (f ∘ T) a) a z (F z)) ∧
        ∀ L ⊆ D, IsCompact L →
          p020_l03 (fun α z => p019_l30 (p022_l31 (f ∘ T) a) a z α) L := by
  intro a D
  have center : a ∈ D := fun i => mem_ball_self (r.property i)
  have op : IsOpen D := box_open _ _
  have convex : Convex ℝ D := by
    rw [show D = univ.pi (fun i => ball (a i) (r.val i)) by
      ext; simp [D,definition_1_1_1]]
    exact convex_pi fun _ _ => convex_ball _ _
  have within : a ∈ T ⁻¹' U := by simpa [a] using hx.1
  obtain ⟨δ,pos,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((op.inter (o.preimage T.continuous)).mem_nhds ⟨center,within⟩)
  let V := T.symm ⁻¹' ball a δ
  have point : x ∈ V := mem_ball_self pos
  have fit : V ⊆ U ∩ T.symm ⁻¹' D := by
    intro y hy
    obtain ⟨left,right⟩ := sub (ball_subset_closedBall (show T.symm y ∈ ball a δ from hy))
    exact ⟨by simpa using right,left⟩
  have result (f : Space n → ℂ) (df : DifferentiableOn ℂ f U) :
      ∃ (M : ℝ) (F : Space n → ℂ), 0 < M ∧
        (∀ α, ∀ y ∈ insert x K, ‖p018_l62 α (f ∘ T) (T.symm y)‖ ≤
          (p018_l82 α : ℝ) * M / ∏ i, r.val i ^ α i) ∧
        DifferentiableOn ℂ F D ∧ EqOn (F ∘ T.symm) f V ∧
        (∀ z ∈ D, p019_l57 (p022_l31 (f ∘ T) a) a z (F z)) ∧
        ∀ L ⊆ D, IsCompact L →
          p020_l03 (fun α z => p019_l30 (p022_l31 (f ∘ T) a) a z α) L := by
    obtain ⟨M,positive,bound⟩ := transferCauchy o hx T r safe df
    obtain ⟨F,hol,sums,normal⟩ := seriesFromCenter (r := r) (a := a) (f := f ∘ T)
      (M := M) (fun α => bound α x (mem_insert _ _))
    refine ⟨M,F,positive,bound,hol,?_,sums,normal⟩
    let ρ : Radius n := ⟨fun _ => δ,fun _ => pos⟩
    have eq : definition_1_1_1 a ρ = ball a δ := p013_l21 _ pos
    have small : closure (definition_1_1_1 a ρ) ⊆ T ⁻¹' U := by
      rw [eq,closure_ball _ pos.ne']
      exact sub.trans inter_subset_right
    have regular : DifferentiableOn ℂ (f ∘ T) (T ⁻¹' U) :=
      df.comp T.differentiable.differentiableOn (fun _ h => h)
    have localSum := (theorem_1_2_1 (regular.continuousOn.mono small)
      (of_joint (box_open _ _) (regular.mono (subset_closure.trans small)))).1
    intro y hy
    have hit : T.symm y ∈ definition_1_1_1 a ρ := by rw [eq]; exact hy
    have agree := (sums (T.symm y) (fit hy).2).unique (localSum _ hit)
    simpa only [Function.comp_apply,T.apply_symm_apply] using agree
  refine ⟨V,point,⟨isOpen_ball.preimage T.symm.continuous,⟨x,point⟩,fit,
    ⟨op.preimage T.symm.continuous,T.symm.toHomeomorph.isConnected_preimage.mpr
      (convex.isConnected ⟨a,center⟩)⟩,?_⟩,result⟩
  intro f df
  obtain ⟨_,F,_,_,hol,agree,_⟩ := result f df
  exact ⟨F ∘ T.symm,hol.comp T.symm.differentiable.differentiableOn (fun _ h => h),agree⟩

abbrev RotatedTaylorContinuation := @p100_l41

end RotatedBoxes

private def directionalTerm (f : Space n → ℂ) (k : ℕ) (y v : Space n) :=
  (k.factorial : ℂ)⁻¹ * iteratedDeriv k (f ∘ line y v) 0

-- A single radius R > 1 works for every displacement in W. At scalar
-- parameter one the coefficient majorant is a geometric series.
private lemma directional_extension (o : IsOpen U) (k : p090_l48 K U)
    (hx : x ∈ definition_2_6_1 U K) {r : ℝ} (hr : 0 < r)
    (b : ∀ y ∈ K, r ≤ distToBoundary U y) {s : ℝ} (hs : 0 < s) (sr : s < r) :
    ∃ V, x ∈ V ∧ patch U ((euclid n) ⁻¹' ball (euclid n x) s) V := by
  let W := (euclid n) ⁻¹' ball (euclid n x) s
  have ow : IsOpen W := isOpen_ball.preimage (euclid n).continuous
  obtain ⟨R,one,large⟩ := exists_between ((one_lt_div hs).mpr sr)
  have pos : 0 < R := zero_lt_one.trans one
  have lt : R*s < r := (lt_div_iff₀ hs).mp large
  let V := interior {z ∈ U ∩ W | MapsTo (line x (z-x)) (closedBall 0 R) U}
  have mem : x ∈ V := by
    apply mem_interior_iff_mem_nhds.mpr
    have c : Continuous (fun p : Space n × ℂ => line x (p.1-x) p.2) := by unfold line; fun_prop
    have t : ∀ᶠ z in 𝓝 x, ∀ w ∈ closedBall (0:ℂ) R, line x (z-x) w ∈ U :=
      (isCompact_closedBall _ _).eventually_forall_of_forall_eventually fun w _ =>
        c.continuousAt.preimage_mem_nhds (o.mem_nhds (by simpa [line] using hx.1))
    filter_upwards [(o.inter ow).mem_nhds (show x ∈ U ∩ W from ⟨hx.1,mem_ball_self hs⟩),t]
      with z hz ht
    exact ⟨hz,fun w hw => ht w hw⟩
  refine ⟨V,mem,isOpen_interior,⟨x,mem⟩,fun _ hz => (interior_subset hz).1,
    ⟨ow,(euclid n).toHomeomorph.isConnected_preimage.mpr (isConnected_ball hs)⟩,?_⟩
  intro f df
  let D := (euclid n) ⁻¹' closedBall (0 : EuclideanSpace ℂ (Fin n)) (R*s)
  let T (p : Space n × Space n) := p.1 + p.2
  have c : IsCompact (T '' (closure K ×ˢ D)) :=
    (k.1.prod ((euclid n).toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall _ _))).image
      (by unfold T; fun_prop)
  have a : closure K ⊆ {z | r ≤ distToBoundary U z} := closure_minimal b
    (isClosed_le continuous_const ((continuous_infDist_pt _).comp (euclid n).continuous))
  have sub : T '' (closure K ×ˢ D) ⊆ U := by
    rintro _ ⟨⟨y,v⟩,⟨hy,hv⟩,rfl⟩
    apply translate_inside o (k.2 hy)
    exact (show ‖euclid n v‖ ≤ R*s by simpa [D] using hv).trans_lt (lt.trans_le (a hy))
  obtain ⟨M,bd⟩ := c.exists_bound_of_continuousOn (df.continuousOn.mono sub)
  let u (i : ℕ) (z : Space n) := directionalTerm f i x (z-x)
  have du (i) : DifferentiableOn ℂ (u i) W := by
    exact (differentiableOn_const _).mul (parameter_derivative o df
      (fun z => line x (z-x)) (by unfold line; fun_prop) (fun z _ => by simpa [line] using hx.1) i)
  have estimate (i : ℕ) (z) (hz : z ∈ W) : ‖u i z‖ ≤ M * (R⁻¹)^i := by
    let v := z-x
    have dv : ‖euclid n v‖ < s := by
      rw [show euclid n v = euclid n z - euclid n x by simp [v],← dist_eq_norm]
      exact hz
    have dc : DifferentiableOn ℂ (fun y => directionalTerm f i y v) U :=
      (differentiableOn_const _).mul (parameter_derivative o df (fun y => line y v)
        (by unfold line; fun_prop) (fun y hy => by simpa [line]) i)
    apply hx.2 _ dc
    intro y hy
    have fit : MapsTo (line y v) (closedBall 0 R) (T '' (closure K ×ˢ D)) := by
      intro t ht
      refine ⟨(y,t • v),⟨subset_closure hy,?_⟩,rfl⟩
      change euclid n (t • v) ∈ closedBall 0 (R*s)
      rw [mem_closedBall,dist_zero_right,map_smul,norm_smul]
      exact mul_le_mul (by simpa using ht) dv.le (norm_nonneg _) pos.le
    have e := df.comp (line_diff y v).differentiableOn (fit.mono_right sub)
    have cf := DiffContOnCl.mk_ball (e.mono ball_subset_closedBall) e.continuousOn
    have l := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le i pos cf
      (fun w hw => bd _ (fit (sphere_subset_closedBall hw)))
    rw [directionalTerm,norm_mul,norm_inv,Complex.norm_natCast,inv_pow,
      inv_mul_le_iff₀ (by positivity : 0 < (i.factorial : ℝ))]
    simpa only [div_eq_mul_inv,mul_assoc] using l
  have conv : TendstoUniformlyOn (fun N z => ∑ i ∈ Finset.range N, u i z)
      (fun z => ∑' i, u i z) atTop W :=
    tendstoUniformlyOn_tsum_nat
      ((summable_geometric_of_lt_one (by positivity : 0 ≤ R⁻¹) (inv_lt_one_of_one_lt₀ one)).mul_left M)
      estimate
  refine ⟨_,joint ow (holo_limit ow conv.tendstoLocallyUniformlyOn fun N =>
    of_joint ow (DifferentiableOn.fun_sum fun i _ => du i)),?_⟩
  intro z hz
  have m : MapsTo (line x (z-x)) (closedBall 0 R) U := (interior_subset hz).2
  have d := df.comp (line_diff x (z-x)).differentiableOn (m.mono_left ball_subset_closedBall)
  simpa [u,directionalTerm,Function.comp_apply,line,add_comm] using
    Complex.taylorSeries_eq_on_ball' (show (1:ℂ) ∈ ball 0 R by simpa using one) d

theorem theorem_2_6_3_i_ii (h : definition_2_1_1 U) (proper : U ≠ univ) : p100_l07 U := by
  intro K k r
  refine ⟨fun b x hx => ?_,fun d y hy => d y ⟨k.subset hy,fun _ _ _ l => l y hy⟩⟩
  by_contra! bad
  obtain ⟨T,R,_,z,_,_,inBox,boundary,safe⟩ := p100_l12 h.1.1 proper k hx b bad
  obtain ⟨V,_,branch,_⟩ := p100_l41 h.1.1 hx T R safe
  apply boundary.2
  rw [h.1.1.interior_eq]
  apply h.2 _ V branch
  change T.symm (x + T z) ∈ definition_1_1_1 (T.symm x) R
  rw [map_add,T.symm_apply_apply]
  intro i
  rw [Pi.add_apply,mem_ball,dist_eq_norm,add_sub_cancel_left]
  exact mem_ball_zero_iff.mp (inBox i)
abbrev HullCannotApproachBoundary := @theorem_2_6_3_i_ii

theorem theorem_2_6_3 (d : Chapter00.p006_l08 U) (proper : U ≠ univ) :
    (definition_2_1_1 U ↔ p100_l07 U) ∧ (p100_l07 U ↔ p098_l96 U) := by
  have a := fun h : definition_2_1_1 U => theorem_2_6_3_i_ii h proper
  have b := theorem_2_6_3_ii_iii d proper
  exact ⟨⟨a,fun h => theorem_2_6_3_iii_i (b h)⟩,
    ⟨b,fun h => a (theorem_2_6_3_iii_i h)⟩⟩
abbrev CartanThullen := @theorem_2_6_3

theorem exercise_2_1_6_b (n : ℕ) :
    ∃ f : Space n → ℂ, DifferentiableOn ℂ f (UnitBall n) ∧
      ∀ W, Chapter00.p006_l08 W → ∀ z ∈ UnitBall n ∩ W, ∀ F, DifferentiableOn ℂ F W →
        F =ᶠ[𝓝 z] f → W ⊆ UnitBall n := by
  apply exercise_2_6_15
  apply exercise_2_6_5 (p039_l08 n).1.1
  rw [unit_eq]
  exact (convex_ball _ _).linear_preimage ((euclid n).toLinearEquiv.toLinearMap.restrictScalars ℝ)
abbrev EveryBallGermBlocked := exercise_2_1_6_b

theorem p101_l90 (h : p032_l27 U V) : definition_2_1_1 U ↔ definition_2_1_1 V := by
  have eq (D : Set (Space n)) (d : Chapter00.p006_l08 D) :
      definition_2_1_1 D ↔ p098_l96 D := by
    by_cases e : D = univ
    · subst D; exact iff_of_true (p100_l03 n).2 (p100_l03 n).1
    · exact (theorem_2_6_3 d e).1.trans (theorem_2_6_3 d e).2
  exact (eq U h.1).trans ((exercise_2_6_8 h).trans (eq V h.2.1).symm)
abbrev BiholomorphicDomainOfHolomorphy := @p101_l90

private lemma disc_hull {g : ℂ → Space n} (d : p034_l04 g)
    (m : MapsTo g (closure Chapter00.UnitDisc) U) {z : ℂ}
    (hz : z ∈ closure Chapter00.UnitDisc) :
    g z ∈ definition_2_6_1 U (g '' frontier Chapter00.UnitDisc) := by
  refine ⟨m hz,fun f df M b => ?_⟩
  have c : DiffContOnCl ℂ (f ∘ g) Chapter00.UnitDisc :=
    ⟨df.comp d.1.1 (m.mono_left subset_closure),df.continuousOn.comp d.2 m⟩
  exact Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball c
    (fun t ht => b _ (mem_image_of_mem _ ht)) hz

-- Compactness is needed only on the limiting rim. At an approximating
-- centre the maximum principle puts the whole analytic disc in its rim hull.
private lemma patchesAtApproximatingDisc {g : ℂ → Space n} {G : ℕ → ℂ → Space n}
    (o : IsOpen U) (d : p034_l04 g) (discs : ∀ i, p034_l04 (G i))
    (inside : ∀ i, MapsTo (G i) (closure Chapter00.UnitDisc) U)
    (rim : MapsTo g (frontier Chapter00.UnitDisc) U)
    (lim : TendstoUniformlyOn G g atTop (closure Chapter00.UnitDisc)) :
    ∃ s > 0, ∀ᶠ i in atTop, ∀ z ∈ closure Chapter00.UnitDisc,
      ∃ V, G i z ∈ V ∧ patch U (ball (g z) s) V := by
  by_cases full : U = univ
  · subst U
    refine ⟨1,one_pos,?_⟩
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp lim 1 one_pos] with i hi
    intro z hz
    have mem : G i z ∈ ball (g z) 1 := mem_ball'.mpr (hi z hz)
    exact ⟨ball (g z) 1,mem,isOpen_ball,⟨_,mem⟩,
      subset_inter (subset_univ _) Subset.rfl,⟨isOpen_ball,isConnected_ball one_pos⟩,
      fun f df => ⟨f,df.mono (subset_univ _),fun _ _ => rfl⟩⟩
  let R := frontier Chapter00.UnitDisc
  have one : (1:ℂ) ∈ R := by simp [R,Chapter00.p009_l21.2]
  have c : IsCompact R := isBounded_ball.isCompact_closure.of_isClosed_subset
    isClosed_frontier frontier_subset_closure
  have k := c.image_of_continuousOn (d.2.mono frontier_subset_closure)
  obtain ⟨q,hq,_⟩ := exists_mem_frontier_infDist_compl_eq_dist (rim one) full
  have ne : (euclid n '' frontier U).Nonempty := ⟨_,mem_image_of_mem _ hq⟩
  have closed := (euclid n).toHomeomorph.isClosedMap _ (isClosed_frontier (s := U))
  have cd : Continuous (distToBoundary U) :=
    (continuous_infDist_pt _).comp (euclid n).continuous
  obtain ⟨w,hw,m⟩ := k.exists_isMinOn ⟨_,mem_image_of_mem _ one⟩ cd.continuousOn
  let r := distToBoundary U w / 2
  have pos : 0 < distToBoundary U w := by
    apply (closed.notMem_iff_infDist_pos ne).mp
    rintro ⟨a,ha,e⟩
    have eq := (euclid n).injective e
    subst a
    exact ha.2 (by rw [o.interior_eq]; exact image_subset_iff.mpr rim hw)
  have hr : 0 < r := half_pos pos
  obtain ⟨δ,hδ,sub⟩ := k.exists_cthickening_subset_open (isOpen_lt continuous_const cd)
    (show g '' R ⊆ {x | r < distToBoundary U x} from
      fun _ hx => (half_lt_self pos).trans_le (m hx))
  obtain ⟨b,hb,small⟩ := Metric.mem_nhds_iff.mp
    ((euclid n).continuous.continuousAt.preimage_mem_nhds
      (isOpen_ball.mem_nhds (show euclid n 0 ∈ ball 0 (r/2) by simpa using half_pos hr)))
  let s := min δ (b/2)
  have hs : 0 < s := lt_min hδ (half_pos hb)
  refine ⟨s,hs,?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp lim s hs] with i hi
  have ci := c.image_of_continuousOn ((discs i).2.mono frontier_subset_closure)
  have ki : p090_l48 (G i '' R) U := by
    rw [p090_l48,ci.isClosed.closure_eq]
    exact ⟨ci,image_subset_iff.mpr ((inside i).mono_left frontier_subset_closure)⟩
  have bound : ∀ y ∈ G i '' R, r ≤ distToBoundary U y := by
    rintro _ ⟨t,ht,rfl⟩
    exact (show r < distToBoundary U (G i t) from sub
      (closedBall_subset_cthickening (mem_image_of_mem _ ht) δ
        (mem_closedBall'.mpr ((hi _ (frontier_subset_closure ht)).le.trans (min_le_left _ _))))).le
  intro z hz
  obtain ⟨V,mem,ov,_,sv,_,ext⟩ := directional_extension o ki
    (disc_hull (discs i) (inside i) hz) hr bound (half_pos hr) (half_lt_self hr)
  have fit : ball (g z) s ⊆ euclid n ⁻¹' ball (euclid n (G i z)) (r/2) := by
    intro y hy
    have l := dist_triangle y (g z) (G i z)
    have a := (mem_ball.mp hy).trans_le (min_le_right δ (b/2))
    have t := (hi z hz).trans_le (min_le_right δ (b/2))
    have u := small (show y - G i z ∈ ball 0 b from mem_ball_zero_iff.mpr
      (by rw [← dist_eq_norm]; linarith))
    simpa only [mem_preimage,mem_ball,map_sub,dist_zero_right,dist_eq_norm,sub_zero] using u
  refine ⟨V ∩ ball (g z) s,⟨mem,mem_ball'.mpr (hi z hz)⟩,
    ov.inter isOpen_ball,⟨G i z,mem,mem_ball'.mpr (hi z hz)⟩,
    fun y hy => ⟨(sv hy.1).1,hy.2⟩,⟨isOpen_ball,isConnected_ball hs⟩,fun f df => ?_⟩
  obtain ⟨F,dF,e⟩ := ext f df
  exact ⟨F,dF.mono fit,e.mono inter_subset_left⟩

theorem theorem_2_1_7 {g : ℂ → Space n} {G : ℕ → ℂ → Space n}
    (o : IsOpen U) (d : p034_l04 g) (discs : ∀ i, p034_l04 (G i))
    (inside : ∀ i, MapsTo (G i) (closure Chapter00.UnitDisc) U)
    (rim : MapsTo g (frontier Chapter00.UnitDisc) U)
    (lim : TendstoUniformlyOn G g atTop (closure Chapter00.UnitDisc)) :
    ∃ s > 0, ∀ p ∈ g '' closure Chapter00.UnitDisc, ∃ V, patch U (ball p s) V := by
  obtain ⟨s,hs,patches⟩ := patchesAtApproximatingDisc o d discs inside rim lim
  obtain ⟨i,branches⟩ := patches.exists
  refine ⟨s,hs,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨V,_,h⟩ := branches z hz
  exact ⟨V,h⟩
abbrev UniformDiscContinuation := @theorem_2_1_7

section RemoteBranches

-- Exercise 2.1.16 uses the open parameter disc. The first coordinate
-- tends to zero also at 1. Off the origin, the ratio of the second
-- to the first recovers 1 − z. The last coordinate separates successive
-- turns of the logarithm as z approaches that boundary point.
def windingDisc (z : ℂ) : Space 3 :=
  ![z * (1-z), z * (1-z) * (1-z), z * (exp (-I * log (1-z)) - 1)]

private lemma windingZero : windingDisc 0 = 0 := by
  funext i
  fin_cases i <;> simp [windingDisc]

private lemma windingRegular : definition_1_4_5 windingDisc := by
  have half : (1/2 : ℂ) ∈ Chapter00.UnitDisc := by
    rw [Chapter00.p009_l21.1]
    norm_num
  refine ⟨differentiableOn_pi.mpr ?_,0,mem_ball_self one_pos,_,half,?_⟩
  · have inSlit (z : ℂ) (hz : z ∈ Chapter00.UnitDisc) : 1-z ∈ slitPlane := by
      have norm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      exact Or.inl (by rw [sub_re,one_re]; exact sub_pos.mpr ((re_le_norm z).trans_lt norm))
    have hol : DifferentiableOn ℂ (fun z => log (1-z)) Chapter00.UnitDisc :=
      (differentiableOn_const (1:ℂ) |>.sub differentiableOn_id).clog inSlit
    intro i
    fin_cases i
    · change DifferentiableOn ℂ (fun z : ℂ => z * (1-z)) _
      fun_prop
    · change DifferentiableOn ℂ (fun z : ℂ => z * (1-z) * (1-z)) _
      fun_prop
    · exact differentiableOn_id.mul (((differentiableOn_const (-I)).mul hol).cexp.sub
        (differentiableOn_const 1))
  · intro eq
    have h := congrFun eq 0
    norm_num [windingDisc] at h

-- The two circles between consecutive positive real exponentials
-- cannot meet a sufficiently small polydisc.
private lemma windingBarrier {z : ℂ} (near : ‖1-z‖ < 1/2)
    (phase : Real.cos (-Real.log ‖1-z‖) = -1) :
    1/2 < ‖windingDisc z 2‖ := by
  have large : 1/2 < ‖z‖ := by
    have triangle := norm_sub_norm_le (1 : ℂ) z
    rw [norm_one] at triangle
    linarith
  have far : 1 ≤ ‖exp (-I * log (1-z)) - 1‖ := by
    refine le_trans ?_ (abs_re_le_norm _)
    rw [sub_re,one_re,exp_re,neg_mul,neg_im,I_mul_im,log_re,phase,mul_neg_one]
    exact (le_abs.mpr (.inr (by linarith [Real.exp_pos (-(I * log (1-z))).re])))
  change 1/2 < ‖z * (exp (-I * log (1-z)) - 1)‖
  rw [norm_mul]
  exact large.trans_le (le_mul_of_one_le_right (norm_nonneg _) far)

private lemma windingRadii {ε : ℝ} (he : 0 < ε) :
    ∃ a b c : ℝ, 0 < a ∧ a < b ∧ b < c ∧ c < 1/2 ∧ b < ε ∧
      Real.cos (-Real.log a) = -1 ∧ Real.cos (-Real.log c) = -1 ∧
      exp (-I * log (b : ℂ)) = 1 := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((Real.pi - Real.log (min ε (1/2))) / (2 * Real.pi))
  let t := n * (2 * Real.pi)
  have small : Real.exp (-(t - Real.pi)) < min ε (1/2) := by
    rw [← Real.lt_log_iff_exp_lt (lt_min he (by norm_num))]
    have h := (div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hn
    unfold t
    linarith
  have lt : Real.exp (-t) < Real.exp (-(t - Real.pi)) := by
    rw [Real.exp_lt_exp]
    linarith [Real.pi_pos]
  refine ⟨Real.exp (-(t + Real.pi)),Real.exp (-t),Real.exp (-(t - Real.pi)),Real.exp_pos _,
    Real.exp_lt_exp.mpr (by linarith [Real.pi_pos]),lt,(lt_min_iff.mp small).2,
    lt.trans (lt_min_iff.mp small).1,?_,?_,?_⟩
  · rw [Real.log_exp,neg_neg]
    exact Real.cos_nat_mul_two_pi_add_pi n
  · rw [Real.log_exp,neg_neg]
    exact Real.cos_nat_mul_two_pi_sub_pi n
  · rw [← Complex.ofReal_log (Real.exp_pos _).le,Real.log_exp]
    have angle : -I * ((-t : ℝ) : ℂ) = n * (2 * (Real.pi : ℂ) * I) := by
      unfold t
      push_cast
      ring
    rw [angle,Complex.exp_nat_mul_two_pi_mul_I]

-- Separate the part with a < ‖1 − z‖ < c by a continuous function
-- on the image. The first entry of the maximum keeps the origin on
-- the other side, without dividing by a vanishing coordinate.
private def branchTest (a c : ℝ) (q : Space 3) :=
  max (a/4 - ‖q 0‖) (max (a * ‖q 0‖ - ‖q 1‖) (‖q 1‖ - c * ‖q 0‖))

private lemma noTestZero {a c ε : ℝ} (ha : 0 < a) (hc : c < 1/2)
    (lower : Real.cos (-Real.log a) = -1) (upper : Real.cos (-Real.log c) = -1)
    (he : ε < 1/2) (q : Space 3) (hq : q ∈ ball 0 ε ∩ windingDisc '' Chapter00.UnitDisc) :
    branchTest a c q ≠ 0 := by
  rintro value
  obtain ⟨near,z,_,rfl⟩ := hq
  let x := ‖windingDisc z 0‖
  let t := ‖1-z‖
  have second : ‖windingDisc z 1‖ = x * t := norm_mul _ _
  change max (a/4 - x) (max (a*x - ‖windingDisc z 1‖) (‖windingDisc z 1‖ - c*x)) = 0 at value
  rw [second] at value
  obtain ⟨bound,lo,hi⟩ := (max_le_iff.mp value.le).imp_right max_le_iff.mp
  have pos : 0 < x := by linarith
  have left : a ≤ t := le_of_mul_le_mul_right (by linarith : a*x ≤ t*x) pos
  have right : t ≤ c := le_of_mul_le_mul_right (by linarith : t*x ≤ c*x) pos
  have nearOne : ‖1-z‖ < 1/2 := right.trans_lt hc
  have phase : Real.cos (-Real.log t) ≠ -1 := by
    intro angle
    exact (windingBarrier nearOne angle).not_ge
      ((norm_le_pi_norm (windingDisc z) 2).trans ((mem_ball_zero_iff.mp near).trans he).le)
  have strictLeft := left.lt_of_ne (fun h => phase (h ▸ lower))
  have strictRight := right.lt_of_ne (fun h => phase (h.symm ▸ upper))
  have first : a/4 < x := by
    have large : 1/2 < ‖z‖ := by
      have triangle := norm_sub_norm_le (1 : ℂ) z
      rw [norm_one] at triangle
      linarith
    change a/4 < ‖z * (1-z)‖
    rw [norm_mul]
    exact lt_trans (by linarith : a/4 < 1/2*a)
      (mul_lt_mul_of_pos_right large ha |>.trans_le (mul_le_mul_of_nonneg_left left (norm_nonneg _)))
  apply value.not_lt
  rw [max_lt_iff,max_lt_iff]
  exact ⟨sub_neg.mpr first,sub_neg.mpr (by rw [mul_comm x t]; exact mul_lt_mul_of_pos_right strictLeft pos),
    sub_neg.mpr (by rw [mul_comm x t]; exact mul_lt_mul_of_pos_right strictRight pos)⟩

theorem exercise_2_1_16_counterexample :
    definition_1_4_5 windingDisc ∧ 0 ∈ windingDisc '' Chapter00.UnitDisc ∧
    ∀ ε : ℝ, 0 < ε → ε < 1/2 →
      ¬ IsConnected (ball (0 : Space 3) ε ∩ windingDisc '' Chapter00.UnitDisc) := by
  have origin : (0 : Space 3) ∈ windingDisc '' Chapter00.UnitDisc :=
    ⟨0,mem_ball_self one_pos,windingZero⟩
  refine ⟨windingRegular,origin,fun ε he small connected => ?_⟩
  obtain ⟨a,b,c,ha,ab,bc,hc,be,lower,upper,phase⟩ := windingRadii he
  let z := 1 - (b : ℂ)
  have hb := ha.trans ab
  have b1 : b < 1/2 := bc.trans hc
  have norm : ‖z‖ = 1-b := by
    rw [show z = ((1-b : ℝ) : ℂ) by simp [z],Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (by linarith)]
  have inDisc : z ∈ Chapter00.UnitDisc := mem_ball_zero_iff.mpr (by linarith)
  have offset : 1 - z = (b : ℂ) := by simp [z]
  have length : ‖1-z‖ = b := by rw [offset,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb]
  have first : ‖windingDisc z 0‖ = (1-b)*b := by
    change ‖z * (1-z)‖ = _
    rw [norm_mul,norm,length]
  have second : ‖windingDisc z 1‖ = (1-b)*b*b := by
    change ‖z * (1-z) * (1-z)‖ = _
    rw [norm_mul,norm_mul,norm,length]
  have inside : windingDisc z ∈ ball (0 : Space 3) ε := by
    rw [mem_ball_zero_iff,pi_norm_lt_iff he]
    have x : (1-b)*b < b := by nlinarith
    intro i
    fin_cases i
    · exact first.trans_lt (x.trans be)
    · exact second.trans_lt ((mul_lt_mul_of_pos_right x hb).trans (by nlinarith))
    · change ‖z * (exp (-I * log (1-z)) - 1)‖ < ε
      simpa only [offset,phase,sub_self,mul_zero,norm_zero] using he
  have test : Continuous (branchTest a c) := by unfold branchTest; fun_prop
  have positive : 0 < branchTest a c 0 := by
    unfold branchTest
    exact lt_max_of_lt_left (by simp; positivity)
  have negative : branchTest a c (windingDisc z) < 0 := by
    unfold branchTest
    rw [first,second,max_lt_iff,max_lt_iff]
    have pos : 0 < (1-b)*b := mul_pos (by linarith) hb
    exact ⟨by nlinarith,sub_neg.mpr (by rw [mul_comm a]; exact mul_lt_mul_of_pos_left ab pos),
      sub_neg.mpr (by rw [mul_comm c]; exact mul_lt_mul_of_pos_left bc pos)⟩
  obtain ⟨q,hq,eq⟩ := connected.isPreconnected.intermediate_value
    ⟨inside,⟨z,inDisc,rfl⟩⟩ ⟨mem_ball_self he,origin⟩ test.continuousOn
    (show (0 : ℝ) ∈ Icc _ _ from ⟨negative.le,positive.le⟩)
  exact noTestZero ha hc lower upper small q hq eq

abbrev DisconnectedOpenDiscImage := exercise_2_1_16_counterexample

end RemoteBranches

section EmbeddedDisc
local notation "D" => (closure Chapter00.UnitDisc)
local notation "Rim" => frontier Chapter00.UnitDisc
variable {g h : ℂ → Space n}

-- If two image points are close, so are their parameters. Compactness
-- and injectivity separate the pairs a fixed distance apart.
private lemma closeParameters (d : p034_l04 g) (one : InjOn g D) {δ : ℝ} (hd : 0 < δ) :
    ∃ ε > 0, ∀ z ∈ D, ∀ w ∈ D, dist (g z) (g w) < ε → dist z w < δ := by
  let S := (D ×ˢ D) ∩ {p : ℂ × ℂ | δ ≤ dist p.1 p.2}
  have compact : IsCompact D := isBounded_ball.isCompact_closure
  have pairs : IsCompact S := (compact.prod compact).inter_right
    (isClosed_le continuous_const (continuous_fst.dist continuous_snd))
  let separation (p : ℂ × ℂ) := dist (g p.1) (g p.2)
  by_cases ne : S.Nonempty
  · have fst : ContinuousOn (g ∘ Prod.fst) S :=
      d.2.comp continuous_fst.continuousOn fun _ h => h.1.1
    have snd : ContinuousOn (g ∘ Prod.snd) S :=
      d.2.comp continuous_snd.continuousOn fun _ h => h.1.2
    have cont : ContinuousOn separation S := continuous_dist.comp_continuousOn (fst.prodMk snd)
    obtain ⟨p,hp,least⟩ := pairs.exists_isMinOn ne cont
    have pos : 0 < separation p := by
      apply dist_pos.mpr
      intro eq
      have far : δ ≤ dist p.1 p.2 := hp.2
      rw [one hp.1.1 hp.1.2 eq,dist_self] at far
      exact hd.not_ge far
    exact ⟨_,pos,fun z hz w hw close =>
      lt_of_not_ge fun far => close.not_ge (least (show (z,w) ∈ S from ⟨⟨hz,hw⟩,far⟩))⟩
  exact ⟨1,one_pos,fun z hz w hw _ => lt_of_not_ge fun far => ne ⟨(z,w),⟨hz,hw⟩,far⟩⟩

-- Continue agreement with f along the image of a short parameter
-- segment in the same approximating disc.
private lemma moveAgreement {F : Space n → ℂ} (o : IsOpen U) (df : DifferentiableOn ℂ f U)
    (oh : ContinuousOn h D) (inside : MapsTo h D U) (openV : IsOpen V)
    (branch : DifferentiableOn ℂ F V) {z w : ℂ} (hz : z ∈ D) (hw : w ∈ D)
    (path : MapsTo h (segment ℝ z w) V) (start : F =ᶠ[𝓝 (h z)] f) :
    F =ᶠ[𝓝 (h w)] f := by
  let C := connectedComponentIn (U ∩ V) (h z)
  have fit : C ⊆ U ∩ V := connectedComponentIn_subset _ _
  have op : IsOpen C := (o.inter openV).connectedComponentIn
  have seg : segment ℝ z w ⊆ D := (convex_ball (0 : ℂ) 1).closure.segment_subset hz hw
  have connected := (convex_segment z w).isPreconnected.image h (oh.mono seg)
  have incl : h '' segment ℝ z w ⊆ U ∩ V :=
    image_subset_iff.mpr fun t ht => ⟨inside (seg ht),path ht⟩
  have both : h '' segment ℝ z w ⊆ C :=
    connected.subset_connectedComponentIn (mem_image_of_mem h (left_mem_segment ℝ z w)) incl
  have beginAt : h z ∈ C := both (mem_image_of_mem h (left_mem_segment ℝ z w))
  have endAt : h w ∈ C := both (mem_image_of_mem h (right_mem_segment ℝ z w))
  have agreement := p025_l23 ⟨op,⟨⟨_,beginAt⟩,isPreconnected_connectedComponentIn⟩⟩
    (of_joint op (branch.mono (fit.trans inter_subset_right)))
    (of_joint op (df.mono (fit.trans inter_subset_left))) beginAt start
  exact agreement.eventuallyEq_of_mem (op.mem_nhds endAt)

-- Pairwise agreement suffices to select a single holomorphic
-- representative on the union. The neighborhoods are fixed in advance.
private lemma glueDiscBalls {ι : Type} {B : ι → Set (Space n)}
    (op : ∀ i, IsOpen (B i)) (F : ι → Space n → ℂ)
    (df : ∀ i, DifferentiableOn ℂ (F i) (B i))
    (agree : ∀ i j, EqOn (F i) (F j) (B i ∩ B j)) :
    ∃ H, DifferentiableOn ℂ H (⋃ i, B i) ∧ ∀ i, EqOn H (F i) (B i) := by
  classical
  let H (x : Space n) := if h : ∃ i, x ∈ B i then F h.choose x else 0
  have restrict (i) : EqOn H (F i) (B i) := by
    intro x hx
    have use : ∃ j, x ∈ B j := ⟨i,hx⟩
    rw [show H x = F use.choose x from dif_pos use]
    exact agree _ _ ⟨use.choose_spec,hx⟩
  refine ⟨H,fun x hx => ?_,restrict⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  have near := (op i).mem_nhds hi
  exact ((df i |>.differentiableAt near).congr_of_eventuallyEq
    ((restrict i).eventuallyEq_of_mem near)).differentiableWithinAt

-- Exercise 2.1.17. Use balls of radius s for the local extensions,
-- then shrink to a common radius r before comparing overlaps.
theorem exercise_2_1_17 {G : ℕ → ℂ → Space n}
    (o : IsOpen U) (d : p034_l04 g) (discs : ∀ i, p034_l04 (G i))
    (inside : ∀ i, MapsTo (G i) D U) (rim : MapsTo g Rim U)
    (lim : TendstoUniformlyOn G g atTop D) (one : InjOn g D) :
    ∃ W V, IsOpen W ∧ g '' D ⊆ W ∧ IsOpen V ∧ g '' Rim ⊆ V ∧ V ⊆ U ∩ W ∧
      ∀ f : Space n → ℂ, DifferentiableOn ℂ f U →
        ∃ H, DifferentiableOn ℂ H W ∧ EqOn H f V := by
  obtain ⟨s,hs,patches⟩ := patchesAtApproximatingDisc o d discs inside rim lim
  have compact : IsCompact D := isBounded_ball.isCompact_closure
  have compactRim : IsCompact Rim :=
    compact.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have imageRim := compactRim.image_of_continuousOn (d.2.mono frontier_subset_closure)
  obtain ⟨b,hb,thick⟩ := imageRim.exists_cthickening_subset_open o (image_subset_iff.mpr rim)
  obtain ⟨δ,hd,small⟩ := Metric.uniformContinuousOn_iff.mp
    (compact.uniformContinuousOn_of_continuous d.2) (s/2) (half_pos hs)
  obtain ⟨ε,he,close⟩ := closeParameters d one hd
  let r := min b (min (s/2) (ε/2))
  have hr : 0 < r := lt_min hb (lt_min (half_pos hs) (half_pos he))
  have rb : r ≤ b := min_le_left _ _
  have rs : r ≤ s/2 := (min_le_right _ _).trans (min_le_left _ _)
  have re : r ≤ ε/2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨i,branches,approx⟩ := (patches.and (Metric.tendstoUniformlyOn_iff.mp lim r hr)).exists
  let B (z : ℂ) := ball (g z) r
  have fit (z) : B z ⊆ ball (g z) s := ball_subset_ball (rs.trans (half_lt_self hs).le)
  have covers (z) (hz : z ∈ D) : G i z ∈ B z := mem_ball'.mpr (approx z hz)
  have safe (z) (hz : z ∈ Rim) : B z ⊆ U :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall rb)).trans
      ((closedBall_subset_cthickening (mem_image_of_mem g hz) b).trans thick)
  let W := ⋃ z : D, B z
  let V := ⋃ z : Rim, B z
  refine ⟨W,V,isOpen_iUnion (fun _ => isOpen_ball),?_,
    isOpen_iUnion (fun _ => isOpen_ball),?_,?_,fun f df => ?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact mem_iUnion.mpr ⟨⟨z,hz⟩,mem_ball_self hr⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact mem_iUnion.mpr ⟨⟨z,hz⟩,mem_ball_self hr⟩
  · intro x hx
    obtain ⟨z,hz⟩ := mem_iUnion.mp hx
    exact ⟨safe z z.property hz,mem_iUnion.mpr ⟨⟨z,frontier_subset_closure z.property⟩,hz⟩⟩
  have localBranch (z : D) : ∃ F, DifferentiableOn ℂ F (ball (g z) s) ∧ F =ᶠ[𝓝 (G i z)] f := by
    obtain ⟨A,point,op,_,_,_,ext⟩ := branches z z.property
    obtain ⟨F,dF,eq⟩ := ext f df
    exact ⟨F,dF,eq.eventuallyEq_of_mem (op.mem_nhds point)⟩
  choose F dF agree using localBranch
  have overlap (z w : D) : EqOn (F z) (F w) (B z ∩ B w) := by
    intro x hx
    have near : dist (w : ℂ) z < δ := by
      apply close w w.property z z.property
      have left := mem_ball'.mp hx.2
      have right := mem_ball.mp hx.1
      linarith [dist_triangle (g w) x (g z)]
    have path : MapsTo (G i) (segment ℝ (z : ℂ) w) (ball (g z) s) := by
      intro t ht
      have td := (convex_ball (0 : ℂ) 1).closure.segment_subset z.property w.property ht
      have tz := (convex_ball (z : ℂ) δ).segment_subset (mem_ball_self hd) (mem_ball.mpr near) ht
      have diff := small z z.property t td (mem_ball'.mp tz)
      apply mem_ball'.mpr
      linarith [dist_triangle (g z) (g t) (G i t),approx t td]
    have move := moveAgreement o df (discs i).2 (inside i) isOpen_ball (dF z)
      z.property w.property path (agree z)
    let I := ball (g z) s ∩ ball (g w) s
    have op : IsOpen I := isOpen_ball.inter isOpen_ball
    have hit : G i w ∈ I := ⟨path (right_mem_segment ℝ _ _),fit w (covers w w.property)⟩
    have domain : Chapter00.p006_l08 I :=
      ⟨op,((convex_ball _ _).inter (convex_ball _ _)).isConnected ⟨_,hit⟩⟩
    exact p025_l23 domain (of_joint op ((dF z).mono inter_subset_left))
      (of_joint op ((dF w).mono inter_subset_right)) hit (move.trans (agree w).symm)
      ⟨fit z hx.1,fit w hx.2⟩
  obtain ⟨H,hol,restrict⟩ := glueDiscBalls (B := fun z : D => B z)
    (fun _ => isOpen_ball) F (fun z => (dF z).mono (fit z)) overlap
  refine ⟨H,hol,fun x hx => ?_⟩
  obtain ⟨w,hw⟩ := mem_iUnion.mp hx
  let z : D := ⟨w,frontier_subset_closure w.property⟩
  have region : Chapter00.p006_l08 (B z) := ⟨isOpen_ball,isConnected_ball hr⟩
  exact (restrict z hw).trans (p025_l23 region
    (of_joint region.1 ((dF z).mono (fit z))) (of_joint region.1 (df.mono (safe w w.property)))
    (covers z z.property) (agree z) hw)

abbrev ContinuationAroundEmbeddedDisc := @exercise_2_1_17

end EmbeddedDisc

theorem p052_l36 {g : ℂ → Space n} {G : ℕ → ℂ → Space n}
    (o : IsOpen U) (d : p034_l04 g) (discs : ∀ i, p034_l04 (G i))
    (inside : ∀ i, MapsTo (G i) (closure Chapter00.UnitDisc) U)
    (rim : MapsTo g (frontier Chapter00.UnitDisc) U)
    (lim : TendstoUniformlyOn G g atTop (closure Chapter00.UnitDisc))
    (esc : ¬ MapsTo g (closure Chapter00.UnitDisc) U) : ¬ definition_2_1_1 U := by
  intro h
  obtain ⟨s,hs,patches⟩ := theorem_2_1_7 o d discs inside rim lim
  apply esc
  intro z hz
  obtain ⟨V,p⟩ := patches _ (mem_image_of_mem _ hz)
  exact h.2 _ V p (mem_ball_self hs)
abbrev EscapingLimitDisc := @p052_l36

theorem exercise_2_6_16 {W : Set (Space 2)} (h : definition_2_1_1 W)
    (sub : {z : Space 2 | z 0 ≠ 0} ⊆ W) :
    W = {z | z 0 ≠ 0} ∨ W = univ := by
  by_cases full : W = univ
  · exact .inr full
  left
  refine Subset.antisymm (fun x hx => ?_) sub
  change x 0 ≠ 0
  intro zero
  obtain ⟨q,hq,_⟩ := exists_mem_frontier_infDist_compl_eq_dist hx full
  have ne : (euclid 2 '' frontier W).Nonempty := ⟨_,mem_image_of_mem _ hq⟩
  let R := dist (euclid 2 x) (euclid 2 q) + 1
  have hr : 0 < R := by unfold R; positivity
  let L (t : ℂ) : Space 2 := ![t,x 1]
  have dl : Differentiable ℂ L := by
    apply differentiable_pi.mpr; intro i; fin_cases i <;> simp [L] <;> fun_prop
  have e : L 0 = x := by funext i; fin_cases i <;> simp [L,zero]
  have rangeW (t) : L t ∈ W := by
    by_cases b : t = 0
    · rwa [b,e]
    · exact sub b
  let K := L '' sphere 0 R
  have c : IsCompact K := (isCompact_sphere _ _).image dl.continuous
  have k : p090_l48 K W := by
    rw [p090_l48,c.isClosed.closure_eq]
    exact ⟨c,image_subset_iff.mpr fun _ _ => rangeW _⟩
  have hit : x ∈ definition_2_6_1 W K := by
    refine ⟨hx,fun f df M b => ?_⟩
    have d := df.comp dl.differentiableOn
      (show MapsTo L (closure (ball 0 R)) W from fun _ _ => rangeW _)
    rw [← e]
    exact Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      ⟨d.mono subset_closure,d.continuousOn⟩
      (fun z hz => b _ (mem_image_of_mem L (by rwa [frontier_ball _ hr.ne'] at hz)))
      (subset_closure (mem_ball_self hr))
  have bound : ∀ y ∈ K, R ≤ distToBoundary W y := by
    rintro _ ⟨t,ht,rfl⟩
    apply le_of_not_gt
    intro lt
    obtain ⟨_,⟨w,hw,rfl⟩,bad⟩ := (infDist_lt_iff ne).mp lt
    have a : w 0 = 0 := by
      by_contra b
      exact hw.2 (by rw [h.1.1.interior_eq]; exact sub b)
    rw [dist_eq_norm,← map_sub] at bad
    have l := (PiLp.norm_apply_le (euclid 2 (L t - w)) 0).trans_lt bad
    change ‖t - w 0‖ < R at l
    rw [a,sub_zero,← dist_zero_right] at l
    exact l.ne (mem_sphere.mp ht)
  have bad := ((theorem_2_6_3_i_ii h full K k R).mp bound _ hit).trans
    (infDist_le_dist_of_mem (mem_image_of_mem _ hq))
  exact (lt_add_one _).not_ge bad
abbrev CoordinateHyperplaneDichotomy := @exercise_2_6_16

namespace MovingSlit

-- Rotate and rescale the slit in each z-plane by a factor depending on
-- w. At w = 0 it passes through -1, but elsewhere it misses -1.
private def factor (w : ℂ) := 1 - (‖w‖ : ℂ) ^ 2 * I
private def coordinate (x : Space 2) : ℂ := x 0 * factor (x 1)
private def region := coordinate ⁻¹' slitPlane

private lemma factor_mem (w) : factor w ∈ slitPlane := Or.inl (by simp [factor,pow_two])
private lemma factor_ne (w) : factor w ≠ 0 := slitPlane_ne_zero (factor_mem w)
private lemma factor_cont : Continuous factor := by unfold factor; fun_prop
private lemma coordinate_cont : Continuous coordinate :=
  (continuous_apply _).mul (factor_cont.comp (continuous_apply _))

private def fiber (w z : ℂ) : Space 2 := ![z / factor w,w]

private lemma coord_fiber (w z) : coordinate (fiber w z) = z :=
  div_mul_cancel₀ _ (factor_ne _)

private lemma region_domain : Chapter00.p006_l08 region := by
  refine ⟨isOpen_slitPlane.preimage coordinate_cont,?_⟩
  let chart (p : ℂ × ℂ) := fiber p.2 p.1
  have c : Continuous chart := by
    apply continuous_pi
    intro j
    fin_cases j
    · exact continuous_fst.div (factor_cont.comp continuous_snd) (fun _ => factor_ne _)
    exact continuous_snd
  have image : chart '' (slitPlane ×ˢ univ) = region := by
    ext x
    constructor
    · rintro ⟨p,hp,rfl⟩
      change coordinate (fiber p.2 p.1) ∈ slitPlane
      rw [coord_fiber]
      exact hp.1
    intro hx
    refine ⟨(coordinate x,x 1),⟨hx,mem_univ _⟩,?_⟩
    funext j
    fin_cases j
    · exact mul_div_cancel_right₀ _ (factor_ne _)
    rfl
  rw [← image]
  exact (((starConvex_one_slitPlane.isPathConnected (by simp)).isConnected).prod
    isConnected_univ).image chart c.continuousOn

-- The correction cancels the nonholomorphic factor in the exponential.
-- Locally this is a branch of the logarithm of the first coordinate.
private def branch (x : Space 2) := log (coordinate x) - log (factor (x 1))

private lemma branch_holomorphic : DifferentiableOn ℂ branch region := by
  have continuous : ContinuousOn branch region := by
    intro x hx
    have c : Continuous (fun y : Space 2 => factor (y 1)) := factor_cont.comp (continuous_apply _)
    exact (((continuousAt_clog hx).comp coordinate_cont.continuousAt).sub
      ((continuousAt_clog (factor_mem (x 1))).comp (f := fun y : Space 2 => factor (y 1))
        c.continuousAt)).continuousWithinAt
  have exponential (x) (hx : x ∈ region) : exp (branch x) = x 0 := by
    rw [branch,exp_sub,exp_log (slitPlane_ne_zero hx),exp_log (factor_ne _)]
    exact mul_div_cancel_right₀ _ (factor_ne _)
  intro x hx
  have nz : x 0 ≠ 0 := exponential x hx ▸ exp_ne_zero _
  have t : ContinuousAt (fun y => (branch y - branch x).im) x :=
    continuous_im.continuousAt.comp ((continuous.continuousAt
      (region_domain.1.mem_nhds hx)).sub continuousAt_const)
  have formula : branch =ᶠ[𝓝 x] fun y => log (y 0 / x 0) + branch x := by
    filter_upwards [region_domain.1.mem_nhds hx,t.preimage_mem_nhds (Ioo_mem_nhds
      (show -Real.pi < (branch x - branch x).im by simp [Real.pi_pos])
      (show (branch x - branch x).im < Real.pi by simp [Real.pi_pos]))] with y hy small
    rw [← exponential y hy,← exponential x hx,← exp_sub,log_exp small.1 small.2.le,sub_add_cancel]
  have regular : DifferentiableAt ℂ (fun y : Space 2 => y 0 / x 0) x := by fun_prop
  exact (((regular.clog (by simp [div_self nz])).add_const _).congr_of_eventuallyEq
    formula).differentiableWithinAt

-- A simultaneous extension across any point of the moving cut would,
-- on its fixed w-slice, give the forbidden extension in Remark 2.1.3.
private lemma noExtension (W : Set (Space 2)) (o : IsOpen W) {F : Space 2 → ℂ}
    (d : DifferentiableOn ℂ F W) (eq : EqOn F branch region) :
    W ⊆ region := by
  intro x hx
  let w := x 1
  have c : Continuous (fiber w) := by
    apply continuous_pi
    intro j
    fin_cases j
    · exact continuous_id.div_const _
    exact continuous_const
  have sub := remark_2_1_3.2.2 (fiber w ⁻¹' W) (o.preimage c)
    (fun z => F (fiber w z) + log (factor w))
    ((d.continuousOn.comp c.continuousOn (mapsTo_preimage _ _)).add continuousOn_const)
  have cut : EqOn (fun z => F (fiber w z) + log (factor w)) log ((fiber w ⁻¹' W) ∩ slitPlane) := by
    intro z hz
    have mem : fiber w z ∈ region := by
      change coordinate (fiber w z) ∈ slitPlane
      rw [coord_fiber]
      exact hz.2
    dsimp only
    rw [eq mem,branch,coord_fiber]
    exact sub_add_cancel _ _
  apply sub cut
  have inv : fiber w (coordinate x) = x := by
    funext j
    fin_cases j
    · exact mul_div_cancel_right₀ _ (factor_ne _)
    rfl
  exact show fiber w (coordinate x) ∈ W by rwa [inv]

-- Raise the centre of the vertical disc by i times t. Every raised disc lies
-- inside, and the limiting rim stays inside while its centre escapes.
private def disc (t : ℝ) (w : ℂ) : Space 2 := ![-1 + t * I,w]

private lemma closedDisc (t : ℝ) : p034_l04 (disc t) := by
  have d : Differentiable ℂ (disc t) := by
    apply differentiable_pi.mpr
    intro j
    fin_cases j
    · exact differentiable_const _
    exact differentiable_id
  refine ⟨⟨d.differentiableOn,0,mem_ball_self one_pos,1/2,?_,?_⟩,d.continuous.continuousOn⟩
  · norm_num [Chapter00.UnitDisc,Chapter00.p009_l14,mem_ball,norm_div]
  intro eq
  have impossible : (0 : ℂ) = 1 / 2 := congrFun eq 1
  norm_num at impossible

private lemma height (t : ℝ) (w : ℂ) :
    (coordinate (disc t w)).im = ‖w‖ ^ 2 + t := by
  simp [coordinate,disc,factor,pow_two]

private lemma escapes : ¬ DomainOfHolomorphy region := by
  let t (k : ℕ) : ℝ := 1 / (k + 1 : ℝ)
  have pos (k) : 0 < t k := by unfold t; positivity
  have lim : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  apply p052_l36 region_domain.1 (closedDisc 0) (fun k => closedDisc (t k))
  · intro k w _
    refine Or.inr ?_
    rw [height]
    exact (add_pos_of_nonneg_of_pos (sq_nonneg _) (pos k)).ne'
  · intro w hw
    refine Or.inr ?_
    rw [Chapter00.p009_l21.2] at hw
    rw [height,show ‖w‖ = 1 from hw]
    norm_num
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε he
    filter_upwards [lim.eventually (gt_mem_nhds he)] with k small
    intro w _
    apply (dist_pi_lt_iff he).mpr
    intro j
    fin_cases j
    · simpa [disc,dist_eq_norm,norm_mul,Real.norm_of_nonneg (pos k).le] using small
    simpa [disc] using he
  intro inside
  have z := inside (subset_closure (mem_ball_self one_pos))
  change coordinate (disc 0 0) ∈ slitPlane at z
  norm_num [coordinate,disc,factor,slitPlane] at z

end MovingSlit

open MovingSlit in
theorem exercise_2_1_15 :
    ∃ U : Set (Space 2), Chapter00.p006_l08 U ∧ ¬ DomainOfHolomorphy U ∧
      ¬ ∃ W, Chapter00.p006_l08 W ∧ U ⊂ W ∧
        ∀ f : Space 2 → ℂ, DifferentiableOn ℂ f U → p048_l32 U W f := by
  refine ⟨region,region_domain,escapes,?_⟩
  rintro ⟨W,domain,larger,extend⟩
  obtain ⟨_,F,d,eq⟩ := extend branch branch_holomorphic
  exact larger.2 (noExtension W domain.1 d eq)
abbrev MovingSlitContinuation := exercise_2_1_15

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter02
