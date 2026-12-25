import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.VerticalPlane
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.PatchAgreement

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Set Filter Metric Chapter01 FiniteProjection SheetSelection
open scoped Topology

namespace SingularDimension

variable {n k : ℕ} {X M : Set (Space n)} {p : Space n}

/-- Return a graph chart through a local biholomorphic change of coordinates. -/
lemma transport {F G : Space n → Space n} {q : Space n}
    (left : ∀ᶠ y in 𝓝 q, DifferentiableAt ℂ F y ∧ G (F y) = y)
    (right : ∀ᶠ z in 𝓝 (F q), DifferentiableAt ℂ G z ∧ F (G z) = z)
    (chart : GraphAt (F ⁻¹' X) q k) : GraphAt X (F q) k := by
  obtain ⟨A,B,bound,center,d,e⟩ := exercise_6_5_8.mp chart
  have rev := left.self_of_nhds.2
  have lim : Tendsto G (𝓝 (F q)) (𝓝 q) := by
    simpa only [rev] using right.self_of_nhds.1.continuousAt.tendsto
  have b : B 0 = q := by rw [← center]; exact d.self_of_nhds.2.1
  have blim : Tendsto B (𝓝 0) (𝓝 q) := by
    simpa only [b] using e.self_of_nhds.1.continuousAt.tendsto
  refine exercise_6_5_8.mpr ⟨A ∘ G,F ∘ B,bound,by simp [rev,center],?_,?_⟩
  · filter_upwards [right,lim.eventually d] with z i j
    refine ⟨j.1.comp _ i.1,by simp [j.2.1,i.2],?_⟩
    simpa only [mem_preimage,i.2,Function.comp_apply] using j.2.2
  filter_upwards [e,blim.eventually left] with y i j
  exact ⟨j.1.comp _ i.1,by simp [j.2,i.2]⟩

/-- Restrict the pulled-back equations to a neighborhood of the origin. -/
lemma pull {F : Space n → Space n} (a : EquationsAt (F 0) X)
    (h : ∀ᶠ z in 𝓝 0, DifferentiableAt ℂ F z) : EquationsAt 0 (F ⁻¹' X) := by
  obtain ⟨V,S,o,m,d,e⟩ := a
  obtain ⟨U,sub,w,u⟩ := _root_.mem_nhds_iff.mp
    (h.and (h.self_of_nhds.continuousAt.eventually (o.eventually_mem m)))
  refine ⟨U,(fun f => f ∘ F) '' S,w,u,?_,?_⟩
  · rintro _ ⟨f,i,rfl⟩
    exact (d f i).comp (fun _ j => (sub j).1.differentiableWithinAt) fun _ j => (sub j).2
  intro y j
  rw [mem_preimage,e _ (sub j).2]
  simp

def sectionPlane (E : Space n ≃L[ℂ] Space k × Space (n-k)) : Set (Space n) :=
  {x | (E x).2 = 0}

lemma planeChart (E : Space n ≃L[ℂ] Space k × Space (n-k)) (le : k ≤ n) :
    GraphAt (sectionPlane E) 0 k := by
  refine exercise_6_5_8.mpr ⟨E,E.symm,le,map_zero _,?_,?_⟩
  · exact .of_forall fun _ => ⟨E.differentiableAt,E.symm_apply_apply _,Iff.rfl⟩
  exact .of_forall fun _ => ⟨E.symm.differentiableAt,E.apply_symm_apply _⟩

variable {Y : Set (Space (n+1))}

/-- On a patch where the projection agrees with the flat section, apply
the one-variable separation argument in just the last coordinate. -/
lemma liftAgreement (A : Cylinder Y)
    (E : Space n ≃L[ℂ] Space k × Space (n-k))
    (sub : ∀ᶠ z in 𝓝 (0 : Space (n+1)), base z ∈ sectionPlane E → z 0 = 0 → z ∈ Y)
    (dense : ∃ᶠ x in 𝓝 0, x ∈ sectionPlane E ∧ sectionPlane E =ᶠ[𝓝 x] A.lower) :
    ∃ᶠ z in 𝓝 (0 : Space (n+1)), (base z ∈ sectionPlane E ∧ z 0 = 0) ∧
      ∀ᶠ w in 𝓝 z, w ∈ Y → base w ∈ sectionPlane E ∧ w 0 = 0 := by
  -- B parametrizes the projected plane, and Z inserts height zero.
  let B (u : Space k) := E.symm (u,0)
  have db : Differentiable ℂ B := by unfold B; fun_prop
  let Z (x : Space n) := join (x,0)
  have lc : Tendsto Z (𝓝 0) (𝓝 0) := by
    simpa [Z] using (show Continuous Z from join_diff.continuous.comp
      (continuous_id.prodMk continuous_const)).tendsto 0
  rw [frequently_iff]
  intro W hW
  obtain ⟨x,⟨mem,agree⟩,hx⟩ := (dense.and_eventually
    ((A.distinguished.1.eventually_mem A.distinguished.2.1).and
      (lc.eventually (((eventually_mem_set.mpr hW).and sub).and
        (A.projectNear.and (split_lim.eventually A.equations))).eventually_nhds))).exists
  let a := (E x).1
  have cen : B a = x := by
    change E.symm ((E x).1,0) = x
    rw [show ((E x).1,(0:Space (n-k))) = E x from Prod.ext rfl (Eq.symm mem)]
    exact E.symm_apply_apply _
  have bl : Tendsto B (𝓝 a) (𝓝 x) := by simpa only [cen] using db.continuous.tendsto a
  have zc : Continuous Z := join_diff.continuous.comp (continuous_id.prodMk continuous_const)
  have near := bl.eventually (((A.distinguished.1.eventually_mem hx.1).and
    (eventually_eventually_nhds.mpr agree)).and
    ((zc.tendsto x).eventually (eventually_eventually_nhds.mpr hx.2)))
  obtain ⟨s,sp,b⟩ := Metric.mem_nhds_iff.mp near
  let D := ball a s
  let H (z : Space k × ℂ) := (A.poly (B z.1)).eval z.2
  have d : DifferentiableOn ℂ H (D ×ˢ ball 0 1) :=
    (weier_diff A.distinguished _).comp
      (show DifferentiableOn ℂ (fun z : Space k × ℂ => (B z.1,z.2)) _ by fun_prop)
      (fun _ t => ⟨(b t.1).1.1,t.2⟩)
  have plane (u) : B u ∈ sectionPlane E := by simp [sectionPlane,B]
  have root (u) (hu : u ∈ D) : H (u,0) = 0 := by
    obtain ⟨⟨_,i⟩,_,e⟩ := (b hu).2.self_of_nhds
    have j : Z (B u) ∈ Y := i (by simp [Z,plane]) rfl
    simpa [Z,H,AdaptedCylinder.split] using (e.mp (by simpa [Z,AdaptedCylinder.split] using j)).1
  -- Monicity prevents the vertical polynomial from vanishing on the disc.
  obtain ⟨t,ht,ne⟩ : ∃ t ∈ ball (0:ℂ) 1, H (a,t) ≠ 0 := by
    by_contra! all
    have mon := (A.distinguished.2.2.1 (B a) (cen.symm ▸ hx.1)).1
    apply infinite_of_mem_nhds (0:ℂ) (ball_mem_nhds _ one_pos)
    exact (A.poly (B a)).roots.toFinset.finite_toSet.subset fun t i =>
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots mon.ne_zero).mpr (all t i))
  obtain ⟨u,hu,only⟩ := separateSection (U := D) isOpen_ball one_pos d root
    (mem_ball_self sp) ht ne
  obtain ⟨⟨_,onBase⟩,good⟩ := b hu
  refine ⟨Z (B u),good.self_of_nhds.1.1,by simp [Z,plane],?_⟩
  have v : Tendsto base (𝓝 (Z (B u))) (𝓝 (B u)) := by
    simpa [Z] using base.continuous.tendsto (Z (B u))
  let T (z : Space (n+1)) := ((E (base z)).1,z 0)
  have l : Tendsto T (𝓝 (Z (B u))) (𝓝 (u,0)) := by
    simpa [Z,T,B] using (show Continuous T by unfold T; fun_prop).tendsto (Z (B u))
  filter_upwards [good,v.eventually onBase,l.eventually only] with z i j t
  intro m
  have p : base z ∈ sectionPlane E := (Iff.of_eq j).mpr (i.2.1 m)
  refine ⟨p,t ?_⟩
  have original : B (E (base z)).1 = base z := by
    unfold B
    rw [show ((E (base z)).1,(0:Space (n-k))) = E (base z) from Prod.ext rfl (Eq.symm p)]
    exact E.symm_apply_apply _
  simp only [H,T,original]
  exact (i.2.2.mp (by simpa [FiniteProjection.join] using m)).1

/-- Flatten M, then take a small tilt of the last axis to make a local
equation regular in this variable. The tilt fixes the entire zero-height
plane, so M remains a coordinate plane. -/
lemma coordinates {X M : Set (Space (n+1))} {p : Space (n+1)}
    (chart : GraphAt M p k) (mem : p ∈ X) (le : k ≤ n)
    (a : EquationsAt p X) (thin : X ∉ 𝓝 p) :
    ∃ (E : Space n ≃L[ℂ] Space k × Space (n-k)) (T S : Space (n+1) → Space (n+1)),
      T 0 = p ∧ (∀ᶠ z in 𝓝 p, DifferentiableAt ℂ S z ∧ T (S z) = z) ∧
      (∀ᶠ y in 𝓝 0, DifferentiableAt ℂ T y ∧ S (T y) = y ∧
        (T y ∈ M ↔ base y ∈ sectionPlane E ∧ y 0 = 0)) ∧
      ∀ᶠ t in 𝓝 (0:ℂ), T (join (0,t)) ∈ X → t = 0 := by
  obtain ⟨f,d,ne⟩ := AdaptedCylinder.equationAtBoundary a thin
  obtain ⟨F,G,_,cent,left,right⟩ := exercise_6_5_8.mp chart
  let E : Space n ≃L[ℂ] Space k × Space (n-k) :=
    (LinearEquiv.ofFinrankEq _ _ (by simp [Space,p013_l04,Module.finrank_prod]; omega)).toContinuousLinearEquiv
  let V : (Space (n-k) × ℂ) ≃L[ℂ] Space (n+1-k) :=
    (LinearEquiv.ofFinrankEq _ _ (by simp [Space,p013_l04,Module.finrank_prod]; omega)).toContinuousLinearEquiv
  let K := ((E.prodCongr (ContinuousLinearEquiv.refl ℂ ℂ)).trans
    (ContinuousLinearEquiv.prodAssoc ℂ (Space k) (Space (n-k)) ℂ)).trans
    ((ContinuousLinearEquiv.refl ℂ (Space k)).prodCongr V)
  have orig : G 0 = p := by rw [← cent]; exact left.self_of_nhds.2.1
  have fl : Tendsto F (𝓝 p) (𝓝 0) := by
    simpa only [cent] using left.self_of_nhds.1.continuousAt.tendsto
  have gl : Tendsto G (𝓝 0) (𝓝 p) := by
    simpa only [orig] using right.self_of_nhds.1.continuousAt.tendsto
  let h := f ∘ G ∘ K
  have kl : Tendsto K (𝓝 0) (𝓝 0) := by simpa using K.continuous.tendsto 0
  have hol : ∀ᶠ z in 𝓝 0, DifferentiableAt ℂ h z := by
    filter_upwards [kl.eventually right,(gl.comp kl).eventually d] with z i j
    exact j.1.comp _ (i.1.comp _ K.differentiableAt)
  have nz : ¬ h =ᶠ[𝓝 0] 0 := by
    intro eq
    apply ne
    have l : Tendsto K.symm (𝓝 0) (𝓝 0) := by simpa using K.symm.continuous.tendsto 0
    filter_upwards [left,(l.comp fl).eventually eq] with z i j
    simpa [h,i.2.1] using j
  obtain ⟨u,_,_,m,_,ord⟩ := exercise_6_2_5 hol (by simp [h,orig,d.self_of_nhds.2 mem]) nz one_pos
  let L := (tilt u).trans K
  let T := G ∘ L ∘ AdaptedCylinder.split
  let S := (@AdaptedCylinder.split n).symm ∘ L.symm ∘ F
  have ll : Tendsto L (𝓝 0) (𝓝 0) := by simpa using L.continuous.tendsto 0
  have b := ll.comp split_lim
  have c := gl.comp b
  have zero : T 0 = p := by
    have e : @AdaptedCylinder.split n 0 = 0 := Prod.ext (map_zero _) rfl
    simp [T,e,orig]
  refine ⟨E,T,S,zero,?_,?_,?_⟩
  · filter_upwards [left] with z i
    exact ⟨(join_diff _).comp _ (L.symm.differentiableAt.comp _ i.1),by simp [S,T,i.2.1]⟩
  · filter_upwards [b.eventually right,c.eventually left] with y i j
    have eq : F (T y) = L (AdaptedCylinder.split y) := i.2
    refine ⟨i.1.comp _ (L.differentiableAt.comp _ (AdaptedCylinder.split_diff _)),
      by simp [S,eq],?_⟩
    rw [show T y ∈ M ↔ (F (T y)).2 = 0 from j.2.2,eq]
    change V ((E (base y + y 0 • u)).2,y 0) = 0 ↔ (E (base y)).2 = 0 ∧ y 0 = 0
    rw [map_eq_zero_iff V V.injective,Prod.mk_eq_zero]
    exact and_congr_left fun hy => by simp [hy]
  let g := fun t : ℂ => h (tilt u (0,t))
  have axis : Tendsto (fun t : ℂ => ((0:Space n),t)) (𝓝 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have tiltLim : Tendsto (tilt u) (𝓝 0) (𝓝 0) := by simpa using (tilt u).continuous.tendsto 0
  have an : AnalyticAt ℂ g 0 :=
    Complex.analyticAt_iff_eventually_differentiableAt.mpr
      (((tiltLim.comp axis).eventually hol).mono fun _ i => i.comp _
        ((tilt u).differentiableAt.comp _ (f := fun t : ℂ => (0,t)) (by fun_prop)))
  have away := an.eventually_eq_zero_or_eventually_ne_zero.resolve_left (fun i => by
    have e := analyticOrderAt_eq_top.mpr i
    change analyticOrderAt g 0 = m at ord
    rw [ord] at e
    exact ENat.coe_ne_top _ e)
  filter_upwards [eventually_nhdsWithin_iff.mp away,
    ((c.comp join_lim).comp axis).eventually d] with t i j
  intro member
  have v : f (T (join (0,t))) = 0 := j.2 member
  simp only [T,Function.comp_apply,FiniteProjection.join,Equiv.apply_symm_apply] at v
  exact by_contra fun diff => i diff v

/-- A manifold patch contained in an analytic set whose regular charts
have no larger dimension agrees locally with that set on a dense part.
Successive finite projections lower the ambient dimension. -/
lemma agreement (a : EquationsAt p X) (chart : GraphAt M p k)
    (sub : ∀ᶠ z in 𝓝 p, z ∈ M → z ∈ X)
    (dim : ∀ᶠ z in 𝓝 p, ∀ l, GraphAt X z l → l ≤ k) :
    ∃ᶠ z in 𝓝 p, z ∈ M ∧ M =ᶠ[𝓝 z] X := by
  induction n with
  | zero =>
    have same : M =ᶠ[𝓝 p] X := .of_forall fun z => by
      rw [Subsingleton.elim z p]
      exact propext (iff_of_true chart.1 (sub.self_of_nhds chart.1))
    exact fun ne => ne.self_of_nhds ⟨chart.1,same⟩
  | succ n ih =>
    by_cases full : k = n+1
    · obtain ⟨F,G,_,_,left,_⟩ := exercise_6_5_8.mp chart
      have zero : ∀ v : Space (n+1-k), v = 0 := by
        intro v
        funext i
        have := i.isLt
        omega
      have same : M =ᶠ[𝓝 p] X := by
        filter_upwards [left,sub] with z i j
        exact propext ⟨j,fun _ => i.2.2.mpr (zero _)⟩
      exact fun ne => ne.self_of_nhds ⟨chart.1,same⟩
    have less : k ≤ n := by have := dimension_bound chart; omega
    have thin : X ∉ 𝓝 p := fun h => Nat.not_succ_le_self n
      ((dim.self_of_nhds _ (interior_chart h)).trans less)
    obtain ⟨E,T,S,center,left,right,iso⟩ :=
      coordinates chart (sub.self_of_nhds chart.1) less a thin
    let Y := T ⁻¹' X
    have orig : 0 ∈ Y := by
      rw [show Y = T ⁻¹' X from rfl,mem_preimage,center]
      exact sub.self_of_nhds chart.1
    have analytic : EquationsAt 0 Y := pull (by rwa [center]) (right.mono fun _ i => i.1)
    have lim : Tendsto T (𝓝 0) (𝓝 p) := by
      simpa only [center] using right.self_of_nhds.1.continuousAt.tendsto
    -- The dimension bound follows the chart to the tilted coordinates.
    have bound : VerticalPlane.BoundedBy Y k := by
      filter_upwards [right.eventually_nhds,lim.eventually left.eventually_nhds,
        lim.eventually dim] with z i j h
      exact fun _ chart => h _ (transport (i.mono fun _ u => ⟨u.1,u.2.1⟩) j chart)
    have flat : ∀ᶠ z in 𝓝 0, base z ∈ sectionPlane E → z 0 = 0 → z ∈ Y := by
      filter_upwards [right,lim.eventually sub] with z i j
      exact fun b h => j (i.2.2.mpr ⟨b,h⟩)
    -- Weierstrass division describes the exact projected germ.
    obtain ⟨A⟩ := prepare orig analytic iso
    have low : ∀ᶠ x in 𝓝 0, x ∈ sectionPlane E → x ∈ A.lower := by
      have l : Tendsto (fun x : Space n => (x,(0:ℂ))) (𝓝 0) (𝓝 0) :=
        tendsto_id.prodMk_nhds tendsto_const_nhds
      filter_upwards [(join_lim.comp l).eventually (flat.and A.projectNear)] with x i
      intro j
      simpa using i.2 (i.1 (by simpa using j) rfl)
    -- A lower chart lifts to a chart upstairs, so the bound descends.
    have hit := ih A.baseAnalytic (planeChart E less) low (VerticalPlane.descend A analytic bound)
    have lifted := liftAgreement A E flat hit
    rw [frequently_iff]
    intro W hW
    obtain ⟨z,⟨v,h⟩,r,f,l,w⟩ := (lifted.and_eventually (right.eventually_nhds.and (flat.eventually_nhds.and
      (lim.eventually (left.eventually_nhds.and (eventually_mem_set.mpr hW)))))).exists
    have m := r.self_of_nhds.2.2.mpr v
    have rev : S (T z) = z := r.self_of_nhds.2.1
    have sl : Tendsto S (𝓝 (T z)) (𝓝 z) := by
      simpa only [rev] using l.self_of_nhds.1.continuousAt.tendsto
    -- Transport both inclusions of germs back to X and M.
    refine ⟨T z,w,m,?_⟩
    filter_upwards [l,sl.eventually (r.and (h.and f))] with x i j
    exact propext ⟨fun a => by
      have t : T (S x) ∈ M := i.2.symm ▸ a
      have b := j.1.2.2.mp t
      have y : T (S x) ∈ X := j.2.2 b.1 b.2
      rwa [i.2] at y,fun b => by
        have y : S x ∈ Y := show T (S x) ∈ X by rwa [i.2]
        have t := j.1.2.2.mpr (j.2.1 y)
        rwa [i.2] at t⟩

end SingularDimension

variable {n : ℕ} {U X : Set (Space n)}

/-- Theorem 6.5.11, strict dimension bound. Every regular patch in
the singular locus has strictly smaller dimension than some regular
patch in X arbitrarily close to it. In particular the strict bound
holds for every entry in the maximum on p. 186. The chart bound is
vacuous for an empty singular locus. This does not presuppose analyticity of Sing X. -/
theorem theorem_6_5_11_dimension (a : Subvariety U X) :
    (∀ p l, GraphAt (Sing X) p l →
      ∃ᶠ z in 𝓝 p, ∃ k, l < k ∧ GraphAt X z k) ∧
    (∀ k, GlobalDimension X k → ∀ p l, GraphAt (Sing X) p l → l < k) ∧
    (∀ k l, GlobalDimension X k → GlobalDimension (Sing X) l → l < k) := by
  have higher (p l) (chart : GraphAt (Sing X) p l) :
      ∃ᶠ z in 𝓝 p, ∃ k, l < k ∧ GraphAt X z k := by
    by_contra none
    rw [not_frequently] at none
    have dim : ∀ᶠ z in 𝓝 p, ∀ k, GraphAt X z k → k ≤ l :=
      none.mono fun _ h k g => le_of_not_gt fun i => h ⟨k,i,g⟩
    have agree := SingularDimension.agreement (a.2.2 p (a.2.1 chart.1.1)) chart
      (.of_forall fun _ m => m.1) dim
    obtain ⟨z,⟨m,e⟩,near⟩ := (agree.and_eventually (p185_l17 chart)).exists
    exact m.2 ⟨l,graph_germ e (near m)⟩
  have strict (k) (top : GlobalDimension X k) (p l) (c : GraphAt (Sing X) p l) : l < k := by
    obtain ⟨z,i,h,g⟩ := (higher p l c).exists
    exact h.trans_le (top.2 ⟨z,g⟩)
  refine ⟨higher,strict,?_⟩
  intro k l top sing
  obtain ⟨z,g⟩ := sing.1
  exact strict k top z l g
abbrev SingularChartDimensionDrop := @theorem_6_5_11_dimension

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
