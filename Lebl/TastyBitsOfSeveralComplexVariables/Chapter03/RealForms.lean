import Lebl.TastyBitsOfSeveralComplexVariables.Chapter01.Identity
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Topology.Connected.LocallyConnected

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter03
open Complex Filter Metric Set Chapter01
open scoped Topology NNReal ENNReal ComplexConjugate ContDiff

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℂ H]

abbrev definition_3_1_1 (U : Set E) (f : E → ℂ) := AnalyticOnNhd ℝ f U
abbrev RealAnalytic := @definition_3_1_1

theorem p105_l17 {U : Set E} {f : E → ℂ} (hf : AnalyticOnNhd ℝ f U) :
    ContDiffOn ℝ ∞ f U := fun x hx => (hf x hx).contDiffAt.contDiffWithinAt
abbrev RealAnalyticSmooth := @p105_l17

-- The same real form argument works for ordinary real points and for
-- (z,conj z). The projection keeps intersecting balls on a common slice.
structure RealForm (E H : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℂ H] where
  e : E →L[ℝ] H
  π : H →L[ℝ] E
  left : ∀ x, π (e x) = x
  project : ∀ z, ‖e (π z)‖ ≤ ‖z‖
  split : ∀ z, ∃ y, z = e (π z) + I • e y

lemma extend_germ {V : Set H} (hv : Chapter00.Domain V) {F G : H → ℂ}
    (hf : DifferentiableOn ℂ F V) (hg : DifferentiableOn ℂ G V)
    {a : H} (ha : a ∈ V) (eq : F =ᶠ[𝓝 a] G) : EqOn F G V := by
  let W := interior {z | F z = G z}
  suffices V ⊆ W from fun _ hz => interior_subset (s := {z | F z = G z}) (this hz)
  refine hv.2.isPreconnected.subset_of_closure_inter_subset isOpen_interior
    ⟨a,ha,mem_interior_iff_mem_nhds.mpr eq⟩ ?_
  rintro x ⟨xc,xv⟩
  obtain ⟨r,hr,s⟩ := Metric.mem_nhds_iff.mp (hv.1.mem_nhds xv)
  have h : 0 < r/6 := by positivity
  obtain ⟨y,hy,yw⟩ := mem_closure_iff.mp xc _ isOpen_ball (mem_ball_self h)
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [ball_mem_nhds x h] with z hz
  let L (t : ℂ) := y + t • (z-y)
  have d : Differentiable ℂ L := by unfold L; fun_prop
  have m : MapsTo L (ball 0 2) V := by
    intro t ht
    have t2 : ‖t‖ < 2 := by simpa [mem_ball] using ht
    have b : ‖z-y‖ < r/3 := by
      rw [← dist_eq_norm_sub]; linarith [dist_triangle z x y,dist_comm x y,mem_ball.mp hz,mem_ball.mp hy]
    apply s
    apply lt_of_le_of_lt (dist_triangle _ y _)
    rw [dist_eq_norm_sub (L t),show L t - y = t • (z-y) by simp [L],norm_smul]
    nlinarith [mem_ball.mp hy,norm_nonneg (z-y)]
  have l : Tendsto L (𝓝 0) (𝓝 y) := by simpa [L] using (d 0).continuousAt.tendsto
  have e := ((hf.comp d.differentiableOn m).analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
    ((hg.comp d.differentiableOn m).analyticOnNhd isOpen_ball) (convex_ball _ _).isPreconnected
    (mem_ball_self (by norm_num : (0:ℝ) < 2)) (l.eventually (mem_interior_iff_mem_nhds.mp yw))
    (show (1:ℂ) ∈ ball 0 2 by norm_num [mem_ball])
  simpa [L,add_comm,sub_add_cancel] using e

lemma real_test {V : Set ℂ} (hv : Chapter00.Domain V) {F G : ℂ → ℂ}
    (hf : DifferentiableOn ℂ F V) (hg : DifferentiableOn ℂ G V)
    {a : ℝ} (ha : (a:ℂ) ∈ V) (eq : ∀ᶠ t : ℝ in 𝓝 a, F t = G t) :
    EqOn F G V := by
  apply (hf.analyticOnNhd hv.1).eqOn_of_preconnected_of_mem_closure (hg.analyticOnNhd hv.1)
    hv.2.isPreconnected ha
  refine mem_closure_iff.mpr fun W o aw => ?_
  obtain ⟨t,ht,tw,et⟩ := ((eventually_mem_nhdsWithin (s := {a}ᶜ) (a := a)).and
    (((continuous_ofReal.continuousAt.eventually (eventually_mem_set.mpr (o.mem_nhds aw)) :
      ∀ᶠ t : ℝ in 𝓝 a, (t:ℂ) ∈ W).and eq).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨t,tw,et,by simpa using ht⟩

namespace RealForm
variable (A : RealForm E H)

lemma contracts (a : E) (z : H) : dist (A.e (A.π z)) (A.e a) ≤ dist z (A.e a) := by
  simpa [dist_eq_norm_sub,map_sub,A.left] using A.project (z - A.e a)

theorem unique {V : Set H} (hv : Chapter00.Domain V) {F G : H → ℂ}
    (hf : DifferentiableOn ℂ F V) (hg : DifferentiableOn ℂ G V)
    {a : E} (ha : A.e a ∈ V) (eq : ∀ᶠ x in 𝓝 a, F (A.e x) = G (A.e x)) :
    EqOn F G V := by
  obtain ⟨r,hr,s⟩ := Metric.mem_nhds_iff.mp (hv.1.mem_nhds ha)
  refine extend_germ hv hf hg ha ?_
  have t : Tendsto A.π (𝓝 (A.e a)) (𝓝 a) := by simpa [A.left] using A.π.continuous.tendsto (A.e a)
  filter_upwards [ball_mem_nhds (A.e a) (show 0 < r/6 by positivity),
    t.eventually (eventually_eventually_nhds.mpr eq)] with z hz ez
  obtain ⟨y,hy⟩ := A.split z
  let L (w : ℂ) := A.e (A.π z) + w • A.e y
  have d : Differentiable ℂ L := by unfold L; fun_prop
  have b := (A.contracts a z).trans_lt (mem_ball.mp hz)
  have c : ‖A.e y‖ < r/3 := by
    have e : dist z (A.e (A.π z)) = ‖A.e y‖ := by
      rw [dist_eq_norm_sub,show z - A.e (A.π z) = I • A.e y from sub_eq_iff_eq_add'.mpr hy,
        norm_smul,norm_I,one_mul]
    linarith [dist_triangle z (A.e a) (A.e (A.π z)),dist_comm (A.e a) (A.e (A.π z)),mem_ball.mp hz]
  have m : MapsTo L (ball 0 2) V := by
    intro w hw
    have hw' : ‖w‖ < 2 := by simpa [mem_ball] using hw
    apply s
    apply lt_of_le_of_lt (dist_triangle _ (A.e (A.π z)) _)
    rw [dist_eq_norm_sub (L w),show L w - A.e (A.π z) = w • A.e y by simp [L],norm_smul]
    nlinarith [norm_nonneg (A.e y)]
  have l : Tendsto (fun u : ℝ => A.π z + u • y) (𝓝 0) (𝓝 (A.π z)) := by
    simpa using (show Continuous (fun u : ℝ => A.π z + u • y) by fun_prop).tendsto 0
  have h := real_test ⟨isOpen_ball,⟨⟨0,mem_ball_self (by norm_num)⟩,(convex_ball _ _).isPreconnected⟩⟩
    (hf.comp d.differentiableOn m)
    (hg.comp d.differentiableOn m) (a := 0) (by norm_num [mem_ball])
    (by simpa [L,Complex.coe_smul] using l.eventually ez)
    (show I ∈ ball 0 2 by norm_num [mem_ball])
  change F (L I) = G (L I) at h
  rwa [show L I = z from hy.symm] at h

theorem glue {U : Set E} (hu : Chapter00.Domain U) {f : E → ℂ}
    (loc : ∀ a ∈ U, ∃ F : H → ℂ, AnalyticAt ℂ F (A.e a) ∧
      ∀ᶠ x in 𝓝 a, F (A.e x) = f x) :
    ∃ (V : Set H) (F : H → ℂ), Chapter00.Domain V ∧ MapsTo A.e U V ∧
      AnalyticOnNhd ℂ F V ∧ EqOn (F ∘ A.e) f U ∧
      ∀ G, DifferentiableOn ℂ G V → EqOn (G ∘ A.e) f U → EqOn G F V := by
  have chart (a : U) : ∃ (r : ℝ) (F : H → ℂ), 0 < r ∧ AnalyticOnNhd ℂ F (ball (A.e a) r) ∧
      ∀ x, A.e x ∈ ball (A.e a) r → F (A.e x) = f x := by
    obtain ⟨F,d,e⟩ := loc a a.property
    have t := A.π.continuous.tendsto (A.e a)
    rw [A.left] at t
    obtain ⟨r,hr,s⟩ := Metric.mem_nhds_iff.mp (inter_mem d.eventually_analyticAt (t.eventually e))
    exact ⟨r,F,hr,fun _ h => (s h).1,fun x h => by simpa [A.left] using (s h).2⟩
  choose r B pos reg trace using chart
  let D (a : U) := ball (A.e a) (r a)
  have agree (a b : U) : EqOn (B a) (B b) (D a ∩ D b) := by
    intro z hz
    have q : A.e (A.π z) ∈ D a ∩ D b :=
      ⟨(A.contracts a z).trans_lt hz.1,(A.contracts b z).trans_lt hz.2⟩
    have o : IsOpen (D a ∩ D b) := isOpen_ball.inter isOpen_ball
    refine A.unique ⟨o,⟨⟨_,q⟩,((convex_ball _ _).inter (convex_ball _ _)).isPreconnected⟩⟩
      ((reg a).differentiableOn.mono inter_subset_left)
      ((reg b).differentiableOn.mono inter_subset_right) q ?_ hz
    filter_upwards [A.e.continuous.continuousAt.preimage_mem_nhds (o.mem_nhds q)] with x hx
    exact (trace a x hx.1).trans (trace b x hx.2).symm
  classical
  let W := ⋃ a, D a
  have cover (z : W) := mem_iUnion.mp z.property
  choose idx member using cover
  let F (z : H) := if h : z ∈ W then B (idx ⟨z,h⟩) z else 0
  have same (a : U) : EqOn F (B a) (D a) := by
    intro z hz
    have w : z ∈ W := mem_iUnion.mpr ⟨a,hz⟩
    simpa only [F,dif_pos w] using agree (idx ⟨z,w⟩) a (show z ∈ D _ ∩ D a from ⟨member _,hz⟩)
  obtain ⟨x,hx⟩ := hu.2.nonempty
  have sub : A.e '' U ⊆ W := by
    rintro _ ⟨z,hz,rfl⟩
    exact mem_iUnion.mpr ⟨⟨z,hz⟩,mem_ball_self (pos _)⟩
  let V := connectedComponentIn W (A.e x)
  have v : Chapter00.Domain V := ⟨(show IsOpen W from isOpen_iUnion fun _ => isOpen_ball).connectedComponentIn,
    isConnected_connectedComponentIn_iff.mpr (sub (mem_image_of_mem _ hx))⟩
  have m : MapsTo A.e U V := mapsTo_iff_image_subset.mpr <|
    (hu.2.isPreconnected.image _ A.e.continuous.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem _ hx) sub
  have d : AnalyticOnNhd ℂ F V := by
    intro z hz
    obtain ⟨a,h⟩ := mem_iUnion.mp (connectedComponentIn_subset W _ hz)
    apply (reg a z h).congr
    filter_upwards [isOpen_ball.mem_nhds h] with y hy using (same a hy).symm
  have e : EqOn (F ∘ A.e) f U := by
    intro z hz
    let a : U := ⟨z,hz⟩
    exact (same a (mem_ball_self (pos a))).trans (trace a z (mem_ball_self (pos a)))
  refine ⟨V,F,v,m,d,e,fun G g t => A.unique v g d.differentiableOn (m hx) ?_⟩
  filter_upwards [hu.1.mem_nhds hx] with z hz using (t hz).trans (e hz).symm
end RealForm

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter03
