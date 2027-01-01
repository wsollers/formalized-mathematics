import Wilansky.TopologyForAnalysis.Chapter03.NetProblems

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter03
open Set Filter Topology Chapter02
universe u v
variable {D : Type v} [Preorder D] [IsDirectedOrder D] [Nonempty D]

def BinaryNetLaw {A : Type u} {B : Type v} {C : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    (operation : A → B → C) (a : A) (b : B) (c : C) :=
  ∀ (I : Type (max u v)) [Preorder I] [IsDirectedOrder I] [Nonempty I] (f : I → A) (g : I → B),
    Tendsto f atTop (𝓝 a) → Tendsto g atTop (𝓝 b) →
    Tendsto (fun i => operation (f i) (g i)) atTop (𝓝 c)

theorem rectangleOfNetLaw {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] {operation : A → B → C} {a : A} {b : B} {c : C}
    (law : BinaryNetLaw operation a b c) {U : Set C} (near : U ∈ 𝓝 c) :
    ∃ V ∈ 𝓝 a, ∃ W ∈ 𝓝 b, ∀ x ∈ V, ∀ y ∈ W, operation x y ∈ U := by
  let product := (𝓝 a) ×ˢ (𝓝 b)
  let pair := CanonicalNet (B := product.sets)
  obtain ⟨inhabited,directed⟩ := example_3_4_6_a (p052_l50 product)
  have recovers : map pair atTop = product := problem_3_4_103 product
  have convergence : Tendsto pair atTop product := recovers.le
  have combined := law _ _ _ (tendsto_fst.comp convergence) (tendsto_snd.comp convergence)
  have member : {p : A × B | operation p.1 p.2 ∈ U} ∈ product := by
    rw [← recovers]
    exact combined near
  obtain ⟨V,left,W,right,inside⟩ := mem_prod_iff.1 member
  exact ⟨V,left,W,right,fun x hx y hy => inside (show (x,y) ∈ V ×ˢ W from ⟨hx,hy⟩)⟩

def SmallProducts {G : Type*} [TopologicalSpace G] (operation : G → G → G) (e : G) :=
  ∀ U ∈ 𝓝 e, ∃ V ∈ 𝓝 e, ∀ x ∈ V, ∀ y ∈ V, operation x y ∈ U

theorem smallProductsLimit {G : Type*} [TopologicalSpace G] {operation : G → G → G} {e : G}
    (small : SmallProducts operation e) {f g : Net D G} (first : Tendsto f atTop (𝓝 e))
    (second : Tendsto g atTop (𝓝 e)) : Tendsto (fun i => operation (f i) (g i)) atTop (𝓝 e) := by
  intro U near
  obtain ⟨V,inner,inside⟩ := small U near
  have firstIn : f ⁻¹' V ∈ (atTop : Filter D) := first inner
  have secondIn : g ⁻¹' V ∈ (atTop : Filter D) := second inner
  change {i | operation (f i) (g i) ∈ U} ∈ (atTop : Filter D)
  exact mem_of_superset (inter_mem firstIn secondIn) fun i both =>
    inside (f i) both.1 (g i) both.2

theorem problem_3_5_105 {G : Type*} [Group G] [TopologicalSpace G]
    (small : SmallProducts (· * ·) (1 : G)) {f g : Net D G}
    (first : Tendsto f atTop (𝓝 1)) (second : Tendsto g atTop (𝓝 1)) :
    Tendsto (fun i => f i * g i) atTop (𝓝 1) :=
  smallProductsLimit small first second
abbrev IdentityProductsConverge := @problem_3_5_105

theorem problem_3_5_201 {G : Type*} [Group G] [TopologicalSpace G]
    (law : BinaryNetLaw (· * ·) (1 : G) 1 1) : SmallProducts (· * ·) (1 : G) := by
  intro U near
  obtain ⟨V,left,W,right,inside⟩ := rectangleOfNetLaw law near
  exact ⟨V ∩ W,inter_mem left right,fun x hx y hy => inside x hx.1 y hy.2⟩
abbrev IdentityProductsForceSmallNeighborhoods := @problem_3_5_201

theorem problem_3_5_106_a {f g : Net D ℂ} (first : Tendsto f atTop (𝓝 0))
    (second : Tendsto g atTop (𝓝 0)) : Tendsto (fun i => f i + g i) atTop (𝓝 0) := by
  apply smallProductsLimit (operation := (· + ·)) _ first second
  intro U near
  obtain ⟨r,positive,inside⟩ := Metric.mem_nhds_iff.1 near
  refine ⟨_,Metric.ball_mem_nhds (0 : ℂ) (half_pos positive),?_⟩
  intro x hx y hy
  apply inside
  simp only [Metric.mem_ball,dist_zero_right] at hx hy ⊢
  linarith [norm_add_le x y]
abbrev NullComplexSumByNeighborhoods := @problem_3_5_106_a

theorem problem_3_5_106_b {f g : Net D ℂ} (first : Tendsto f atTop (𝓝 0))
    (second : Tendsto g atTop (𝓝 0)) : Tendsto (fun i => f i * g i) atTop (𝓝 0) := by
  apply smallProductsLimit (operation := (· * ·)) _ first second
  intro U near
  obtain ⟨r,positive,inside⟩ := Metric.mem_nhds_iff.1 near
  refine ⟨_,Metric.ball_mem_nhds (0 : ℂ) (lt_min positive zero_lt_one),?_⟩
  intro x hx y hy
  apply inside
  simp only [Metric.mem_ball,dist_zero_right,lt_min_iff,norm_mul] at hx hy ⊢
  exact (mul_le_of_le_one_right (norm_nonneg x) hy.2.le).trans_lt hx.1
abbrev NullComplexProductByNeighborhoods := @problem_3_5_106_b

section
variable {L : Type u} [AddCommGroup L] [Module ℂ L] [TopologicalSpace L]

def SmallScalars (L : Type*) [AddCommGroup L] [Module ℂ L] [TopologicalSpace L] :=
  ∀ U ∈ 𝓝 (0 : L), ∃ V ∈ 𝓝 (0 : L), ∃ ε > 0, ∀ t : ℂ, ‖t‖ < ε → ∀ x ∈ V, t • x ∈ U

def UnitScalars (L : Type*) [AddCommGroup L] [Module ℂ L] [TopologicalSpace L] :=
  ∀ U ∈ 𝓝 (0 : L), ∃ V ∈ 𝓝 (0 : L), ∀ t : ℂ, ‖t‖ < 1 → ∀ x ∈ V, t • x ∈ U

theorem problem_3_5_107 (small : SmallScalars L) {t : Net D ℂ} {x : Net D L}
    (scalar : Tendsto t atTop (𝓝 0)) (vector : Tendsto x atTop (𝓝 0)) :
    Tendsto (fun i => t i • x i) atTop (𝓝 0) := by
  intro U near
  obtain ⟨V,inner,ε,positive,inside⟩ := small U near
  have bound := Metric.tendsto_nhds.1 scalar ε positive
  simp only [dist_zero_right] at bound
  exact (bound.and (vector.eventually (eventually_mem_set.mpr inner))).mono
    fun i h => inside _ h.1 _ h.2
abbrev NullScalarAction := @problem_3_5_107

theorem problem_3_5_202 (law : BinaryNetLaw (· • ·) (0 : ℂ) (0 : L) (0 : L)) :
    SmallScalars L := by
  intro U near
  obtain ⟨W,scalars,V,vectors,inside⟩ := rectangleOfNetLaw law near
  obtain ⟨r,positive,ball⟩ := Metric.mem_nhds_iff.1 scalars
  exact ⟨V,vectors,r,positive,fun t small => inside t (ball (by simpa [Metric.mem_ball] using small))⟩
abbrev NullActionForcesSmallScalars := @problem_3_5_202

theorem problem_3_5_203_a (unit : UnitScalars L) {t : Net D ℂ} {x : Net D L}
    (scalar : Tendsto t atTop (𝓝 0)) (vector : Tendsto x atTop (𝓝 0)) :
    Tendsto (fun i => t i • x i) atTop (𝓝 0) := by
  apply problem_3_5_107 _ scalar vector
  intro U near
  obtain ⟨V,inner,inside⟩ := unit U near
  exact ⟨V,inner,1,zero_lt_one,inside⟩
abbrev UnitScalarControlSuffices := @problem_3_5_203_a

-- Continuity at zero of multiplication by each fixed scalar added because of Errata Wilansky-013.
theorem problem_3_5_203_b_corrected (small : SmallScalars L)
    (dilations : ∀ a : ℂ, Tendsto (fun x : L => a • x) (𝓝 0) (𝓝 0)) : UnitScalars L := by
  intro U near
  obtain ⟨V,inner,ε,positive,inside⟩ := small U near
  let a := (ε : ℂ)
  have length : ‖a‖ = ε := by simp [a,abs_of_pos positive]
  have nonzero : a ≠ 0 := norm_pos_iff.mp (length.symm ▸ positive)
  refine ⟨_,dilations a⁻¹ inner,fun t small x hx => ?_⟩
  have bound : ‖t*a‖ < ε := by
    rw [norm_mul,length]
    exact mul_lt_of_lt_one_left positive small
  simpa only [← mul_smul,mul_assoc,mul_inv_cancel₀ nonzero,mul_one] using
    inside _ bound (a⁻¹ • x) hx
abbrev UnitControlWithContinuousDilations := @problem_3_5_203_b_corrected
end

theorem problem_3_5_108 {X : Type*} [PseudoMetricSpace X] {S : Set X}
    (dense : Dense S) {u : Net D X} {x : X}
    (limits : ∀ y ∈ S, Tendsto (fun i => dist (u i) y) atTop (𝓝 (dist x y))) :
    Tendsto u atTop (𝓝 x) := by
  apply Metric.tendsto_nhds.2
  intro ε positive
  obtain ⟨y, inBall, inSet⟩ := Metric.dense_iff.1 dense x _ (half_pos positive)
  have upper : dist x y < ε / 2 := by
    rw [dist_comm]
    exact Metric.mem_ball.mp inBall
  filter_upwards [(limits y inSet).eventually (gt_mem_nhds upper)] with i small
  change dist (u i) y < ε / 2 at small
  have triangle := dist_triangle (u i) y x
  rw [dist_comm y x] at triangle
  linarith
abbrev DenseDistancesDetectConvergence := @problem_3_5_108

end Wilansky.TopologyForAnalysis.Chapter03
