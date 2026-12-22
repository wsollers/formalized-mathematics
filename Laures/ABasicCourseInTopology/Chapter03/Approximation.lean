import Laures.ABasicCourseInTopology.Chapter03.Urysohn
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter03
open Set Filter Topology Real
variable {X : Type*} [TopologicalSpace X] {A : Set X}

theorem p059_l32 (h : Separators X) (ha : IsClosed A)
    (f : C(A,ℝ)) {r : ℝ} (hr : 0 < r) (hb : ∀ x, |f x| ≤ r) :
    ∃ g : X → ℝ, UrysohnFunction
        (Subtype.val '' {x : A | f x ≤ -r/3}) (Subtype.val '' {x : A | r/3 ≤ f x}) g ∧
      (∀ x, |(2*r/3) * g x - r/3| ≤ r/3) ∧
      ∀ x : A, |f x - ((2*r/3) * g x - r/3)| ≤ (2/3)*r := by
  have hl := ha.isClosedMap_subtype_val _ (isClosed_le f.continuous (continuous_const (y := -r/3)))
  have hu := ha.isClosedMap_subtype_val _ (isClosed_le (continuous_const (y := r/3)) f.continuous)
  obtain ⟨g,hg⟩ := h _ _ hl hu (by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    have eq : y = x := Subtype.ext he
    subst y
    change f x ≤ -r/3 at hx
    change r/3 ≤ f x at hy
    linarith)
  have hbound (x) : |(2*r/3) * g x - r/3| ≤ r/3 := by
    obtain ⟨l,u⟩ := hg.2.1 x
    rw [abs_le]
    constructor <;> nlinarith
  refine ⟨g,hg,hbound,fun x => ?_⟩
  obtain ⟨l,u⟩ := abs_le.mp (hb x)
  obtain ⟨a,b⟩ := abs_le.mp (hbound x.val)
  by_cases h₀ : f x ≤ -r/3
  · rw [hg.2.2.1 x.val ⟨x,h₀,rfl⟩,abs_le]
    constructor <;> linarith
  by_cases h₁ : r/3 ≤ f x
  · rw [hg.2.2.2 x.val ⟨x,h₁,rfl⟩,abs_le]
    constructor <;> linarith
  rw [abs_le]
  constructor <;> linarith
abbrev ThirdsCorrection := @p059_l32

private abbrev ratio : ℝ := 2/3
private def Approx (f : C(A,ℝ)) (n : ℕ) :=
  {F : C(X,ℝ) // ∀ x : A, |f x - F x| ≤ ratio^n}

private theorem improve (h : Separators X) (ha : IsClosed A) (f : C(A,ℝ)) {n : ℕ}
    (F : Approx f n) :
    ∃ G : C(X,ℝ), (∀ x : X, |G x| ≤ (1/3) * ratio^n) ∧
      ∀ x : A, |f x - (F.val x + G x)| ≤ ratio^(n+1) := by
  let r := ratio^n
  let R : C(A,ℝ) := f - F.val.restrict A
  obtain ⟨g,hg,hb,he⟩ := p059_l32 h ha R (r := r) (by unfold r ratio; positivity) F.property
  let G : C(X,ℝ) := ⟨fun x => (2*r/3) * g x - r/3,
    (continuous_const.mul hg.1).sub continuous_const⟩
  refine ⟨G,fun x => (hb x).trans_eq (by unfold r; ring),fun x => ?_⟩
  have ht : |(f x - F.val x) - G x| ≤ ratio*r := he x
  rw [show f x - (F.val x + G x) = f x - F.val x - G x by ring,
    pow_succ,mul_comm (ratio^n)]
  exact ht

theorem p060_l07 (h : Separators X) (ha : IsClosed A) (f : C(A,ℝ))
    (hb : ∀ x, |f x| ≤ 1) :
    ∃ G : ℕ → C(X,ℝ), (∀ n x, |G n x| ≤ (1/3) * (2/3 : ℝ)^n) ∧
      ∀ n (x : A), |f x - ∑ j ∈ Finset.range n, G j x| ≤ (2/3 : ℝ)^n := by
  let start : Approx f 0 := ⟨0,fun x => by simpa using hb x⟩
  let next (n : ℕ) (F : Approx f n) : Approx f (n+1) :=
    ⟨F.val + (improve h ha f F).choose,(improve h ha f F).choose_spec.2⟩
  let F : ∀ n, Approx f n := Nat.rec (motive := Approx f) start next
  let G := fun n => (improve h ha f (F n)).choose
  refine ⟨G,fun n => (improve h ha f (F n)).choose_spec.1,fun n x => ?_⟩
  have eq (m : ℕ) : ∑ j ∈ Finset.range m, G j x = (F m).val x := by
    induction m with
    | zero => rw [Finset.sum_range_zero]; rfl
    | succ m ih => rw [Finset.sum_range_succ,ih]; rfl
  rw [eq]
  exact (F n).property x
abbrev GeometricCorrections := @p060_l07

theorem p060_l14 (f : C(A,ℝ)) (G : ℕ → C(X,ℝ))
    (hg : ∀ n x, |G n x| ≤ (1/3) * (2/3 : ℝ)^n)
    (he : ∀ n (x : A), |f x - ∑ j ∈ Finset.range n, G j x| ≤ (2/3 : ℝ)^n) :
    let F := fun x => ∑' n, G n x
    TendstoUniformly (fun n x => ∑ j ∈ Finset.range n, G j x) F atTop ∧
      Continuous F ∧ ∀ x : A, F x = f x := by
  have hs := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 2/3)
    (by norm_num : (2/3 : ℝ) < 1)).mul_left (1/3 : ℝ)
  have hn : ∀ n x, ‖G n x‖ ≤ (1/3) * (2/3 : ℝ)^n := by simpa [Real.norm_eq_abs] using hg
  have ht := tendstoUniformly_tsum_nat (f := fun n x => G n x) hs hn
  refine ⟨ht,continuous_tsum (fun n => (G n).continuous) hs hn,fun x => ?_⟩
  apply tendsto_nhds_unique (ht.tendsto_at x.val)
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2/3) (by norm_num))
    (fun _ => dist_nonneg) (fun n => ?_)
  rw [dist_comm,Real.dist_eq]
  exact he n x
abbrev UniformExtensionSeries := @p060_l14

def p060_l18 : ℝ ≃ₜ ↥(Ioo (-(π/2)) (π/2)) := Real.tanOrderIso.symm.toHomeomorph
abbrev ArctangentChart := p060_l18

theorem p060_l21 (h : Separators X) (ha : IsClosed A) (f : C(A,ℝ)) :
    ∃ F : C(X,ℝ), (∀ x, |F x| ≤ 1) ∧
      ∀ x : A, F x = (2/π)*arctan (f x) ∧ |F x| < 1 := by
  let u : C(A,ℝ) := ⟨fun x => (2/π)*arctan (f x),
    continuous_const.mul (Real.continuous_arctan.comp f.continuous)⟩
  have hu (x) : |u x| < 1 := by
    change |(2/π) * arctan (f x)| < 1
    rw [abs_mul,abs_of_pos (by positivity : (0 : ℝ) < 2/π),div_mul_eq_mul_div,div_lt_iff₀ pi_pos]
    linarith [abs_lt.mpr (arctan_mem_Ioo (f x))]
  obtain ⟨G,hg,he⟩ := p060_l07 h ha u (fun x => (hu x).le)
  obtain ⟨_,hc,eq⟩ := p060_l14 u G hg he
  let F := fun x => ∑' n, G n x
  refine ⟨⟨fun x => max (-1) (min 1 (F x)),continuous_const.max (continuous_const.min hc)⟩,
    fun x => abs_le.mpr ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩,fun x => ?_⟩
  change max (-1) (min 1 (F x)) = u x ∧ |max (-1) (min 1 (F x))| < 1
  obtain ⟨l,r⟩ := abs_lt.mp (hu x)
  rw [show F x = u x from eq x,min_eq_right r.le,max_eq_right l.le]
  exact ⟨rfl,hu x⟩
abbrev BoundedChartExtension := @p060_l21

theorem p060_l24 (h : Separators X) (ha : IsClosed A) (f : C(A,ℝ)) (F : C(X,ℝ))
    (hb : ∀ x, |F x| ≤ 1) (he : ∀ x : A, F x = (2/π)*arctan (f x) ∧ |F x| < 1) :
    ∃ G, UrysohnFunction {x | |F x| = 1} A G ∧
      Continuous (fun x => tan (π/2 * G x * F x)) ∧
      ∀ x : A, tan (π/2 * G x * F x) = f x := by
  obtain ⟨G,hg⟩ := h _ A (isClosed_eq F.continuous.abs continuous_const) ha
    (Set.disjoint_left.mpr fun x hx hA => (he ⟨x,hA⟩).2.ne hx)
  refine ⟨G,hg,?_,fun x => ?_⟩
  · apply Real.continuousOn_tan_Ioo.comp_continuous
      ((continuous_const.mul hg.1).mul F.continuous)
    intro x
    apply abs_lt.mp
    change |π/2 * G x * F x| < π/2
    rw [mul_assoc,abs_mul,abs_of_pos (by positivity : 0 < π/2)]
    apply mul_lt_of_lt_one_right (by positivity)
    by_cases e : |F x| = 1
    · simp [hg.2.2.1 x e]
    · rw [abs_mul,abs_of_nonneg (hg.2.1 x).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hg.2.1 x).2).trans_lt
        (lt_of_le_of_ne (hb x) e)
  · rw [hg.2.2.2 x x.property,(he x).1,show π/2 * 1 * (2/π * arctan (f x)) =
        arctan (f x) by field_simp [Real.pi_ne_zero],Real.tan_arctan]
abbrev EndpointDamping := @p060_l24

end Laures.ABasicCourseInTopology.Chapter03
