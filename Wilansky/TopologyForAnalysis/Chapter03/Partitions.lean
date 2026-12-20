import Wilansky.TopologyForAnalysis.Chapter03.Nets
import Mathlib.Topology.ContinuousMap.Basic

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter03
open Set Filter Topology
open scoped Classical

abbrev Segment := Icc (0 : ℝ) 1
def leftEnd : Segment := ⟨0,le_rfl,zero_le_one⟩
def rightEnd : Segment := ⟨1,zero_le_one,le_rfl⟩
def adjacent (points : Finset Segment) (a b : Segment) :=
  a ∈ points ∧ b ∈ points ∧ a < b ∧ ∀ c ∈ points, a < c → b ≤ c

abbrev p062_l38 := {points : Finset Segment // leftEnd ∈ points ∧ rightEnd ∈ points}
abbrev IntervalPartition := p062_l38

instance : Nonempty IntervalPartition := ⟨⟨{leftEnd,rightEnd},by simp⟩⟩
instance : IsDirectedOrder IntervalPartition := by
  constructor
  intro P Q
  exact ⟨⟨P.val ∪ Q.val,Finset.mem_union_left _ P.property.1,
    Finset.mem_union_left _ P.property.2⟩,Finset.subset_union_left,Finset.subset_union_right⟩

def p062_l39 (f : Segment → ℝ) (P : IntervalPartition) (tag : Segment → Segment → Segment) :=
  ∑ pair ∈ (P.val ×ˢ P.val).filter (fun pair => adjacent P.val pair.1 pair.2),
    (pair.2.val - pair.1.val) * f (tag pair.1 pair.2)
abbrev TaggedRiemannSum := p062_l39

def validTags (P : IntervalPartition) (tag : Segment → Segment → Segment) :=
  ∀ a b, adjacent P.val a b → tag a b ∈ Icc a b

def riemannValue (f : Segment → ℝ) (value : ℝ) :=
  ∀ ε > 0, ∃ δ > 0, ∀ P : IntervalPartition,
    (∀ a b, adjacent P.val a b → b.val - a.val < δ) →
    ∀ tag, validTags P tag → |TaggedRiemannSum f P tag - value| < ε

theorem problem_3_4_202 {f : Segment → ℝ} (_bounded : ∃ M, ∀ x, |f x| ≤ M)
    {value : ℝ} (integrable : riemannValue f value)
    (tags : IntervalPartition → Segment → Segment → Segment)
    (valid : ∀ P, validTags P (tags P)) :
    Tendsto (fun P => TaggedRiemannSum f P (tags P)) atTop (𝓝 value) := by
  apply Metric.tendsto_nhds.2
  intro ε positive
  obtain ⟨δ,scale,control⟩ := integrable ε positive
  obtain ⟨centers,_,finite,cover⟩ :=
    Metric.finite_cover_balls_of_compact (isCompact_univ (X := Segment)) (half_pos scale)
  let P : IntervalPartition := ⟨insert leftEnd (insert rightEnd finite.toFinset),by simp⟩
  filter_upwards [eventually_ge_atTop P] with Q refines
  rw [Real.dist_eq]
  refine control Q ?_ _ (valid Q)
  rintro a b ⟨_,_,_,emptyGap⟩
  let mid : Segment := ⟨(a.val+b.val)/2,by
    constructor <;> linarith [a.property.1,a.property.2,b.property.1,b.property.2]⟩
  obtain ⟨c,member,close⟩ := mem_iUnion₂.1 (cover (mem_univ mid))
  have inQ : c ∈ Q.val := (show P.val ⊆ Q.val from refines)
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (finite.mem_toFinset.2 member)))
  have bounds : |(a.val+b.val)/2 - c.val| < δ/2 := by
    rw [← Real.dist_eq]; exact close
  by_contra! wide
  have between : a.val < c.val ∧ c.val < b.val := by
    constructor <;> linarith [(abs_lt.mp bounds).1,(abs_lt.mp bounds).2]
  exact between.2.not_ge (emptyGap c inQ between.1)
abbrev RefinementSumsTendToIntegral := @problem_3_4_202

def midpointOf (a b : Segment) : Segment := ⟨(a.val+b.val)/2,by
  constructor <;> linarith [a.property.1,a.property.2,b.property.1,b.property.2]⟩

def p062_l43 (saw : Finset Segment → C(Segment,ℝ)) :=
  (∀ P, ∀ a ∈ P, saw P a = 0) ∧
    ∀ P a b, adjacent P a b → saw P (midpointOf a b) = 1
abbrev SawtoothValues := p062_l43

def tent (a b x : Segment) : ℝ :=
  max 0 (1 - |2*x.val - a.val - b.val| / (b.val-a.val))

def gaps (P : Finset Segment) :=
  (P ×ˢ P).filter fun pair => adjacent P pair.1 pair.2

def p062_l43_graph (P : Finset Segment) : C(Segment,ℝ) where
  toFun x := ∑ pair ∈ gaps P, tent pair.1 pair.2 x
  continuous_toFun := by
    apply continuous_finsetSum
    intro pair _
    unfold tent
    fun_prop
abbrev SawtoothGraph := p062_l43_graph

theorem tentOutside {a b x : Segment} (ordered : a < b) (outside : x ≤ a ∨ b ≤ x) :
    tent a b x = 0 := by
  apply max_eq_left
  apply sub_nonpos.mpr
  rw [le_div_iff₀ (sub_pos.mpr (show a.val < b.val from ordered)),one_mul]
  rcases outside with left | right
  · exact le_trans (by linarith [show x.val ≤ a.val from left]) (neg_le_abs _)
  · exact le_trans (by linarith [show b.val ≤ x.val from right]) (le_abs_self _)

theorem p062_l44 : SawtoothValues SawtoothGraph := by
  constructor
  · intro P x member
    change ∑ pair ∈ gaps P, tent pair.1 pair.2 x = 0
    apply Finset.sum_eq_zero
    intro pair gap
    obtain ⟨_,_,ordered,empty⟩ := (Finset.mem_filter.1 gap).2
    exact tentOutside ordered ((le_or_gt x pair.1).imp_right (empty x member))
  · rintro P a b ⟨first,last,ordered,empty⟩
    let mid := midpointOf a b
    have before : a < mid := show a.val < (a.val+b.val)/2 by
      linarith [show a.val < b.val from ordered]
    have after : mid < b := show (a.val+b.val)/2 < b.val by
      linarith [show a.val < b.val from ordered]
    change ∑ pair ∈ gaps P, tent pair.1 pair.2 mid = 1
    rw [Finset.sum_eq_single (a,b)]
    · have center : 2 * mid.val - a.val - b.val = 0 := by
        change 2 * ((a.val+b.val)/2) - a.val - b.val = 0
        ring
      simp [tent,center]
    · rintro ⟨c,d⟩ gap different
      obtain ⟨left,right,law,clear⟩ := (Finset.mem_filter.1 gap).2
      apply tentOutside law
      rcases lt_trichotomy a c with earlier | rfl | later
      · exact Or.inl (after.le.trans (empty c left earlier))
      · exact (different (Prod.ext rfl (le_antisymm (clear b last ordered) (empty d right law)))).elim
      · exact Or.inr ((clear a first later).trans before.le)
    · exact fun absent => (absent (Finset.mem_filter.2
        ⟨Finset.mem_product.2 ⟨first,last⟩,first,last,ordered,empty⟩)).elim
abbrev SawtoothVerticesAndPeaks := p062_l44

theorem problem_3_4_203_a {saw : Finset Segment → C(Segment,ℝ)} (values : SawtoothValues saw)
    (x : Segment) : Tendsto (fun P => saw P x) atTop (𝓝 0) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop ({x} : Finset Segment)] with P later
  exact (values.1 P x (later (Finset.mem_singleton_self x))).symm
abbrev SawtoothPointwiseNull := @problem_3_4_203_a

theorem problem_3_4_203_b {saw : Finset Segment → C(Segment,ℝ)} (values : SawtoothValues saw) :
    ¬ TendstoUniformly (fun P x => saw P x) (fun _ => 0) atTop := by
  intro uniform
  obtain ⟨P,small,ends⟩ := ((Metric.tendstoUniformly_iff.1 uniform 1 zero_lt_one).and
    (eventually_ge_atTop ({leftEnd,rightEnd} : Finset Segment))).exists
  have nonempty : (P.filter (leftEnd < ·)).Nonempty :=
    ⟨rightEnd,Finset.mem_filter.2 ⟨ends (by simp),show (0 : ℝ) < 1 from zero_lt_one⟩⟩
  obtain ⟨b,positive,least⟩ := Finset.exists_min_image _ id nonempty
  have neighbors : adjacent P leftEnd b := ⟨ends (by simp),(Finset.mem_filter.1 positive).1,
    (Finset.mem_filter.1 positive).2,fun c inside larger => least c (Finset.mem_filter.2 ⟨inside,larger⟩)⟩
  have bound := small (midpointOf leftEnd b)
  rw [values.2 _ _ _ neighbors] at bound
  norm_num [Real.dist_eq] at bound
abbrev SawtoothNotUniformlyNull := @problem_3_4_203_b

end Wilansky.TopologyForAnalysis.Chapter03
