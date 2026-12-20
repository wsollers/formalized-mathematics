import Lebl.GuideToCultivatingComplexAnalysis.Chapter09.Runge
import Lebl.GuideToCultivatingComplexAnalysis.Chapter06.Ascoli

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter09
open Set Filter Metric OnePoint Chapter01 Chapter03 Chapter04 Chapter06
open scoped Topology Polynomial
variable {U V K L : Set ℂ} {S : Set RiemannSphere} {f : ℂ → ℂ}

def retained (U K : Set ℂ) :=
  ⋃ y ∈ outside U, connectedComponentIn (outside K) y
def fill (U K : Set ℂ) := planePart (retained U K)ᶜ

lemma outsideAnti (m : K ⊆ U) : outside U ⊆ outside K :=
  compl_subset_compl.mpr (image_mono m)

lemma retainedSub : retained U K ⊆ outside K :=
  iUnion₂_subset fun _ _ => connectedComponentIn_subset _ _

lemma retainedAll (s : K ⊆ U) : outside U ⊆ retained U K :=
  fun y h => mem_iUnion₂.mpr ⟨y,h,mem_connectedComponentIn (outsideAnti s h)⟩

lemma fillContains : K ⊆ fill U K :=
  fun _ hz h => (finiteOutside.mp (retainedSub h)) hz

lemma fillSub (s : K ⊆ U) : fill U K ⊆ U :=
  fun z hz => by_contra fun h => hz (retainedAll s (finiteOutside.mpr h))

lemma outsideFill (s : K ⊆ U) : outside (fill U K) = retained U K := by
  ext x
  cases x using OnePoint.rec with
  | infty => exact iff_of_true infinityOutside (retainedAll s infinityOutside)
  | coe z => exact finiteOutside.trans not_not

theorem p213_l31 (k : IsCompact K) (s : K ⊆ U) :
    IsCompact (fill U K) ∧ meets (fill U K) (outside U) := by
  have o : IsOpen (retained U K) :=
    isOpen_iUnion fun _ => isOpen_iUnion fun _ => sphereComponentOpen (outsideOpen k) _
  refine ⟨planeCompact o.isClosed_compl.isCompact (fun n => n (retainedAll s infinityOutside)),?_⟩
  unfold meets
  rw [outsideFill s]
  intro x hx
  obtain ⟨y,hy,b⟩ := mem_iUnion₂.mp hx
  exact ⟨y,hy,isPreconnected_connectedComponentIn.subset_connectedComponentIn b
    (fun _ t => mem_iUnion₂.mpr ⟨y,hy,t⟩) (mem_connectedComponentIn (outsideAnti s hy))⟩
abbrev RelativeFilling := @p213_l31

theorem p213_l33 (k : IsCompact K) (e : K ⊆ interior L) : fill U K ⊆ interior (fill U L) := by
  intro z hz
  by_cases j : z ∈ K
  · exact interior_mono fillContains (e j)
  let D := connectedComponentIn (outside K) (finPt z)
  refine mem_interior_iff_mem_nhds.mpr (mem_of_superset
    ((sphereComponentOpen (outsideOpen k) (finPt z)).preimage OnePoint.continuous_coe
      |>.mem_nhds (mem_connectedComponentIn (finiteOutside.mpr j) :
        z ∈ finPt ⁻¹' D)) ?_)
  intro w hw r
  obtain ⟨y,hy,t⟩ := mem_iUnion₂.mp r
  have m := connectedComponentIn_mono y (outsideAnti (e.trans interior_subset)) t
  apply hz
  refine mem_iUnion₂.mpr ⟨y,hy,?_⟩
  rw [connectedComponentIn_eq m,← connectedComponentIn_eq (show finPt w ∈ D from hw)]
  exact mem_connectedComponentIn (finiteOutside.mpr j)
abbrev RelativeFillingNesting := @p213_l33

structure Exhausts (U : Set ℂ) (E : ℕ → Set ℂ) : Prop where
  compact : ∀ n, IsCompact (E n)
  sub : ∀ n, E n ⊆ U
  nested : ∀ n, E n ⊆ interior (E (n+1))
  cover : (⋃ n, E n) = U
  capture : ∀ L ⊆ U, IsCompact L → ∃ n, L ⊆ E n
  hits : ∀ n, meets (E n) (outside U)

lemma Exhausts.mono {E} (a : Exhausts U E) : Monotone E :=
  monotone_nat_of_le_succ fun n => (a.nested n).trans interior_subset

theorem lemma_9_2_5 (o : IsOpen U) : ∃ E, Exhausts U E := by
  obtain ⟨E,k,t,u,l⟩ := lemma_6_1_7 o
  have h (n) : E n ⊆ U := u ▸ subset_iUnion E n
  refine ⟨fun n => fill U (E n),fun n => (p213_l31 (k n) (h n)).1,
    fun n => fillSub (h n),fun n => p213_l33 (k n) (t n),
    Subset.antisymm (iUnion_subset fun n => fillSub (h n)) ?_,?_,
    fun n => (p213_l31 (k n) (h n)).2⟩
  · exact u.ge.trans (iUnion_mono (fun n => (fillContains : E n ⊆ fill U (E n))))
  intro A s c
  obtain ⟨n,m⟩ := l A s c
  exact ⟨n,m.trans fillContains⟩
abbrev RungeExhaustion := @lemma_9_2_5

lemma meetsTrans (s : K ⊆ U) (l : meets K (outside U)) (h : meets U S) : meets K S := by
  intro x hx
  obtain ⟨y,hy,j⟩ := l x hx
  obtain ⟨z,hz,b⟩ := h y hy
  exact ⟨z,hz,by rw [connectedComponentIn_eq j]; exact connectedComponentIn_mono _ (outsideAnti s) b⟩

theorem exercise_9_2_2 (o : IsOpen U) (s : S ⊆ outside U) (m : meets U (closure S))
    (d : DifferentiableOn ℂ f U) :
    ∃ R : ℕ → ℂ → ℂ, (∀ n, Rat S (R n)) ∧ CompactLimit R f U := by
  obtain ⟨E,e⟩ := lemma_9_2_5 o
  have a (n) : meets (E n) S := by
    intro x hx
    obtain ⟨y,hy,j⟩ := meetsTrans (e.sub n) (e.hits n) m x hx
    obtain ⟨z,t,v⟩ := mem_closure_iff_nhds.mp hy _
      ((sphereComponentOpen (outsideOpen (e.compact n)) x).mem_nhds j)
    exact ⟨z,v,t⟩
  choose R b t using fun n => theorem_9_2_3 o (e.compact n) (e.sub n) d
    (s.trans (outsideAnti (e.sub n))) (a n) (1/(n+1)) (by positivity)
  refine ⟨R,b,fun L l k => Metric.tendstoUniformlyOn_iff.mpr fun ε v => ?_⟩
  obtain ⟨N,h⟩ := e.capture L l k
  filter_upwards [eventually_ge_atTop N,tendsto_one_div_add_atTop_nhds_zero_nat.eventually
    (gt_mem_nhds v)] with n hn j
  exact fun z hz => (t n z (e.mono hn (h hz))).trans j
abbrev RungeWithDensePoleChoices := @exercise_9_2_2

theorem corollary_9_2_6 (o : IsOpen U) (s : S ⊆ outside U) (m : meets U S)
    (d : DifferentiableOn ℂ f U) :
    ∃ R : ℕ → ℂ → ℂ, (∀ n, Rat S (R n)) ∧ CompactLimit R f U :=
  exercise_9_2_2 o s (fun x h => by
    obtain ⟨y,i,j⟩ := m x h; exact ⟨y,subset_closure i,j⟩) d
abbrev OpenRunge := @corollary_9_2_6

theorem exercise_9_2_3 (o : IsOpen U) (v : IsOpen V) (l : U ⊆ V)
    (m : meets U (outside V)) (d : DifferentiableOn ℂ f U) :
    ∃ F : ℕ → ℂ → ℂ, (∀ n, DifferentiableOn ℂ (F n) V) ∧ CompactLimit F f U := by
  obtain ⟨F,b,t⟩ := corollary_9_2_6 o (outsideAnti l) m d
  exact ⟨F,fun n => ratDiff Subset.rfl (b n),t⟩
abbrev ApproximationFromLargerOpenSet := @exercise_9_2_3

theorem p209_l25 (o : IsOpen U) (h : IsConnected (outside U)) (d : DifferentiableOn ℂ f U) :
    ∃ P : ℕ → ℂ[X], CompactLimit (fun n z => (P n).eval z) f U := by
  have m : meets U {∞} := fun x hx =>
    ⟨∞,rfl,h.isPreconnected.subset_connectedComponentIn hx Subset.rfl infinityOutside⟩
  obtain ⟨F,b,t⟩ := corollary_9_2_6 o (singleton_subset_iff.mpr infinityOutside) m d
  choose P j using fun n => p209_l23.mp (b n)
  exact ⟨P,by rwa [show (fun n z => (P n).eval z) = F from (funext j).symm]⟩
abbrev PolynomialRunge := @p209_l25

end Lebl.GuideToCultivatingComplexAnalysis.Chapter09
