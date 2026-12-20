import Lebl.BasicAnalysis2.Chapter10.Criterion
import Mathlib.Analysis.Convex.Measure
import Mathlib.Topology.Order.Bornology
import Mathlib.Topology.Algebra.Support

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter10
open MeasureTheory Set Filter Function
open scoped Topology Classical ENNReal
variable {ι : Type} [Fintype ι] {s t : Set (X ι)} {f g : X ι → ℝ} {a b : X ι}

def p099_l05 {E : Type} [TopologicalSpace E] (s : Set E) (f : E → ℝ) :=
  s ∩ closure (s ∩ support f)
abbrev RelativeSupport := @p099_l05 -- 99:5-9 Close the nonzero locus relative to the given open domain.
def p099_l13 {E : Type} [TopologicalSpace E] (s : Set E) (f : E → ℝ) :=
  IsCompact (RelativeSupport s f)
abbrev CompactIn := @p099_l13 -- 99:13-13 Compactness is required of the relative support itself.

theorem p099_l10 (h : IsOpen s) (f : X ι → ℝ) :
    IsOpen (s \ RelativeSupport s f) ∧
    ∀ x ∈ s \ RelativeSupport s f, ∀ᶠ y in 𝓝 x, f y = 0 := by
  have e : s \ RelativeSupport s f = s \ closure (s ∩ support f) := by
    ext; simp [RelativeSupport,p099_l05]
  rw [e]
  have k : IsOpen (s \ closure (s ∩ support f)) := h.sdiff isClosed_closure
  exact ⟨k,fun _ hx => (k.eventually_mem hx).mono fun y hy =>
    notMem_support.mp fun z => hy.2 (subset_closure ⟨hy.1,z⟩)⟩
abbrev OffSupport := @p099_l10 -- 99:9-12 The relative complement is open and the function vanishes locally there.

theorem exercise_10_1_1 (h : IsOpen s) (k : ContinuousOn f s) (c : CompactIn s f) :
    Continuous (s.indicator f) ∧ HasCompactSupport (s.indicator f) := by
  have sub : support (s.indicator f) ⊆ RelativeSupport s f := by
    intro x hx
    by_cases z : x ∈ s
    · exact ⟨z,subset_closure ⟨z,by simpa [support,z] using hx⟩⟩
    simp [support,z] at hx
  have closed : IsClosed (RelativeSupport s f) := IsCompact.isClosed c
  have ts : tsupport (s.indicator f) ⊆ RelativeSupport s f := closure_minimal sub closed
  refine ⟨continuous_iff_continuousAt.mpr fun x => ?_,
    IsCompact.of_isClosed_subset c isClosed_closure ts⟩
  by_cases z : x ∈ s
  · apply (k.continuousAt (h.mem_nhds z)).congr
    exact (h.eventually_mem z).mono fun _ v => (indicator_of_mem v _).symm
  apply (continuousAt_const (y := (0 : ℝ))).congr
  filter_upwards [closed.isOpen_compl.mem_nhds (show x ∉ RelativeSupport s f from fun w => z w.1)]
    with y hy using (notMem_support.mp fun k => hy (sub k)).symm
abbrev ExtendCompactByZero := @exercise_10_1_1 -- 100:67-75 Extension by zero preserves continuity and compact support.

lemma boxNull (a b : X ι) : volume (frontier (Icc a b)) = 0 :=
  (convex_Icc a b).addHaar_frontier volume
lemma avoids {s : Set (X ι)} (h : volume s = 0) : ∀ᵐ x, x ∉ s := by simpa [ae_iff] using h
lemma localized {s : Set (X ι)} (h : Riemann s f) (n : volume (frontier s) = 0) :
    ∀ᵐ x, x ∈ s → ContinuousAt f x := by
  filter_upwards [regularOfRiemann h,avoids n] with x k z hx
  exact (k hx).continuousAt (mem_interior_iff_mem_nhds.mp
    (by rw [← self_sdiff_frontier]; exact ⟨hx,z⟩))

theorem exercise_10_4_3 (hs : IsCompact s) (h : Limited s f) (c : IsClosed t)
    (n : volume t = 0) (v : ∀ x ∈ s \ t, f x = 0) :
    Riemann s f ∧ RInt s f = 0 := by
  have r : Riemann s f := by
    apply ofRegular hs h
    filter_upwards [avoids n] with x hx u
    refine continuousWithinAt_const.congr_of_eventuallyEq_of_mem (f := fun _ => 0) ?_ u
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (c.isOpen_compl.mem_nhds hx)] with y hy z using v y ⟨hy,z⟩
  refine ⟨r,?_⟩
  rw [bridge r,integral_congr_ae (g := fun _ => 0),integral_zero]
  exact (ae_restrict_iff' hs.measurableSet).mpr ((avoids n).mono fun x z k => v x ⟨k,z⟩)
abbrev ClosedNullSupport := @exercise_10_4_3 -- 121:39-42 A bounded function supported on a closed null subset is integrable with value zero.

theorem exercise_10_1_3 (i : ι) (z : a i = b i) (k : Limited (Icc a b) f) :
    Riemann (Icc a b) f ∧ RInt (Icc a b) f = 0 := by
  apply exercise_10_4_3 isCompact_Icc k isClosed_Icc _ (fun _ hx => False.elim (hx.2 hx.1))
  rw [Real.volume_Icc_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [z])
abbrev FlatRectangle := @exercise_10_1_3 -- 101:5-8 One collapsed direction forces both sums and the integral to vanish.

theorem exercise_10_1_4 (hs : IsCompact s) (i : ι) (z : a i = b i) (k : Limited s f)
    (v : ∀ x ∈ s \ Icc a b, f x = 0) : Riemann s f ∧ RInt s f = 0 := by
  exact exercise_10_4_3 hs k isClosed_Icc (by
    rw [Real.volume_Icc_pi]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [z])) v
abbrev FlatSupport := @exercise_10_1_4 -- 101:9-13 A bounded function concentrated on a flat subbox has zero integral.

theorem exercise_10_1_6 (hs : IsCompact s) (k : Limited s f)
    (v : ∀ x ∈ s \ frontier (Icc a b), f x = 0) : Riemann s f ∧ RInt s f = 0 :=
  exercise_10_4_3 hs k isClosed_frontier (boxNull a b) v
abbrev FacesOnly := @exercise_10_1_6 -- 101:18-24 Boundary values of any inner box alone contribute zero.

theorem p101_l23 [Nonempty ι] (hs : IsCompact s) (k : Limited s f)
    (v : ∀ x ∈ s \ frontier (Icc a b), f x = 0) :
    ∃ g : ι × Bool → X ι → ℝ, (∀ x ∈ s, f x = ∑ j, g j x) ∧
      ∀ j, (∀ x ∈ s, g j x ≠ 0 → x ∈ Icc a b ∧ x j.1 = (if j.2 then a j.1 else b j.1)) ∧
        Riemann s (g j) ∧ RInt s (g j) = 0 := by
  let e := fun j : ι × Bool => if j.2 then a j.1 else b j.1
  have chooseFace (x : X ι) : ∃ j : ι × Bool, x ∈ s → f x ≠ 0 → x ∈ Icc a b ∧ x j.1 = e j := by
    by_cases h : x ∈ s ∧ f x ≠ 0
    · have z : x ∈ frontier (Icc a b) := by by_contra u; exact h.2 (v x ⟨h.1,u⟩)
      have m := frontier_subset_iff_isClosed.mpr isClosed_Icc z
      by_contra p
      apply z.2
      apply interior_maximal (t := OpenBox a b) (s := Icc a b) (fun y hy =>
        ⟨fun i => (hy i trivial).1.le,fun i => (hy i trivial).2.le⟩)
        (isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo)
      intro i _
      refine ⟨lt_of_le_of_ne (m.1 i) fun u => ?_,lt_of_le_of_ne (m.2 i) fun u => ?_⟩
      · exact p ⟨(i,true),fun _ _ => ⟨m,u.symm⟩⟩
      exact p ⟨(i,false),fun _ _ => ⟨m,u⟩⟩
    exact ⟨Classical.arbitrary _,fun u w => (h ⟨u,w⟩).elim⟩
  choose J hJ using chooseFace
  let g := fun j x => if J x = j then f x else 0
  refine ⟨g,fun x _ => by simp [g],fun j => ?_⟩
  have p (x) (hx : x ∈ s) (w : g j x ≠ 0) : x ∈ Icc a b ∧ x j.1 = e j := by
    unfold g at w
    split at w
    · rename_i z; rw [← z]; exact hJ x hx w
    exact (w rfl).elim
  refine ⟨p,exercise_10_1_4 (a := Function.update a j.1 (e j))
    (b := Function.update b j.1 (e j)) hs j.1 (by simp) ?_ ?_⟩
  · obtain ⟨C,c,q⟩ := k
    exact ⟨C,c,fun x hx => by unfold g; split; exact q x hx; simpa using c⟩
  intro x hx
  by_contra u
  obtain ⟨m,w⟩ := p x hx.1 u
  exact hx.2 ⟨fun i => by by_cases t : i = j.1 <;> simp [t,w,m.1 i],
    fun i => by by_cases t : i = j.1 <;> simp [t,w,m.2 i]⟩
abbrev AllocateFaces := @p101_l23 -- 101:23-24 Assign a nonzero point to just one incident face; each summand then lives on a flat subrectangle and has integral zero.

lemma carry (r : Riemann t f) (n : volume (frontier t) = 0) (hs : IsCompact s)
    (v : ∀ x ∈ s \ t, f x = 0) : Riemann s f := by
  obtain ⟨C,l,m⟩ := r.2.1
  apply ofRegular hs
  · refine ⟨C,l,fun x hx => ?_⟩
    by_cases u : x ∈ t
    · exact m x u
    simpa [v x ⟨hx,u⟩] using l
  filter_upwards [localized r n] with x k hx
  by_cases u : x ∈ t
  · exact (k u).continuousWithinAt
  have w : f =ᶠ[𝓝[s] x] fun _ => 0 := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (r.1.isClosed.isOpen_compl.mem_nhds u)] with y hy z
    exact v y ⟨hy,z⟩
  exact continuousWithinAt_const.congr_of_eventuallyEq w (v x ⟨hx,u⟩)

lemma carryValue (r : Riemann t f) (n : volume (frontier t) = 0) (hs : IsCompact s)
    (k : t ⊆ s) (v : ∀ x ∈ s \ t, f x = 0) : Riemann s f ∧ RInt t f = RInt s f := by
  have p := carry r n hs v
  refine ⟨p,?_⟩
  rw [bridge p,bridge r]
  exact (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hs.measurableSet k v).symm

theorem exercise_10_1_7_a (r : Riemann (Icc a b) f) (hs : IsCompact s) (k : Icc a b ⊆ s)
    (v : ∀ x ∈ closure (s \ Icc a b), f x = 0) :
    Riemann s f ∧ RInt (Icc a b) f = RInt s f :=
  carryValue r (boxNull _ _) hs k fun x hx => v x (subset_closure hx)
abbrev ExtensionWithBuffer := @exercise_10_1_7_a -- 101:25-33 First require zero even on the closure of the outside region.

theorem exercise_10_1_7_b (r : Riemann (Icc a b) f) (hs : IsCompact s)
    (v : ∀ x ∈ s \ Icc a b, f x = 0) :
    ∃ g h, f = g + h ∧ (∀ x ∈ closure (s \ Icc a b), g x = 0) ∧
      support h ⊆ frontier (Icc a b) ∧ (Riemann s h ∧ RInt s h = 0) ∧
      Riemann (Icc a b) h ∧ RInt (Icc a b) h = 0 := by
  let h := (frontier (Icc a b)).indicator f
  have z : support h ⊆ frontier (Icc a b) := by
    intro x hx; by_contra k; simp [support,h,k] at hx
  have p (u : Set (X ι)) (hu : IsCompact u) : Riemann u h ∧ RInt u h = 0 := by
    obtain ⟨C,l,m⟩ := r.2.1
    refine exercise_10_1_6 (a := a) (b := b) hu ⟨C,l,fun x _ => ?_⟩
      (fun _ hx => notMem_support.mp fun u => hx.2 (z u))
    by_cases k : x ∈ frontier (Icc a b)
    · have u : x ∈ Icc a b := by simpa [isClosed_Icc.closure_eq] using k.1
      simpa [h,k] using m x u
    simp [h,k,l]
  refine ⟨f-h,h,(sub_add_cancel _ _).symm,?_,z,p s hs,p _ isCompact_Icc⟩
  intro x hx
  have u : x ∈ s := closure_minimal sdiff_subset hs.isClosed hx
  by_cases k : x ∈ Icc a b
  · have w : x ∈ frontier (Icc a b) := by
      rw [frontier_eq_closure_inter_closure]
      exact ⟨subset_closure k,closure_mono (fun _ z => z.2) hx⟩
    simp [h,w]
  simp [h,v x ⟨u,k⟩,indicator]
abbrev PeelBoundary := @exercise_10_1_7_b -- 101:34-40 Split off the inner boundary; its integral on each domain vanishes.

theorem exercise_10_1_7_c (r : Riemann (Icc a b) f) (hs : IsCompact s) (k : Icc a b ⊆ s)
    (v : ∀ x ∈ s \ Icc a b, f x = 0) :
    Riemann s f ∧ RInt (Icc a b) f = RInt s f := by
  obtain ⟨g,h,e,j,_,p,q⟩ := exercise_10_1_7_b r hs v
  have rg : Riemann (Icc a b) g := by
    have w := (proposition_10_1_10 r ((proposition_10_1_10 q.1 q.1 (-1)).1.1) 1).2.1
    simpa [e] using w
  obtain ⟨u,d⟩ := exercise_10_1_7_a rg hs k j
  obtain ⟨l,m⟩ := (proposition_10_1_10 u p.1 1).2
  rw [e]
  exact ⟨l,by rw [show g+h = fun x => g x+h x from rfl,m,
    (proposition_10_1_10 rg q.1 1).2.2,d,p.2,q.2]⟩
abbrev ExtensionByZero := @exercise_10_1_7_c -- 101:41-45 Recombine the buffered extension and boundary term to retain the integral.

theorem exercise_10_1_8 (r : Riemann s f) (p : Riemann t f)
    (n : volume (s ∩ t) = 0) :
    Riemann (s ∪ t) f ∧ RInt (s ∪ t) f = RInt s f + RInt t f := by
  obtain ⟨C,c,h⟩ := r.2.1
  obtain ⟨D,d,k⟩ := p.2.1
  have l : Riemann (s ∪ t) f := by
    apply ofRegular (r.1.union p.1) ⟨max C D,le_max_of_le_left c,fun x hx =>
      hx.elim (fun z => le_max_of_le_left (h x z)) (fun z => le_max_of_le_right (k x z))⟩
    filter_upwards [regularOfRiemann r,regularOfRiemann p] with x u v _
    apply ContinuousWithinAt.union
    · by_cases z : x ∈ s
      · exact u z
      exact continuousWithinAt_of_notMem_closure (by simpa [r.1.isClosed.closure_eq])
    by_cases z : x ∈ t
    · exact v z
    exact continuousWithinAt_of_notMem_closure (by simpa [p.1.isClosed.closure_eq])
  refine ⟨l,?_⟩
  rw [bridge l,bridge r,bridge p]
  exact setIntegral_union₀ n p.1.measurableSet.nullMeasurableSet (integrable r) (integrable p)
abbrev AdjacentBoxes := @exercise_10_1_8 -- 101:46-56 Piecewise integrability and addition across a null overlap.

theorem exercise_10_1_9 (r : Riemann (Icc a b) f) (k : tsupport f ⊆ Icc a b)
    (hs : IsCompact s) (l : tsupport f ⊆ s) : Riemann s f ∧ RInt s f = RInt (Icc a b) f := by
  have u := carry r (boxNull _ _) hs fun _ h =>
    image_eq_zero_of_notMem_tsupport fun z => h.2 (k z)
  refine ⟨u,?_⟩
  rw [bridge r,bridge u, setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hs.measurableSet l
    (fun _ h => image_eq_zero_of_notMem_tsupport h.2),
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc k
    (fun _ h => image_eq_zero_of_notMem_tsupport h.2)]
abbrev MoveSupportBox := @exercise_10_1_9 -- 101:57-66 A single integrating box containing the support suffices for all other such boxes.

theorem proposition_10_1_19 (c : Continuous f) (k : tsupport f ⊆ Icc a b)
    (hs : IsCompact s) (l : tsupport f ⊆ s) : RInt s f = RInt (Icc a b) f :=
  (exercise_10_1_9 (theorem_10_1_15 isCompact_Icc c.continuousOn) k hs l).2
abbrev CompactIntegralIndependent := @proposition_10_1_19 -- 100:31-48 Independence for continuous compactly supported functions.

def p100_l49 (f : X ι → ℝ) := RInt (tsupport f) f
abbrev Whole := @p100_l49 -- 100:49-61 Select the whole-space integral by restricting a containing box to the support.
def Boxed (f : X ι → ℝ) := ∃ a b, tsupport f ⊆ Icc a b ∧ Riemann (Icc a b) f
lemma wholeValue (r : Riemann (Icc a b) f) (k : tsupport f ⊆ Icc a b) :
    Whole f = RInt (Icc a b) f :=
  (exercise_10_1_9 r k (isCompact_Icc.of_isClosed_subset isClosed_closure k) Subset.rfl).2
theorem p100_l62 (h : HasCompactSupport f) (c : Continuous f) : Boxed f := by
  have k (i : ι) := (show IsCompact (tsupport f) from h).image (continuous_apply i)
  choose a u using fun i => (k i).bddBelow
  choose b v using fun i => (k i).bddAbove
  exact ⟨a,b,fun _ hx => ⟨fun i => u i (mem_image_of_mem _ hx),
    fun i => v i (mem_image_of_mem _ hx)⟩,theorem_10_1_15 isCompact_Icc c.continuousOn⟩
abbrev CompactIntegralExists := @p100_l62 -- 100:62-65 A continuous function of compact support has a whole-space integral.

theorem exercise_10_1_12 (T : ℕ → Set (X ι)) (mono : Monotone T) (cover : s = ⋃ n, T n)
    (hs : IsCompact s) (h : Limited s f) (r : ∀ n, Riemann (T n) f)
    (z : ∀ n, volume (frontier (T n)) = 0) :
    Riemann s f ∧ Tendsto (fun n => RInt (T n) f) atTop (𝓝 (RInt s f)) := by
  subst s
  have k : Riemann (⋃ n, T n) f := by
    apply ofRegular hs h
    filter_upwards [ae_all_iff.mpr (fun n => localized (r n) (z n))] with x hx u
    obtain ⟨i,l⟩ := mem_iUnion.mp u
    exact (hx i l).continuousWithinAt
  refine ⟨k,?_⟩
  simp_rw [bridge k,bridge (r _)]
  exact tendsto_setIntegral_of_monotone (fun i => (r i).1.measurableSet) mono (integrable k)
abbrev IncreasingBoxes := @exercise_10_1_12 -- 102:22-34 Exhaustion by nested boxes with null frontiers, as supplied by convexity.

end Lebl.BasicAnalysis2.Chapter10
