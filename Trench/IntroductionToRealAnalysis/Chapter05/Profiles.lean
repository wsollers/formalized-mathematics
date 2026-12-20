import Trench.IntroductionToRealAnalysis.Chapter05.Convergence

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter05
open Set Filter Metric
open scoped Topology

theorem coord {n : ℕ} (i : Fin n) : Continuous (fun x : E n => x i) :=
  PiLp.continuous_apply 2 _ i

theorem continuous_piLp {n : ℕ} {X : Type*} [TopologicalSpace X] {g : X → E n} :
    Continuous g ↔ ∀ i, Continuous (fun x => g x i) := by
  refine ⟨fun c i => (coord i).comp c,fun h => ?_⟩
  exact (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp (continuous_pi h)

private theorem box {n : ℕ} (J : Set (Fin n)) {r : ℝ} (p : 0 < r) :
    let U := {x : E n | ∀ i ∈ J, |x i| < r}
    let K := {x : E n | ∀ i ∈ J, |x i| ≤ r}
    IsOpen U ∧ closure U = K ∧ interior K = U := by
  intro U K
  have o : IsOpen U := by
    simp only [U,setOf_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun _ =>
      isOpen_lt (coord i).abs continuous_const
  have c : IsClosed K := by
    simp only [K,setOf_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_le (coord i).abs continuous_const
  have a : U ⊆ K := fun _ h i hi => (h i hi).le
  refine ⟨o,Subset.antisymm (closure_minimal a c) ?_,Subset.antisymm ?_ (interior_maximal a o)⟩
  · intro x hx
    have t : Tendsto (fun t : ℝ => t • x) (𝓝[<] 1) (𝓝 x) := by
      simpa [Pi.smul_def] using! (tendsto_nhdsWithin_of_tendsto_nhds
        (continuous_id.smul (continuous_const (y := x)) |>.tendsto (1:ℝ)) (s := Iio 1))
    apply mem_closure_of_tendsto t
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (lt_mem_nhds zero_lt_one)] with t ht h
    intro i hi; change |t*x i| < r
    rw [abs_mul,abs_of_pos h]
    exact (mul_le_mul_of_nonneg_left (hx i hi) h.le).trans_lt (mul_lt_of_lt_one_left p ht)
  · intro x hx i hi
    have m := (interior_subset hx : x ∈ K) i hi
    refine lt_of_le_of_ne m ?_
    intro e
    have t : Tendsto (fun t : ℝ => t • x) (𝓝[>] 1) (𝓝 x) := by
      simpa [Pi.smul_def] using! ((continuous_id.smul (continuous_const (y := x))).tendsto (1:ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Ioi 1))
    obtain ⟨s,hs,hk⟩ := Filter.nonempty_of_mem (inter_mem self_mem_nhdsWithin
      (t (mem_interior_iff_mem_nhds.mp hx)))
    have g : |s*x i| ≤ r := hk i hi
    rw [abs_mul,abs_of_pos (zero_lt_one.trans hs),e] at g
    exact (lt_mul_of_one_lt_left p hs).not_ge g

def puncturedSquare := {x : E 2 | x ≠ 0 ∧ |x 0| < 1 ∧ |x 1| ≤ 1}

theorem example_5_1_6 :
    let U := {x : E 2 | ∀ i, |x i| < 1}
    let K := {x : E 2 | ∀ i, |x i| ≤ 1}
    interior puncturedSquare = U \ {0} ∧ closure puncturedSquare = K ∧
    frontier puncturedSquare = K \ (U \ {0}) ∧ interior puncturedSquareᶜ = Kᶜ ∧
    derivedSet puncturedSquare = K ∧ puncturedSquare ∈ 𝓝[≠] 0 ∧
    0 ∉ derivedSet puncturedSquareᶜ ∧ ¬IsOpen puncturedSquare ∧ ¬IsClosed puncturedSquare := by
  intro U K
  obtain ⟨o,c,i⟩ : IsOpen U ∧ closure U = K ∧ interior K = U := by
    simpa [U,K] using box (n := 2) univ zero_lt_one
  have a : U \ {0} ⊆ puncturedSquare := fun _ h => ⟨h.2,h.1 0,(h.1 1).le⟩
  have b : puncturedSquare ⊆ K := by
    intro x hx j; fin_cases j; exact hx.2.1.le; exact hx.2.2
  have u : U ∈ 𝓝 (0:E 2) := o.mem_nhds (by simp [U])
  have d : puncturedSquare ∈ 𝓝[≠] 0 :=
    mem_of_superset (inter_mem (mem_nhdsWithin_of_mem_nhds u) self_mem_nhdsWithin) a
  have e : interior puncturedSquare = U \ {0} :=
    Subset.antisymm (fun x hx => ⟨i ▸ interior_mono b hx,(interior_subset hx).1⟩)
      (interior_maximal a (o.sdiff isClosed_singleton))
  have lim : U ⊆ derivedSet puncturedSquare := by
    intro x hx; apply accPt_iff_nhds.mpr
    intro V hv
    have h : puncturedSquare ∈ 𝓝[≠] x := by
      by_cases z : x = 0
      · exact z.symm ▸ d
      exact mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp (e.symm ▸ ⟨hx,z⟩))
    exact Filter.nonempty_of_mem (inter_mem (inter_mem (mem_nhdsWithin_of_mem_nhds hv) h) self_mem_nhdsWithin :
      V ∩ puncturedSquare ∩ {x}ᶜ ∈ 𝓝[≠] x)
  have k : K ⊆ derivedSet puncturedSquare := c ▸ closure_minimal lim (isClosed_derivedSet _)
  have l : closure puncturedSquare = K :=
    Subset.antisymm (closure_minimal b (c ▸ isClosed_closure)) (k.trans (derivedSet_subset_closure _))
  refine ⟨e,l,by rw [frontier,l,e],by rw [interior_compl,l],
    Subset.antisymm ((derivedSet_subset_closure _).trans l.subset) k,d,?_,?_,?_⟩
  · intro h; obtain ⟨y,⟨hy,hn⟩,ny⟩ := accPt_iff_nhds.mp h U u
    exact hn (a ⟨hy,ny⟩)
  · intro g
    have m := g.interior_eq.symm.trans e
    have z : (!₂[0,1] : E 2) ∈ puncturedSquare := by
      exact ⟨fun h => by have := congrArg (fun p : E 2 => p 1) h; norm_num at this,
        by norm_num,by norm_num⟩
    have := (m.subset z).1 1; norm_num at this
  · intro g; exact (g.closure_subset (l.symm.subset (by simp [K] : (0:E 2) ∈ K))).1 rfl

theorem exercise_5_1_11_a :
    let U := {x : E 4 | ∀ i : Fin 4, i ≠ 3 → |x i| < 3}
    let K := {x : E 4 | ∀ i : Fin 4, i ≠ 3 → |x i| ≤ 3}
    frontier U = K \ U ∧ closure U = K ∧ interior U = U ∧
    interior Uᶜ = {x | ∃ i : Fin 4, i ≠ 3 ∧ 3 < |x i|} := by
  intro U K
  obtain ⟨o,c,_⟩ := box (n := 4) {i | i ≠ 3} (by norm_num : (0:ℝ)<3)
  change IsOpen U at o; change closure U = K at c
  exact ⟨by rw [frontier,c,o.interior_eq],c,o.interior_eq,by rw [interior_compl,c]; ext; simp [K]⟩

private theorem flat {n : ℕ} (i : Fin n) {a : ℝ} {D : Set (E n)}
    (h : ∀ x ∈ D, x i = a) : interior D = ∅ := by
  apply eq_empty_of_forall_notMem; intro x hx
  have f := (PiLp.isOpenMap_apply (p := 2) (β := fun _ : Fin n => ℝ) i) (interior D) isOpen_interior
  have m : {a} ∈ 𝓝 a := mem_of_superset (f.mem_nhds
    ⟨x,hx,h x (interior_subset hx)⟩) (by rintro _ ⟨y,hy,rfl⟩; exact h y (interior_subset hy))
  obtain ⟨y,hy,hne⟩ := Filter.nonempty_of_mem (inter_mem (mem_nhdsWithin_of_mem_nhds m)
    self_mem_nhdsWithin : {a} ∩ {a}ᶜ ∈ 𝓝[≠] a)
  exact hne hy

theorem exercise_5_1_11_b :
    let S := {p : E 3 | p 2 = 1 ∧ p 0 ^ 2 + p 1 ^ 2 ≤ 1}
    frontier S = S ∧ closure S = S ∧ interior S = ∅ ∧
    interior Sᶜ = {p | p 2 ≠ 1 ∨ 1 < p 0 ^ 2 + p 1 ^ 2} := by
  intro S
  have c : IsClosed S := (isClosed_eq (coord 2) continuous_const).inter
    (isClosed_le (((coord 0).pow 2).add ((coord 1).pow 2)) continuous_const)
  have e : interior S = ∅ := flat 2 (a := 1) fun _ h => h.1
  refine ⟨by simp [frontier,c.closure_eq,e],c.closure_eq,e,?_⟩
  rw [interior_compl,c.closure_eq]; ext; simp [S,not_and_or,imp_iff_not_or]

theorem exercise_5_1_12_a :
    let S := {p : E 4 | 0 < |p 0| ∧ p 1 < 1 ∧ p 2 ≠ -2}
    IsOpen S ∧ ¬IsClosed S := by
  intro S
  have o : IsOpen S := (isOpen_lt continuous_const (coord 0).abs).inter
    ((isOpen_lt (coord 1) continuous_const).inter (isClosed_eq (coord 2) continuous_const).isOpen_compl)
  have a : S.Nonempty := ⟨!₂[1,0,0,0],by norm_num [S]; change (0:ℝ) ≠ _; norm_num⟩
  refine ⟨o,fun c => ?_⟩
  have e : (0:E 4) ∈ S := (exercise_5_1_21 a ⟨c,o⟩).symm ▸ mem_univ _
  simp [S] at e

theorem exercise_5_1_12_b :
    let S := {p : E 4 | p 0 = 1 ∧ p 2 ≠ -4}
    ¬IsOpen S ∧ ¬IsClosed S := by
  intro S
  constructor
  · intro o; have e := o.interior_eq.symm.trans (flat 0 (a := 1) (fun _ h => h.1))
    exact (show S.Nonempty from ⟨!₂[1,0,0,0],by norm_num [S]; change (0:ℝ) ≠ _; norm_num⟩).ne_empty e
  · intro c
    let f := fun t : ℝ => (!₂[1,0,t,0] : E 4)
    have cf : Continuous f := by
      change Continuous (fun t : ℝ => WithLp.toLp 2 ![(1:ℝ),0,t,0])
      apply (PiLp.continuous_toLp 2 _).comp
      apply continuous_pi; intro i; fin_cases i <;> simp <;> fun_prop
    have k : f (-4) ∈ S := c.mem_of_tendsto (cf.continuousWithinAt (s := {(-4:ℝ)}ᶜ) (x := -4))
      (by filter_upwards [self_mem_nhdsWithin] with t ht using ⟨rfl,ht⟩)
    exact k.2 rfl

theorem exercise_5_1_12_c :
    let S := {p : E 4 | p 0 = 1 ∧ p 1 ∈ Icc (-3) 1 ∧ p 3 = -5}
    IsClosed S ∧ ¬IsOpen S := by
  intro S
  refine ⟨(isClosed_eq (coord 0) continuous_const).inter
    ((isClosed_Icc.preimage (coord 1)).inter (isClosed_eq (coord 3) continuous_const)),fun o => ?_⟩
  have a : S.Nonempty := ⟨!₂[1,0,0,-5],by norm_num [S]; rfl⟩
  exact a.ne_empty (o.interior_eq.symm.trans (flat 0 (a := 1) fun _ h => h.1))

abbrev PuncturedSquareProfile := @example_5_1_6 -- 299:35-300:15
abbrev ThreeConstrainedCoordinates := @exercise_5_1_11_a -- 310:20-25
abbrev DiskInSpace := @exercise_5_1_11_b -- 310:26-28
abbrev StrictCoordinateRestrictions := @exercise_5_1_12_a -- 310:31-36
abbrev SlitHyperplane := @exercise_5_1_12_b -- 310:37-39
abbrev ClosedCoordinateRestrictions := @exercise_5_1_12_c -- 310:40-42

end Trench.IntroductionToRealAnalysis.Chapter05
