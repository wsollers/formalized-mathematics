import Trench.IntroductionToRealAnalysis.Chapter01.RealTopology

/-! §1.3. Interval computations via the two closures of a cut. -/

namespace Trench.IntroductionToRealAnalysis.Chapter01

noncomputable section
open Set Filter Topology

def radii (S : Set ℝ) (x : ℝ) := {r : ℝ | 0 < r ∧ Ioo (x-r) (x+r) ⊆ S}

private theorem largestRadius {S : Set ℝ} {x r : ℝ} (hr : 0 < r)
    (h : Ioo (x-r) (x+r) ⊆ S) (hl : S ⊆ Ici (x-r)) : IsGreatest (radii S x) r := by
  refine ⟨⟨hr,h⟩,?_⟩
  intro t ht
  by_contra! e
  have hm : x-(r+t)/2 ∈ Ioo (x-t) (x+t) := ⟨by linarith,by linarith⟩
  have := mem_Ici.mp (hl (ht.2 hm))
  linarith

theorem exercise_1_3_4_a : IsGreatest (radii (Ico (1/2) 1) (3/4)) (1/4) := by
  apply largestRadius (by norm_num)
  · intro y hy; exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
  · intro y hy; exact mem_Ici.mpr (by linarith [hy.1])
abbrev RadiusOfHalfOpenBand := exercise_1_3_4_a

theorem exercise_1_3_4_b : IsGreatest (radii (Icc (1/2) (3/2)) (2/3)) (1/6) := by
  apply largestRadius (by norm_num)
  · intro y hy; exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
  · intro y hy; exact mem_Ici.mpr (by linarith [hy.1])
abbrev RadiusOfClosedBand := exercise_1_3_4_b

theorem exercise_1_3_4_c : IsGreatest (radii (Ioi (-1)) 5) 6 := by
  apply largestRadius (by norm_num)
  · intro y hy; exact mem_Ioi.mpr (by linarith [hy.1])
  · intro y hy; exact mem_Ici.mpr (by linarith [mem_Ioi.mp hy])
abbrev RadiusOfRay := exercise_1_3_4_c

theorem exercise_1_3_4_d : IsGreatest (radii (Ioo 0 2) 1) 1 := by
  apply largestRadius (by norm_num)
  · intro y hy; exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
  · intro y hy; exact mem_Ici.mpr (by linarith [hy.1])
abbrev RadiusOfSymmetricBand := exercise_1_3_4_d

def cuts (S I E C : Set ℝ) : Prop := interior S = I ∧ Exterior S = E ∧ (interior S)ᶜ = C

theorem exercise_1_3_5_a :
    let S := Ioo (-1 : ℝ) 2 ∪ Ici 3
    ¬IsOpen S ∧ ¬IsClosed S ∧ cuts S (Ioo (-1) 2 ∪ Ioi 3) (Iio (-1) ∪ Ioo 2 3)
      (Iic (-1) ∪ Icc 2 3) := by
  intro S
  have c : closure S = Icc (-1) 2 ∪ Ici 3 := by
    unfold S; rw [closure_union,closure_Ioo (by norm_num : (-1 : ℝ) ≠ 2),isClosed_Ici.closure_eq]
  have k : Sᶜ = Iic (-1) ∪ Ico 2 3 := by
    ext x; simp [S] <;> grind
  have i : interior S = Ioo (-1) 2 ∪ Ioi 3 := by
    rw [interior_eq_compl_closure_compl,k,closure_union,isClosed_Iic.closure_eq,
      closure_Ico (by norm_num : (2 : ℝ) ≠ 3)]
    ext x; simp <;> grind
  refine ⟨fun h => ?_,fun h => ?_,i,?_,?_⟩
  · have h3 : (3 : ℝ) ∈ interior S := by rw [h.interior_eq]; norm_num [S]
    rw [i] at h3; norm_num at h3
  · have hm : (-1 : ℝ) ∈ closure S := by rw [c]; norm_num
    rw [h.closure_eq] at hm; norm_num [S] at hm
  · change interior Sᶜ = _
    rw [interior_compl,c]; ext x; simp <;> grind
  · rw [i]; ext x; simp <;> grind
abbrev MixedBandAndRay := exercise_1_3_5_a

theorem answer_1_3_5_a_counterexample :
    (2 : ℝ) ∈ (interior (Ioo (-1 : ℝ) 2 ∪ Ici 3))ᶜ ∧
    (2 : ℝ) ∉ Iic (-1) ∪ Ioo 2 3 := by
  rw [exercise_1_3_5_a.2.2.2.2]; norm_num
abbrev MissingCutEndpoint := answer_1_3_5_a_counterexample

theorem exercise_1_3_5_b :
    let S := Iio (1 : ℝ) ∪ Ioi 2
    IsOpen S ∧ ¬IsClosed S ∧ cuts S S (Ioo 1 2) (Icc 1 2) := by
  intro S
  have k : Sᶜ = Icc 1 2 := by ext x; simp [S,not_or]
  have o : IsOpen S := isOpen_Iio.union isOpen_Ioi
  refine ⟨o,fun h => ?_,o.interior_eq,?_,by rw [o.interior_eq,k]⟩
  · have h1 : (1 : ℝ) ∈ closure S := by unfold S; rw [closure_union,closure_Iio]; norm_num
    rw [h.closure_eq] at h1; norm_num [S] at h1
  · change interior Sᶜ = _
    rw [k,interior_Icc]
abbrev TwoOpenRays := exercise_1_3_5_b

theorem exercise_1_3_5_c :
    let S := Icc (-3 : ℝ) (-2) ∪ Icc 7 8
    IsClosed S ∧ ¬IsOpen S ∧ cuts S (Ioo (-3) (-2) ∪ Ioo 7 8)
      (Iio (-3) ∪ Ioo (-2) 7 ∪ Ioi 8) (Iic (-3) ∪ Icc (-2) 7 ∪ Ici 8) := by
  intro S
  have c : IsClosed S := isClosed_Icc.union isClosed_Icc
  have k : Sᶜ = Iio (-3) ∪ Ioo (-2) 7 ∪ Ioi 8 := by ext x; simp [S] <;> grind
  have i : interior S = Ioo (-3) (-2) ∪ Ioo 7 8 := by
    rw [interior_eq_compl_closure_compl,k,closure_union,closure_union,closure_Iio,
      closure_Ioo (by norm_num : (-2 : ℝ) ≠ 7),closure_Ioi]
    ext x; simp <;> grind
  refine ⟨c,fun o => ?_,i,c.isOpen_compl.interior_eq.trans k,?_⟩
  · have h7 : (7 : ℝ) ∈ interior S := by rw [o.interior_eq]; norm_num [S]
    rw [i] at h7; norm_num at h7
  · rw [i]; ext x; simp <;> grind
abbrev SeparatedClosedBands := exercise_1_3_5_c

def profile (S D B C I E : Set ℝ) : Prop :=
  derivedSet S = D ∧ frontier S = B ∧ closure S = C ∧ isolated S = I ∧ Exterior S = E

private theorem lone (a : ℝ) : derivedSet {a} = ∅ :=
  (p033_l68 {a} 1 zero_lt_one (by simp)).1

theorem example_1_3_7 :
    profile (Iic (-1) ∪ Ioo 1 2 ∪ {3}) (Iic (-1) ∪ Icc 1 2) {-1,1,2,3}
      (Iic (-1) ∪ Icc 1 2 ∪ {3}) {3} (Ioo (-1) 1 ∪ Ioo 2 3 ∪ Ioi 3) := by
  let S := Iic (-1 : ℝ) ∪ Ioo 1 2 ∪ {3}
  have a : derivedSet (Iic (-1 : ℝ)) = Iic (-1) := by
    simpa only [closure_Iio] using
      (derivedSet_closure (Iio (-1 : ℝ))).trans (open_limits isOpen_Iio)
  have d : derivedSet S = Iic (-1) ∪ Icc 1 2 := by
    unfold S
    rw [derivedSet_union,derivedSet_union,a,open_limits isOpen_Ioo,closure_Ioo (by norm_num : (1 : ℝ) ≠ 2),
      lone,union_empty]
  have c : closure S = Iic (-1) ∪ Icc 1 2 ∪ {3} := by
    unfold S; rw [closure_union,closure_union,isClosed_Iic.closure_eq,
      closure_Ioo (by norm_num : (1 : ℝ) ≠ 2),isClosed_singleton.closure_eq]
  have k : Sᶜ = Ioc (-1) 1 ∪ Ico 2 3 ∪ Ioi 3 := by ext x; simp [S] <;> grind
  change profile S _ _ _ _ _
  refine ⟨d,?_,c,?_,?_⟩
  · rw [frontier_eq_closure_inter_closure,c,k,closure_union,closure_union,
      closure_Ioc (by norm_num : (-1 : ℝ) ≠ 1),closure_Ico (by norm_num : (2 : ℝ) ≠ 3),closure_Ioi]
    ext x; simp <;> grind
  · unfold isolated; rw [d]; ext x; simp [S] <;> grind
  · change interior Sᶜ = _
    rw [interior_compl,c]; ext x; simp <;> grind
abbrev ThreeComponentProfile := example_1_3_7

theorem exercise_1_3_11_a :
    profile (Iio (-2) ∪ Ioo 2 3 ∪ {4} ∪ Ioi 7) (Iic (-2) ∪ Icc 2 3 ∪ Ici 7)
      {-2,2,3,4,7} (Iic (-2) ∪ Icc 2 3 ∪ {4} ∪ Ici 7) {4}
      (Ioo (-2) 2 ∪ Ioo 3 4 ∪ Ioo 4 7) := by
  let S := Iio (-2 : ℝ) ∪ Ioo 2 3 ∪ {4} ∪ Ioi 7
  have d : derivedSet S = Iic (-2) ∪ Icc 2 3 ∪ Ici 7 := by
    unfold S
    rw [derivedSet_union,derivedSet_union,derivedSet_union,lone,union_empty,
      open_limits isOpen_Iio,open_limits isOpen_Ioo,open_limits isOpen_Ioi,
      closure_Iio,closure_Ioo (by norm_num : (2 : ℝ) ≠ 3),closure_Ioi]
  have c : closure S = Iic (-2) ∪ Icc 2 3 ∪ {4} ∪ Ici 7 := by
    unfold S; rw [closure_union,closure_union,closure_union,closure_Iio,
      closure_Ioo (by norm_num : (2 : ℝ) ≠ 3),isClosed_singleton.closure_eq,closure_Ioi]
  have k : Sᶜ = Icc (-2) 2 ∪ Ico 3 4 ∪ Ioc 4 7 := by ext x; simp [S] <;> grind
  change profile S _ _ _ _ _
  refine ⟨d,?_,c,?_,?_⟩
  · rw [frontier_eq_closure_inter_closure,c,k,closure_union,closure_union,
      isClosed_Icc.closure_eq,closure_Ico (by norm_num : (3 : ℝ) ≠ 4),
      closure_Ioc (by norm_num : (4 : ℝ) ≠ 7)]
    ext x; simp <;> grind
  · unfold isolated; rw [d]; ext x; simp [S] <;> grind
  · change interior Sᶜ = _
    rw [interior_compl,c]; ext x; simp <;> grind
abbrev FourComponentProfile := exercise_1_3_11_a

abbrev unitGaps := ⋃ n : ℤ, Ioo (n : ℝ) (n+1)

theorem intGaps : IntPointsᶜ = unitGaps := by
  ext x
  constructor
  · intro h
    exact mem_iUnion.mpr ⟨⌊x⌋, (Int.floor_lt_self_iff.mpr h),Int.lt_floor_add_one x⟩
  · intro h
    obtain ⟨n,hn⟩ := mem_iUnion.mp h
    rintro ⟨m,rfl⟩
    have l : n < m := by exact_mod_cast hn.1
    have u : m < n+1 := by exact_mod_cast hn.2
    omega

private theorem intFacts : derivedSet IntPoints = ∅ ∧ IsClosed IntPoints :=
  p033_l68 IntPoints 1 zero_lt_one (by
    rintro _ ⟨m,rfl⟩ _ ⟨n,rfl⟩ h
    have e : m ≠ n := fun h' => h (congrArg _ h')
    rcases lt_or_gt_of_ne e with l|l
    · have k : (m : ℝ)+1 ≤ n := by exact_mod_cast (show m+1 ≤ n by omega)
      linarith [neg_le_abs ((m : ℝ)-n)]
    · have k : (n : ℝ)+1 ≤ m := by exact_mod_cast (show n+1 ≤ m by omega)
      linarith [le_abs_self ((m : ℝ)-n)])

private theorem intInterior : interior IntPoints = ∅ :=
  subset_empty_iff.mp ((interior_limit IntPoints).trans intFacts.1.subset)

theorem exercise_1_3_5_d : IsClosed IntPoints ∧ ¬IsOpen IntPoints ∧
    cuts IntPoints ∅ unitGaps univ := by
  refine ⟨intFacts.2,fun h => ?_,intInterior,intFacts.2.isOpen_compl.interior_eq.trans intGaps,
    by rw [intInterior,compl_empty]⟩
  have e := h.interior_eq.symm.trans intInterior
  exact (range_nonempty ((↑) : ℤ → ℝ)).ne_empty e
abbrev IntegerCuts := exercise_1_3_5_d

theorem exercise_1_3_11_b :
    profile IntPoints ∅ IntPoints IntPoints IntPoints unitGaps := by
  refine ⟨intFacts.1,?_,intFacts.2.closure_eq,?_,exercise_1_3_5_d.2.2.2.1⟩
  · simp [frontier,intFacts.2.closure_eq,intInterior]
  · simp [isolated,intFacts.1]
abbrev IntegerProfile := exercise_1_3_11_b

theorem exercise_1_3_11_c : profile unitGaps univ IntPoints univ ∅ ∅ := by
  rw [← intGaps]
  have c : closure IntPointsᶜ = univ := by rw [closure_compl,intInterior,compl_empty]
  have d := (open_limits intFacts.2.isOpen_compl).trans c
  refine ⟨d,(frontier_compl _).trans exercise_1_3_11_b.2.1,c,?_,?_⟩
  · simp [isolated,d]
  · simp [Exterior,definition_1_3_4_d,intInterior]
abbrev BetweenIntegersProfile := exercise_1_3_11_c

end

end Trench.IntroductionToRealAnalysis.Chapter01
