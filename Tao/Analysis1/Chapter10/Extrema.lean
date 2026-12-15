import Tao.Analysis1.Chapter10.Rules
import Tao.Analysis1.Chapter09.Extrema
import Mathlib.Analysis.Calculus.LocalExtr.Basic

noncomputable section
namespace Tao.Analysis1.Chapter10
open Set Filter Chapter09
open scoped Topology

variable {X Y : Set ℝ} {f : ℝ → ℝ} {x a b L : ℝ}

-- 275:7-13. Membership is not implicit in the Mathlib extremum predicates.
def definition_10_2_1_max (X : Set ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  x ∈ X ∧ IsLocalMaxOn f X x
abbrev LocalMaximum := definition_10_2_1_max

def definition_10_2_1_min (X : Set ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  x ∈ X ∧ IsLocalMinOn f X x
abbrev LocalMinimum := definition_10_2_1_min

private theorem localTest (P : ℝ → Prop) :
    (x ∈ X ∧ ∀ᶠ y in 𝓝[X] x, P y) ↔
      ∃ d : ℝ, 0 < d ∧ x ∈ X ∩ Ioo (x-d) (x+d) ∧
        ∀ y ∈ X ∩ Ioo (x-d) (x+d), P y := by
  have window (y d : ℝ) : y ∈ Metric.ball x d ↔ y ∈ Ioo (x-d) (x+d) := by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt,mem_Ioo]
    constructor <;> rintro ⟨u,v⟩ <;> constructor <;> linarith
  constructor
  · rintro ⟨m,h⟩
    obtain ⟨d,p,k⟩ := Metric.mem_nhdsWithin_iff.mp (show {y | P y} ∈ 𝓝[X] x from h)
    exact ⟨d,p,⟨m,by constructor <;> linarith⟩,fun y u => k ⟨(window y d).mpr u.2,u.1⟩⟩
  · rintro ⟨d,p,m,k⟩
    exact ⟨m.1,Metric.mem_nhdsWithin_iff.mpr
      ⟨d,p,fun y u => k y ⟨u.2,(window y d).mp u.1⟩⟩⟩

theorem definition_10_2_1_max_iff : LocalMaximum X f x ↔
    ∃ d : ℝ, 0 < d ∧ Maximizes (X ∩ Ioo (x-d) (x+d)) f x := by
  change (x ∈ X ∧ ∀ᶠ y in 𝓝[X] x, f y ≤ f x) ↔ _
  simpa only [Maximizes,definition_9_6_5_max,isMaxOn_iff] using
    (localTest (X := X) (x := x) (fun y => f y ≤ f x))
abbrev MaximumWindow := @definition_10_2_1_max_iff

theorem definition_10_2_1_min_iff : LocalMinimum X f x ↔
    ∃ d : ℝ, 0 < d ∧ Minimizes (X ∩ Ioo (x-d) (x+d)) f x := by
  change (x ∈ X ∧ ∀ᶠ y in 𝓝[X] x, f x ≤ f y) ↔ _
  simpa only [Minimizes,definition_9_6_5_min,isMinOn_iff] using
    (localTest (X := X) (x := x) (fun y => f x ≤ f y))
abbrev MinimumWindow := @definition_10_2_1_min_iff

theorem remark_10_2_2 :
    (Maximizes X f x → LocalMaximum X f x) ∧ (Minimizes X f x → LocalMinimum X f x) :=
  ⟨fun h => ⟨h.1,h.2.localize⟩,fun h => ⟨h.1,h.2.localize⟩⟩
abbrev GlobalImpliesLocal := @remark_10_2_2

theorem example_10_2_3 :
    let q := fun t : ℝ => t^2-t^4
    q 2 = -12 ∧ q 0 = 0 ∧ ¬Minimizes univ q 0 ∧
    (∀ t ∈ Ioo (-1:ℝ) 1, t^4 ≤ t^2) ∧ LocalMinimum univ q 0 := by
  intro q
  have k (t : ℝ) (m : t ∈ Ioo (-1:ℝ) 1) : t^4 ≤ t^2 := by
    have l : 0 ≤ 1-t^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr m.1.le) (sub_nonneg.mpr m.2.le)]
    nlinarith [mul_nonneg (sq_nonneg t) l]
  refine ⟨by norm_num [q],by norm_num [q],fun h => ?_,k,definition_10_2_1_min_iff.mpr
    ⟨1,one_pos,by norm_num,isMinOn_iff.mpr fun t m => ?_⟩⟩
  · have h' := isMinOn_iff.mp h.2 2 (mem_univ _)
    norm_num [q] at h'
  · simpa [q] using sub_nonneg.mpr (k t (by simpa using m.2))
abbrev QuarticLocalOnly := example_10_2_3

theorem example_10_2_4 :
    let Z := range (fun n : ℤ => (n:ℝ))
    (¬∃ x, Maximizes Z id x) ∧ (¬∃ x, Minimizes Z id x) ∧
    ∀ n : ℤ, LocalMaximum Z id n ∧ LocalMinimum Z id n := by
  intro Z
  refine ⟨?_,?_,fun n => ?_⟩
  · rintro ⟨_,⟨n,rfl⟩,h⟩
    have k := isMaxOn_iff.mp h _ (show ((n+1:ℤ):ℝ) ∈ Z from ⟨_,rfl⟩)
    norm_num at k <;> linarith
  · rintro ⟨_,⟨n,rfl⟩,h⟩
    have k := isMinOn_iff.mp h _ (show ((n-1:ℤ):ℝ) ∈ Z from ⟨_,rfl⟩)
    norm_num at k <;> linarith
  · have k (y : ℝ) (m : y ∈ Z ∩ Ioo ((n:ℝ)-1) (n+1)) : y = n := by
      obtain ⟨⟨j,rfl⟩,l,u⟩ := m
      dsimp only at l u
      have a : n-1 < j := by exact_mod_cast l
      have b : j < n+1 := by exact_mod_cast u
      rw [show j = n by omega]
    have m : (n:ℝ) ∈ Z ∩ Ioo ((n:ℝ)-1) (n+1) := ⟨⟨n,rfl⟩,by constructor <;> linarith⟩
    exact ⟨definition_10_2_1_max_iff.mpr ⟨1,one_pos,m,isMaxOn_iff.mpr fun y h => (k y h).le⟩,
      definition_10_2_1_min_iff.mpr ⟨1,one_pos,m,isMinOn_iff.mpr fun y h => (k y h).ge⟩⟩
abbrev IntegerRampExtrema := example_10_2_4

theorem remark_10_2_5 (s : Y ⊆ X) (m : x ∈ Y) :
    (LocalMaximum X f x → LocalMaximum Y f x) ∧
    (LocalMinimum X f x → LocalMinimum Y f x) :=
  ⟨fun h => ⟨m,h.2.on_subset s⟩,fun h => ⟨m,h.2.on_subset s⟩⟩
abbrev RestrictLocalExtrema := @remark_10_2_5

theorem proposition_10_2_6 (_ab : a < b) (m : x ∈ Ioo a b)
    (h : HasSlope (Ioo a b) f x L)
    (e : LocalMaximum (Ioo a b) f x ∨ LocalMinimum (Ioo a b) f x) : L = 0 := by
  have n := isOpen_Ioo.mem_nhds m
  have d := (withinD h).hasDerivAt n
  exact e.elim (fun k => (k.2.isLocalMax n).hasDerivAt_eq_zero d)
    (fun k => (k.2.isLocalMin n).hasDerivAt_eq_zero d)
abbrev InteriorStationarity := @proposition_10_2_6
abbrev exercise_10_2_1 := @proposition_10_2_6
abbrev StationarityProof := @exercise_10_2_1

theorem closedCluster (p : a < b) (m : x ∈ Icc a b) : Cluster (Icc a b) x :=
  lemma_9_1_21_finite a b p _ Ioo_subset_Icc_self (Subset.rfl) x m

theorem openCluster (m : x ∈ Ioo a b) : Cluster (Ioo a b) x :=
  clusterOfSide (.inl ⟨b,m.2,fun _ v => ⟨m.1.trans v.1,v.2⟩⟩)

theorem p276_l09 :
    Maximizes (Icc 1 2) id 2 ∧ Minimizes (Icc 1 2) id 1 ∧
    LocalMaximum (Icc 1 2) id 2 ∧ LocalMinimum (Icc 1 2) id 1 ∧
    HasSlope (Icc 1 2) id 2 1 ∧ HasSlope (Icc 1 2) id 1 1 ∧ (1:ℝ) ≠ 0 := by
  have p : Maximizes (Icc 1 2) id 2 := ⟨by norm_num,isMaxOn_iff.mpr fun _ m => m.2⟩
  have q : Minimizes (Icc 1 2) id 1 := ⟨by norm_num,isMinOn_iff.mpr fun _ m => m.1⟩
  exact ⟨p,q,remark_10_2_2.1 p,remark_10_2_2.2 q,
    theorem_10_1_13_b p.1 (closedCluster (by norm_num) p.1) fun _ _ => rfl,
    theorem_10_1_13_b q.1 (closedCluster (by norm_num) q.1) fun _ _ => rfl,one_ne_zero⟩
abbrev NonstationaryEndpoints := p276_l09

theorem exercise_10_2_2 :
    ∃ f : ℝ → ℝ, ContinuousOn f (Ioo (-1) 1) ∧ Maximizes (Ioo (-1) 1) f 0 ∧
      LocalMaximum (Ioo (-1) 1) f 0 ∧ ¬DifferentiableHere (Ioo (-1) 1) f 0 := by
  have p : Maximizes (Ioo (-1) 1) (fun t => -|t|) 0 :=
    ⟨by norm_num,isMaxOn_iff.mpr fun t _ => by simp⟩
  refine ⟨_,continuous_id.abs.neg.continuousOn,p,remark_10_2_2.1 p,?_⟩
  rintro ⟨L,k⟩
  have d := (withinD (theorem_10_1_13_e k (-1))).hasDerivAt (isOpen_Ioo.mem_nhds p.1)
  exact example_10_1_6 ⟨-L,wholeD.mpr (by simpa using d)⟩
abbrev PointedMaximum := exercise_10_2_2

theorem exercise_10_2_3 :
    let X := Ioo (-1:ℝ) 1
    let f := fun t : ℝ => t^3
    DomainDifferentiable X f ∧ HasSlope X f 0 0 ∧
    ¬LocalMinimum X f 0 ∧ ¬LocalMaximum X f 0 := by
  intro X f
  have d (t : ℝ) (m : t ∈ X) :=
    exercise_10_1_1 (exercise_10_1_5_hint 3 t) (subset_univ _) m (openCluster m)
  have side (r : ℝ) (p : 0 < r) : ∃ t : ℝ, 0 < t ∧ t < r ∧ t < 1 := by
    obtain ⟨t,l,u⟩ := exists_between (lt_min p one_pos)
    exact ⟨t,l,(lt_min_iff.mp u).1,(lt_min_iff.mp u).2⟩
  refine ⟨fun t m _ => ⟨_,d t m⟩,by simpa [f] using d 0 (by norm_num [X]),?_,?_⟩
  · intro h
    obtain ⟨r,p,_,k⟩ := definition_10_2_1_min_iff.mp h
    obtain ⟨t,l,u,v⟩ := side r p
    have e := isMinOn_iff.mp k (-t) (by simp only [X,mem_inter_iff,mem_Ioo]; exact
      ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩)
    simp [f] at e
    nlinarith [pow_pos l 3]
  · intro h
    obtain ⟨r,p,_,k⟩ := definition_10_2_1_max_iff.mp h
    obtain ⟨t,l,u,v⟩ := side r p
    have e := isMaxOn_iff.mp k t (by simp only [X,mem_inter_iff,mem_Ioo]; exact
      ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩)
    simp [f] at e
    nlinarith [pow_pos l 3]
abbrev CubicStationaryCrossing := exercise_10_2_3

end Tao.Analysis1.Chapter10
