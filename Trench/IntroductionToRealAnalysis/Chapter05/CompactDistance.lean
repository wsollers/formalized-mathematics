import Trench.IntroductionToRealAnalysis.Chapter05.Convergence
import Trench.IntroductionToRealAnalysis.Chapter05.Profiles
import Mathlib.Topology.Compactness.Lindelof

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter05
open Set Metric Filter
open scoped Topology
variable {n : ℕ} {S T : Set (E n)} {x : E n}

theorem exercise_5_1_22 (K : ℕ → Set (E n)) (h : ∀ i, IsClosed (K i))
    (bounded : Bornology.IsBounded (K 0))
    (ne : ∀ i, (K i).Nonempty) (m : Antitone K) : (⋂ i, K i).Nonempty := by
  choose w hw using ne
  have b := bounded.subset (show range w ⊆ K 0 from by
    rintro _ ⟨j,rfl⟩; exact m (Nat.zero_le j) (hw j))
  obtain ⟨z,φ,e,t⟩ := exercise_5_1_32 b
  exact ⟨z,mem_iInter.mpr fun i => (h i).mem_of_tendsto t
    ((e.tendsto_atTop.eventually (eventually_ge_atTop i)).mono fun j hj => m hj (hw _))⟩

theorem exercise_5_1_22_closed :
    let K := fun i : ℕ => {x : E 2 | (i:ℝ) ≤ x 0}
    (∀ i, IsClosed (K i) ∧ (K i).Nonempty) ∧ Antitone K ∧ ⋂ i, K i = ∅ := by
  intro K
  refine ⟨fun i => ⟨isClosed_le continuous_const (coord 0),⟨!₂[i,0],by change (i:ℝ) ≤ i; exact le_rfl⟩⟩,
    fun i j h _ hj => le_trans (by exact_mod_cast h : (i:ℝ) ≤ j) hj,
    eq_empty_of_forall_notMem ?_⟩
  intro x h; obtain ⟨i,hi⟩ := exists_nat_gt (x 0); exact hi.not_ge (mem_iInter.mp h i)

theorem exercise_5_1_23 (k : IsClosed S) (bounded : Bornology.IsBounded S)
    (U : ℕ → Set (E n)) (o : ∀ i, IsOpen (U i))
    (c : S ⊆ ⋃ i, U i) : ∃ N, S ⊆ ⋃ i ≤ N, U i := by
  by_contra h
  let A := fun N => S \ ⋃ i ≤ N, U i
  have t : ∀ N, IsClosed (A N) := fun N => k.sdiff (isOpen_iUnion fun i =>
    isOpen_iUnion fun _ => o i)
  have m : Antitone A := by
    intro i j hij x hx
    refine ⟨hx.1,fun e => hx.2 ?_⟩
    obtain ⟨a,ha,he⟩ := mem_iUnion₂.mp e
    exact mem_iUnion₂.mpr ⟨a,le_trans ha hij,he⟩
  have ne (i) : (A i).Nonempty := not_subset.mp (fun sub => h ⟨i,sub⟩)
  obtain ⟨x,hx⟩ := exercise_5_1_22 A t (bounded.subset sdiff_subset) ne m
  have q := mem_iInter.mp hx
  obtain ⟨j,hj⟩ := mem_iUnion.mp (c (q 0).1)
  exact (q j).2 (mem_iUnion₂.mpr ⟨j,le_rfl,hj⟩)

theorem p311_l17 {ι : Type*} (U : ι → Set (E n)) (o : ∀ i, IsOpen (U i))
    (c : S ⊆ ⋃ i, U i) : ∃ J : Set ι, J.Countable ∧ S ⊆ ⋃ i ∈ J, U i :=
  (HereditarilyLindelofSpace.isLindelof S).elim_countable_subcover U o c

abbrev p311_l20 := @Metric.infDist_eq_iInf

abbrev exercise_5_1_24_a := @IsClosed.exists_infDist_eq_dist

abbrev exercise_5_1_24_b := @IsClosed.notMem_iff_infDist_pos

def slitBall := ball (0 : E 2) 1 \ {0}

private theorem nearSlit : (0 : E 2) ∈ closure slitBall := by
  apply Metric.mem_closure_iff.mpr
  intro ε h
  let r := min ε 1 / 2
  have p := lt_min h one_pos
  have a : 0 < r := half_pos p
  have b : r < min ε 1 := half_lt_self p
  have e : ‖(!₂[r,0] : E 2)‖ = r :=
    lengthOfSquare a.le (by simp [Fin.sum_univ_succ])
  refine ⟨!₂[r,0],⟨?_,?_⟩,?_⟩
  · rw [mem_ball,dist_zero_right,e]; exact (lt_min_iff.mp b).2
  · exact norm_pos_iff.mp (a.trans_eq e.symm)
  · rw [dist_zero_left,e]; exact (lt_min_iff.mp b).1

theorem exercise_5_1_24_c :
    slitBall.Nonempty ∧ ¬IsClosed slitBall ∧ Bornology.IsBounded slitBall ∧
    (0:E 2) ∉ slitBall ∧ infDist (0:E 2) slitBall = 0 ∧
    ¬∃ y ∈ slitBall, infDist 0 slitBall = dist 0 y := by
  have h := infDist_zero_of_mem_closure nearSlit
  have e : (0:E 2) ∉ slitBall := fun p => p.2 rfl
  obtain ⟨z,hz,_⟩ := Metric.mem_closure_iff.mp nearSlit 1 one_pos
  refine ⟨⟨z,hz⟩,fun c => e (c.closure_subset nearSlit),
    isBounded_ball.subset sdiff_subset,e,h,?_⟩
  rintro ⟨y,hy,q⟩
  exact hy.2 (dist_eq_zero.mp (q.symm.trans h)).symm

def p311_l43 {X : Type*} [MetricSpace X] (S T : Set X) :=
  {r : ℝ | ∃ x ∈ S, ∃ y ∈ T, dist x y = r}

theorem exercise_5_1_25_a (c : IsClosed S) (s : S.Nonempty) (k : IsCompact T)
    (t : T.Nonempty) : IsLeast (p311_l43 S T) (sInf (p311_l43 S T)) := by
  let d := sInf (p311_l43 S T)
  let K := fun i : ℕ => T ∩ {y | infDist y S ≤ d+1/((i:ℝ)+1)}
  have b : BddBelow (p311_l43 S T) := by
    refine ⟨0,?_⟩
    rintro _ ⟨x,_,y,_,rfl⟩
    exact dist_nonneg
  have a : (p311_l43 S T).Nonempty :=
    ⟨_,s.choose,s.choose_spec,t.choose,t.choose_spec,rfl⟩
  have ne (i : ℕ) : (K i).Nonempty := by
    obtain ⟨_,⟨x,hx,y,hy,rfl⟩,u⟩ := exists_lt_of_csInf_lt a
      (lt_add_of_pos_right d (by positivity : 0 < 1/((i:ℝ)+1)))
    rw [dist_comm] at u
    exact ⟨y,hy,(infDist_le_dist_of_mem hx).trans u.le⟩
  have m : Antitone K := by
    intro i j h y hy
    have u : (i:ℝ) ≤ j := by exact_mod_cast h
    have w : 1/((j:ℝ)+1) ≤ 1/((i:ℝ)+1) := one_div_le_one_div_of_le (by positivity) (by linarith)
    exact ⟨hy.1,hy.2.trans (add_le_add_right w d)⟩
  obtain ⟨y,hy⟩ := exercise_5_1_22 K
    (fun _ => k.isClosed.inter (isClosed_le (continuous_infDist_pt S) continuous_const))
    (k.isBounded.subset inter_subset_left) ne m
  have p := mem_iInter.mp hy
  obtain ⟨x,hx,e⟩ := exercise_5_1_24_a c s y
  have w : infDist y S ∈ p311_l43 S T :=
    ⟨x,hx,y,(p 0).1,(dist_comm ..).trans e.symm⟩
  have u : infDist y S ≤ d := by
    by_contra! l
    obtain ⟨i,hi⟩ := exists_nat_one_div_lt (sub_pos.mpr l)
    have r : infDist y S ≤ d+1/((i:ℝ)+1) := (p i).2
    linarith
  exact ⟨(show infDist y S = sInf (p311_l43 S T) from le_antisymm u (csInf_le b w)) ▸ w,fun _ h => csInf_le b h⟩

theorem exercise_5_1_25_b (c : IsClosed S) (s : S.Nonempty) (k : IsCompact T)
    (t : T.Nonempty) (d : Disjoint S T) : 0 < sInf (p311_l43 S T) := by
  obtain ⟨x,hx,y,hy,e⟩ := (exercise_5_1_25_a c s k t).1
  rw [← e]; exact dist_pos.mpr (fun he => Set.disjoint_left.mp d hx (he.symm ▸ hy))

private theorem asymptoticPair {X : Type*} [MetricSpace X] {A B : Set X}
    (d : Disjoint A B) (h : ∀ r : ℝ, 0 < r → r ∈ p311_l43 A B) :
    IsGLB (p311_l43 A B) 0 ∧ 0 ∉ p311_l43 A B := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro _ ⟨_,_,_,_,rfl⟩; exact dist_nonneg
  · intro r hr; by_contra! e; exact (half_lt_self e).not_ge (hr (h _ (half_pos e)))
  · rintro ⟨x,hx,y,hy,e⟩
    exact Set.disjoint_left.mp d hx ((dist_eq_zero.mp e).symm ▸ hy)

theorem exercise_5_1_25_c :
    let I := slitBall
    let A := {p : E 2 | p 1 = 0}
    let B := {p : E 2 | p 0 * p 1 = 1}
    I.Nonempty ∧ ¬IsClosed I ∧ Bornology.IsBounded I ∧ Disjoint I {0} ∧
    (IsGLB (p311_l43 I {0}) 0 ∧ 0 ∉ p311_l43 I {0}) ∧
    (IsGLB (p311_l43 {0} I) 0 ∧ 0 ∉ p311_l43 {0} I) ∧
    A.Nonempty ∧ B.Nonempty ∧ IsClosed A ∧ IsClosed B ∧ Disjoint A B ∧ ¬Bornology.IsBounded B ∧
    IsGLB (p311_l43 A B) 0 ∧ 0 ∉ p311_l43 A B := by
  intro I A B
  have e : p311_l43 I {0} = Ioo (0:ℝ) 1 := by
    ext r; constructor
    · rintro ⟨x,hx,y,hy,rfl⟩
      rw [show y = 0 from hy]
      exact ⟨dist_pos.mpr hx.2,hx.1⟩
    · intro h
      have q : dist (!₂[r,0] : E 2) 0 = r := by
        rw [dist_zero_right]; exact lengthOfSquare h.1.le (by simp [Fin.sum_univ_succ])
      exact ⟨!₂[r,0],⟨q.trans_lt h.2,dist_pos.mp (h.1.trans_eq q.symm)⟩,0,rfl,q⟩
  have f : p311_l43 {0} I = Ioo (0:ℝ) 1 := by
    refine Eq.trans ?_ e
    ext r; simp [p311_l43,dist_comm]
  have c (i : Fin 2) : Continuous (fun p : E 2 => p i) := PiLp.continuous_apply 2 _ i
  have d : Disjoint A B := Set.disjoint_left.mpr fun p ha hb => by
    change p 1 = 0 at ha; change p 0*p 1 = 1 at hb; simp [ha] at hb
  obtain ⟨ne,nc,bd,missing,_⟩ := exercise_5_1_24_c
  refine ⟨ne,nc,bd,Set.disjoint_left.mpr (fun x hx h => missing ((show x = 0 from h) ▸ hx)),
    by rw [e]; exact ⟨isGLB_Ioo zero_lt_one,by simp⟩,
    by rw [f]; exact ⟨isGLB_Ioo zero_lt_one,by simp⟩,
    ⟨0,rfl⟩,⟨!₂[1,1],one_mul _⟩,
    isClosed_eq (c 1) continuous_const,isClosed_eq ((c 0).mul (c 1)) continuous_const,
    d,?_,asymptoticPair d ?_⟩
  · intro b
    obtain ⟨R,hR⟩ := b.exists_norm_le
    let z : E 2 := !₂[(|R|+1)⁻¹,|R|+1]
    have h := (PiLp.norm_apply_le z 1).trans (hR z (inv_mul_cancel₀ (by positivity : |R|+1 ≠ 0)))
    change ‖|R|+1‖ ≤ R at h
    rw [Real.norm_eq_abs,abs_of_pos (by positivity)] at h; linarith [le_abs_self R]
  · intro r hr
    refine ⟨!₂[r⁻¹,0],rfl,!₂[r⁻¹,r],inv_mul_cancel₀ hr.ne',?_⟩
    rw [dist_eq_norm]; apply lengthOfSquare hr.le; simp [Fin.sum_univ_succ]

theorem exercise_5_1_26_a {U : Set (E n)} (k : IsCompact S) (s : S.Nonempty)
    (o : IsOpen U) (h : S ⊆ U) : ∃ r > 0, {x | infDist x S ≤ r} ⊆ U := by
  by_cases e : Uᶜ.Nonempty
  · have g := exercise_5_1_25_b o.isClosed_compl e k s
      (Set.disjoint_left.mpr fun _ hx hy => hx (h hy))
    refine ⟨_,half_pos g,fun y hy => ?_⟩
    by_contra z
    obtain ⟨x,hx,d⟩ := exercise_5_1_24_a k.isClosed s y
    have l := (exercise_5_1_25_a o.isClosed_compl e k s).2
      (show infDist y S ∈ p311_l43 Uᶜ S from ⟨y,z,x,hx,d.symm⟩)
    exact (half_lt_self g).not_ge (le_trans l hy)
  · exact ⟨1,one_pos,fun y _ => by by_contra z; exact e ⟨y,z⟩⟩

theorem exercise_5_1_26_b (h : IsCompact S) (s : S.Nonempty) {r : ℝ} (hr : 0 < r) :
    IsCompact {x | infDist x S ≤ r} := by
  have a : {x | infDist x S ≤ r} = cthickening r S := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,e⟩ := exercise_5_1_24_a h.isClosed s x
      exact mem_cthickening_of_dist_le x y r S hy (e.symm.le.trans hx)
    · rw [h.cthickening_eq_biUnion_closedBall hr.le]
      intro hx
      obtain ⟨y,hy,b⟩ := mem_iUnion₂.mp hx
      exact (infDist_le_dist_of_mem hy).trans (mem_closedBall.mp b)
  rw [a]
  exact Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_cthickening,h.isBounded.cthickening⟩

theorem exercise_5_1_27 (a : IsCompact S) (b : IsCompact T) :
    IsCompact ((fun z : E n × E n => (WithLp.toLp 2 (Fin.append z.1 z.2) : E (n+n))) ''
      (S ×ˢ T)) := by
  apply (a.prod b).image
  rw [continuous_piLp]
  intro i
  induction i using Fin.addCases with
  | left j => simpa [Function.comp_def,Fin.append] using! (coord j).comp (continuous_fst (Y := E n))
  | right j => simpa only [PiLp.toLp_apply,Fin.append_right,Function.comp_def] using! (coord j).comp (continuous_snd (X := E n))

abbrev NestedCompactSetsBySubsequence := @exercise_5_1_22 -- 311:3-7
abbrev NestedRaysEscape := @exercise_5_1_22_closed -- 311:7-8
abbrev CountableCoverByNestedRemainders := @exercise_5_1_23 -- 311:9-16
abbrev EuclideanCountableSubcover := @p311_l17 -- 311:17-19
abbrev PointSetDistance := @p311_l20 -- 311:20-27
abbrev NearestPointOnClosedSet := @exercise_5_1_24_a -- 311:28-38
abbrev DistancePositiveOutsideClosedSet := @exercise_5_1_24_b -- 311:39-40
abbrev MissingNearestEndpoint := @exercise_5_1_24_c -- 311:41-42
abbrev PairwiseDistanceValues := @p311_l43 -- 311:43-46
abbrev ClosestClosedCompactPair := @exercise_5_1_25_a -- 311:47-51
abbrev PositiveSeparation := @exercise_5_1_25_b -- 311:52-53
abbrev UnattainedPairDistances := @exercise_5_1_25_c -- 311:54-56
abbrev CompactCollarInsideOpenSet := @exercise_5_1_26_a -- 311:57-65
abbrev CompactCollar := @exercise_5_1_26_b -- 311:66-67
abbrev ProductOfCompactCoordinateBlocks := @exercise_5_1_27 -- 312:3-8

end Trench.IntroductionToRealAnalysis.Chapter05
