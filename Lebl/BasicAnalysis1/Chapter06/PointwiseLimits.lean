import Lebl.BasicAnalysis1.Chapter06.Interchange
import Lebl.BasicAnalysis1.Chapter03.Uniform
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.CompleteMetrizable

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter06
open Set Filter Chapter02 Chapter05
open scoped Topology
variable {f : ℝ → ℝ} {S : Set ℝ}

def short (n : ℕ) := Icc (0:ℝ) 1 ∩ Chapter03.smallDen (n+2)
def dots (n : ℕ) := ElementaryStep (short n)
theorem p238_l27 (n : ℕ) : (short n).Finite := by
  apply (Chapter03.boundedSmallDen (n+2) 2).subset
  intro x hx
  exact ⟨⟨by norm_num; linarith [hx.1.1],by norm_num; linarith [hx.1.2]⟩,hx.2⟩
abbrev FiniteDenominatorSupport := p238_l27

theorem example_6_2_6 :
    (∀ n, Has (dots n) 0 1 0) ∧ PW dots dirichlet (Icc 0 1) ∧ ¬RI dirichlet 0 1 := by
  refine ⟨fun n => ?_,fun x hx => ?_,example_5_1_4.2.2.2⟩
  · have k := proposition_5_2_10 (example_5_1_11 zero_le_one 0).1 (p238_l27 n)
      (g := dots n) (fun x hx => (indicator_of_notMem hx.2 (fun _ => (1:ℝ))).symm)
    rwa [(example_5_1_11 zero_le_one 0).2,zero_mul] at k
  apply tendsto_const_nhds.congr'
  by_cases i : Irrational x
  · refine Eventually.of_forall fun n => ?_
    have e : x ∉ short n := fun h => i ⟨h.2.choose,h.2.choose_spec.1⟩
    simp [dirichlet,i,dots,ElementaryStep,p198_l81,e]
  · rw [dirichlet,if_neg i]
    obtain ⟨q,rfl⟩ := not_not.mp i
    filter_upwards [eventually_ge_atTop q.den] with n hn
    exact (indicator_of_mem (show (q:ℝ) ∈ short n from ⟨hx,q,rfl,by omega⟩)
      (fun _ => (1:ℝ))).symm
abbrev DotsApproachDirichlet := example_6_2_6

-- The envelope of downward cones approximates bounded nonnegative spikes from above.
def cones (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :=
  sSup ((fun y => f y-idx n*|y-x|) '' Icc (0:ℝ) 1)

theorem spikeApprox (b : Bounds f 0 1 0 1)
    (l : ∀ x ∈ Icc (0:ℝ) 1, Chapter03.Limit (Icc 0 1) f x 0) :
    (∀ n, ContinuousOn (cones f n) (Icc 0 1)) ∧ PW (cones f) f (Icc 0 1) := by
  have low (n : ℕ) (x y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) :
      f y-idx n*|y-x| ≤ cones f n x := by
    refine le_csSup ⟨1,?_⟩ ⟨y,hy,rfl⟩
    rintro _ ⟨z,hz,rfl⟩
    exact (sub_le_self _ (mul_nonneg (idxPos n).le (abs_nonneg _))).trans (b z hz).2
  have one (n : ℕ) (x z : ℝ) : cones f n x ≤ cones f n z+idx n*|x-z| := by
    refine csSup_le ((nonempty_Icc.mpr zero_le_one).image _) ?_
    rintro _ ⟨y,hy,rfl⟩
    nlinarith [low n z y hy,mul_le_mul_of_nonneg_left (abs_sub_le y x z) (idxPos n).le]
  constructor
  · intro n
    apply (Chapter03.proposition_3_4_8 ⟨idx n,?_⟩).continuousOn
    intro x _ z _
    have k := one n z x
    rw [abs_sub_comm z x] at k
    exact abs_le.mpr ⟨by linarith,by linarith [one n x z]⟩
  intro x hx
  refine definition_2_1_2.mpr fun ε p => ?_
  have c := Chapter03.clusterMono Ioo_subset_Icc_self (Chapter03.clusterIoo zero_lt_one hx)
  obtain ⟨δ,d,w⟩ := (Chapter03.definition_3_1_3 c).mp (l x hx) _ (half_pos p)
  obtain ⟨N,t⟩ := eventually_atTop.mp (idxTop.eventually (eventually_gt_atTop (1/δ)))
  refine ⟨N,fun n hn => ?_⟩
  have i : f x ≤ cones f n x := by simpa using low n x x hx
  rw [abs_of_nonneg (sub_nonneg.mpr i),sub_lt_iff_lt_add]
  refine lt_of_le_of_lt (b := ε/2+f x) (csSup_le ((nonempty_Icc.mpr zero_le_one).image _) ?_)
    (by linarith)
  rintro _ ⟨y,hy,rfl⟩
  have z := (b x hx).1
  by_cases j : y = x
  · subst y; simp [p.le]; positivity
  rcases lt_or_ge |y-x| δ with r|r
  · linarith [(abs_lt.mp (w ⟨hy,j⟩ r)).2,mul_nonneg (idxPos n).le (abs_nonneg (y-x))]
  · linarith [(b y hy).2,(div_lt_iff₀ d).mp (t n hn),mul_le_mul_of_nonneg_left r (idxPos n).le]

theorem exercise_6_2_16 :
    (∀ n, ContinuousOn (cones Chapter03.popcorn n) (Icc 0 1)) ∧
    PW (cones Chapter03.popcorn) Chapter03.popcorn (Icc 0 1) ∧
    ∀ x ∈ Icc (0:ℝ) 1, ContinuousWithinAt Chapter03.popcorn (Icc 0 1) x ↔ Irrational x := by
  have b : Bounds Chapter03.popcorn 0 1 0 1 := by
    intro x _
    unfold Chapter03.popcorn
    split
    · rename_i h
      have i : (1:ℝ) ≤ h.choose.den := by exact_mod_cast h.choose.den_pos
      exact ⟨by positivity,by simpa using one_div_le_one_div_of_le one_pos i⟩
    · norm_num
  have e := spikeApprox b (fun x _ => Chapter03.popcornLimit x)
  exact ⟨e.1,e.2,exercise_5_2_11.2⟩
abbrev ContinuousApproximantsToPopcorn := exercise_6_2_16

theorem p244_l89 : Chapter03.popcorn 0 = 1 ∧ Chapter03.popcorn 1 = 1 := by
  exact ⟨by simpa using Chapter03.popcorn_rat 0,by simpa using Chapter03.popcorn_rat 1⟩
abbrev PopcornEndpointValues := p244_l89

theorem p244_l90 :
    ∀ x ∈ Icc (0:ℝ) 1, ∀ ε : ℝ, 0 < ε → ∃ y ∈ Icc (0:ℝ) 1,
      |y-x| < ε ∧ ¬ ContinuousWithinAt Chapter03.popcorn (Icc 0 1) y := by
  intro x hx ε h
  have m : max 0 (x-ε) < min 1 (x+ε) := max_lt
    (lt_min zero_lt_one (by linarith [hx.1])) (lt_min (by linarith [hx.2]) (by linarith))
  obtain ⟨q,l,r⟩ := exists_rat_btwn m
  obtain ⟨a,b⟩ := max_lt_iff.mp l
  obtain ⟨c,d⟩ := lt_min_iff.mp r
  refine ⟨q,⟨a.le,c.le⟩,abs_lt.mpr ⟨by linarith,by linarith⟩,fun u => ?_⟩
  exact (exercise_6_2_16.2.2 q ⟨a.le,c.le⟩).mp u ⟨q,rfl⟩
abbrev DensePopcornJumps := p244_l90

theorem exercise_6_2_17 :
    PW dots dirichlet (Icc 0 1) ∧ ∀ n, (∀ k, ContinuousOn (cones (dots n) k) (Icc 0 1)) ∧
      PW (cones (dots n)) (dots n) (Icc 0 1) := by
  refine ⟨example_6_2_6.2.1,fun n => spikeApprox ?_ ?_⟩
  · intro x _
    by_cases h : x ∈ short n <;> simp [dots,ElementaryStep,p198_l81,h]
  intro x _
  have c := ((p238_l27 n).sdiff (t := {x})).isClosed.isOpen_compl.mem_nhds
    (show x ∈ (short n \ {x})ᶜ by simp)
  apply tendsto_const_nhds.congr'
  filter_upwards [mem_nhdsWithin_of_mem_nhds c,self_mem_nhdsWithin] with y hy i
  exact (indicator_of_notMem (show y ∉ short n from fun j => hy ⟨j,i.2⟩)
    (fun _ => (1:ℝ))).symm
abbrev DirichletSecondPointwiseClass := exercise_6_2_17

theorem p245_l03 : ¬∃ F : ℕ → ℝ → ℝ, (∀ n, ContinuousOn (F n) (Icc 0 1)) ∧
    PW F dirichlet (Icc 0 1) := by
  rintro ⟨F,c,t⟩
  let G := fun n => flat 0 1 (F n)
  have h (n) : Continuous (G n) := (p233_l36 zero_le_one (c n)).1
  let A := fun N : ℕ => ⋂ n ≥ N, {x | G n x ≤ 1/3}
  let B := fun N : ℕ => ⋂ n ≥ N, {x | (2:ℝ)/3 ≤ G n x}
  let C := fun n => A n ∪ B n
  have k (n) : IsClosed (C n) :=
    (isClosed_iInter fun m => isClosed_iInter fun _ => isClosed_le (h m) continuous_const).union
      (isClosed_iInter fun m => isClosed_iInter fun _ => isClosed_le continuous_const (h m))
  have w : ⋃ n, C n = univ := by
    apply eq_univ_of_forall; intro x
    let y := max 0 (min 1 x)
    have v : Lim (fun n => G n x) (dirichlet y) :=
      t y ⟨le_max_left ..,max_le zero_le_one (min_le_left ..)⟩
    unfold dirichlet at v
    split at v
    · obtain ⟨N,u⟩ := eventually_atTop.mp (v.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/3)))
      exact mem_iUnion.mpr ⟨N,Or.inl (mem_iInter₂.mpr fun n hn => (u n hn).le)⟩
    · obtain ⟨N,u⟩ := eventually_atTop.mp (v.eventually (lt_mem_nhds (by norm_num : (2:ℝ)/3 < 1)))
      exact mem_iUnion.mpr ⟨N,Or.inr (mem_iInter₂.mpr fun n hn => (u n hn).le)⟩
  obtain ⟨x,hx,hi⟩ := (dense_iUnion_interior_of_closed k w).inter_open_nonempty
    (Ioo 0 1) isOpen_Ioo (nonempty_Ioo.mpr zero_lt_one)
  obtain ⟨N,hN⟩ := mem_iUnion.mp hi
  have close : ∀ᶠ y in 𝓝 x, |G N y-G N x| < 1/4 := by
    simpa using (((h N).continuousAt.sub_const (G N x)).abs.eventually
      (gt_mem_nhds (by norm_num : |G N x-G N x| < (1:ℝ)/4)))
  obtain ⟨a,b,⟨ha,hb⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem (isOpen_Ioo.mem_nhds hx) (inter_mem (mem_interior_iff_mem_nhds.mp hN) close))
  obtain ⟨q,i,j⟩ := exists_rat_btwn (ha.trans hb)
  obtain ⟨z,iz,l,r⟩ := exists_irrational_btwn (ha.trans hb)
  have special (y : ℝ) (hy : y ∈ Ioo a b) :
      (dirichlet y = 1 → 2/3 ≤ G N y) ∧ (dirichlet y = 0 → G N y ≤ 1/3) := by
    obtain ⟨u,v,_⟩ := sub hy
    have p : Lim (fun n => G n y) (dirichlet y) :=
      (t y (Ioo_subset_Icc_self u)).congr' (Eventually.of_forall fun n =>
        ((p233_l36 zero_le_one (c n)).2.1 (Ioo_subset_Icc_self u)).symm)
    rcases v with v|v
    · have d : dirichlet y ≤ 1/3 := le_of_tendsto p
        ((eventually_ge_atTop N).mono fun n hn => mem_iInter₂.mp v n hn)
      exact ⟨fun e => by linarith,fun _ => mem_iInter₂.mp v N le_rfl⟩
    · have d : 2/3 ≤ dirichlet y := ge_of_tendsto p
        ((eventually_ge_atTop N).mono fun n hn => mem_iInter₂.mp v n hn)
      exact ⟨fun _ => mem_iInter₂.mp v N le_rfl,fun e => by linarith⟩
  have o := (special q ⟨i,j⟩).1 (if_neg (fun e => e ⟨q,rfl⟩))
  have d := (special z ⟨l,r⟩).2 (if_pos iz)
  have s := abs_lt.mp (show |G N q - G N x| < 1/4 from (sub (show (q:ℝ) ∈ Ioo a b from ⟨i,j⟩)).2.2)
  have v := abs_lt.mp (show |G N z - G N x| < 1/4 from (sub (show z ∈ Ioo a b from ⟨l,r⟩)).2.2)
  rcases (show x ∈ C N from interior_subset hN) with y|y
  · linarith [show G N x ≤ 1/3 from mem_iInter₂.mp y N le_rfl,s.2]
  · linarith [show 2/3 ≤ G N x from mem_iInter₂.mp y N le_rfl,v.1]
abbrev DirichletNotFirstPointwiseClass := p245_l03

end Lebl.BasicAnalysis1.Chapter06
