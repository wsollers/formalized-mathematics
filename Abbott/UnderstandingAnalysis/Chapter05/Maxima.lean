import Abbott.UnderstandingAnalysis.Chapter05.Tent
import Abbott.UnderstandingAnalysis.Chapter03.PerfectSets

namespace Abbott.UnderstandingAnalysis.Chapter05
open Set Filter Metric
open scoped Topology

def peaks := {x ∈ Icc (0:ℝ) 2 | takagi x = 4/3}
theorem shiftTwo (x : ℝ) (k : ℤ) : takagi (x+2*k) = takagi x := by
  simpa [takagi] using wavePeriod 2 (1/2) x k
theorem doubleStep (x : ℝ) : takagi x = tent x + tent (2*x)/2 + takagi (4*x)/4 := by
  unfold takagi
  rw [waveStep 2 x (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num),
    waveStep 2 (2*x) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num),show 2*(2*x)=4*x by ring]
  ring
theorem pairEstimate {x : ℝ} (hx : x ∈ Icc (0:ℝ) 2) :
    tent x + tent (2*x)/2 ≤ 1 ∧
    (tent x + tent (2*x)/2 = 1 ↔ x ∈ Icc (1/2:ℝ) (3/2)) := by
  obtain ⟨a,b⟩ := hx
  rcases le_total x 1 with e|e
  · rw [tentRamp a e]
    rcases le_total x (1/2) with h|h
    · rw [tentRamp (by linarith : 0 ≤ 2*x) (by linarith),mem_Icc]
      constructor
      · linarith
      constructor <;> intro h' <;> first | constructor <;> linarith | linarith
    · rw [tentFall (by linarith : 1 ≤ 2*x) (by linarith),mem_Icc]
      exact ⟨by linarith,iff_of_true (by ring) ⟨h,by linarith⟩⟩
  · rw [tentFall e b]
    have t : tent (2*x) = tent (2*x-2) := by simpa using theorem_P174L034.2.2 (2*x-2) 1
    rw [t,mem_Icc]
    rcases le_total x (3/2) with h|h
    · rw [tentRamp (by linarith : 0 ≤ 2*x-2) (by linarith)]
      exact ⟨by linarith,iff_of_true (by ring) ⟨by linarith,h⟩⟩
    · rw [tentFall (by linarith : 1 ≤ 2*x-2) (by linarith)]
      exact ⟨by linarith,⟨fun _ => ⟨by linarith,by linarith⟩,fun k => by linarith⟩⟩
theorem peakBound (x : ℝ) : takagi x ≤ 4/3 := by
  obtain ⟨y,hy,hm⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by norm_num : (0:ℝ) ≤ 2)) theorem_P174L064.continuousOn
  have h (z : ℝ) : takagi z ≤ takagi y := by
    let k := ⌊z/2⌋
    have hk : z-2*k ∈ Icc (0:ℝ) 2 := by
      unfold k; constructor <;> linarith [Int.floor_le (z/2),Int.lt_floor_add_one (z/2)]
    have e := shiftTwo (z-2*k) k
    rw [sub_add_cancel] at e
    exact e.le.trans (hm hk)
  linarith [h x,h (4*y),doubleStep y,(pairEstimate hy).1]
theorem peakRec {x : ℝ} (hx : x ∈ Icc (0:ℝ) 2) :
    x ∈ peaks ↔ x ∈ Icc (1/2:ℝ) (3/2) ∧ takagi (4*x) = 4/3 := by
  rw [← (pairEstimate hx).2]
  change (_ ∧ takagi x = _) ↔ _
  constructor
  · intro h
    constructor <;> linarith [h.2,doubleStep x,(pairEstimate hx).1,peakBound (4*x)]
  · rintro ⟨h,k⟩; exact ⟨hx,by linarith [doubleStep x]⟩
theorem fixedPeaks {x : ℝ} (hx : x ∈ Icc (1/2:ℝ) (3/2)) (j : ℤ) (e : 4*x = x+2*j) :
    x ∈ peaks := by
  have h : x ∈ Icc (0:ℝ) 2 := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have t := doubleStep x
  rw [e,shiftTwo] at t
  exact ⟨h,by linarith [(pairEstimate h).2.mpr hx]⟩

theorem exercise_5_4_4_b : 2/3 ∈ peaks ∧ (4/3:ℝ) ∈ peaks :=
  ⟨fixedPeaks (by constructor <;> norm_num) 1 (by norm_num),
    fixedPeaks (by constructor <;> norm_num) 2 (by norm_num)⟩
abbrev OneMaximizer := @exercise_5_4_4_b

theorem exercise_5_4_4_a : IsGreatest (takagi '' Icc 0 2) (4/3) := by
  obtain ⟨hx,he⟩ := exercise_5_4_4_b.1
  exact ⟨⟨_,hx,he⟩,by rintro _ ⟨x,_,rfl⟩; exact peakBound x⟩
abbrev SawtoothMaximum := @exercise_5_4_4_a

theorem peakNeighbors (n : ℕ) : ∀ x ∈ peaks, ∃ y ∈ peaks, y ≠ x ∧ |y-x| ≤ 2*(1/4:ℝ)^n := by
  induction n with
  | zero =>
    intro x hx
    obtain ⟨a,b⟩ := hx.1
    by_cases e : (2/3:ℝ) = x
    · exact ⟨_,exercise_5_4_4_b.2,by linarith,by rw [abs_le]; constructor <;> norm_num <;> linarith⟩
    exact ⟨_,exercise_5_4_4_b.1,e,by rw [abs_le]; constructor <;> norm_num <;> linarith⟩
  | succ n ih =>
    intro x hx
    obtain ⟨⟨l,r⟩,he⟩ := (peakRec hx.1).mp hx
    obtain ⟨j,hj,hz⟩ : ∃ j : ℤ, (j = 1 ∨ j = 2) ∧ 4*x-2*j ∈ Icc (0:ℝ) 2 := by
      rcases le_total x 1 with h|h
      · exact ⟨1,Or.inl rfl,by constructor <;> push_cast <;> linarith⟩
      · exact ⟨2,Or.inr rfl,by constructor <;> push_cast <;> linarith⟩
    have eq := shiftTwo (4*x-2*j) j
    rw [sub_add_cancel] at eq
    obtain ⟨y,hy,ne,h⟩ := ih _ ⟨hz,eq.symm.trans he⟩
    let z := (y+2*j)/4
    have hz' : z ∈ Icc (1/2:ℝ) (3/2) := by
      unfold z; rcases hj with rfl|rfl <;> constructor <;> push_cast <;> linarith [hy.1.1,hy.1.2]
    refine ⟨z,(peakRec ⟨by linarith [hz'.1],by linarith [hz'.2]⟩).mpr ⟨hz',?_⟩,?_,?_⟩
    · rw [show 4*z=y+2*j by unfold z; ring,shiftTwo,hy.2]
    · unfold z; intro t; apply ne; linarith
    · unfold z; rw [abs_le,pow_succ]; rw [abs_le] at h; constructor <;> linarith

theorem exercise_5_4_4_c : Uncountable peaks := by
  refine Chapter03.theorem_3_4_3 peaks ⟨isClosed_Icc.inter
    (isClosed_eq theorem_P174L064 continuous_const),fun x hx => ?_⟩ ⟨_,exercise_5_4_4_b.1⟩
  apply (Chapter03.definition_3_2_4 _ _).mpr
  intro ε he
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (show 0 < ε/2 by positivity) (by norm_num : (1/4:ℝ)<1)
  obtain ⟨y,hy,e,h⟩ := peakNeighbors n x hx
  exact ⟨y,⟨by rw [mem_ball,Real.dist_eq]; linarith,hy⟩,e⟩
abbrev UncountablyManyMaximizers := @exercise_5_4_4_c

end Abbott.UnderstandingAnalysis.Chapter05
