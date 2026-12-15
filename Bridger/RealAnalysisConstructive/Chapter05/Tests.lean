import Bridger.RealAnalysisConstructive.Chapter05.Tails

namespace Bridger.RealAnalysisConstructive.Chapter05
noncomputable section
open Set Filter Topology Chapter04

variable {a b c d L : ℝ} {f g : ℝ → ℝ} {S : Set ℝ} {l : Filter ℝ}

lemma localAbs (k : LocalUC f S) : LocalUC (fun x => |f x|) S :=
  fun _ i _ j => contUC (ucCont (k i j)).abs

lemma localNonneg (h : LocalUC f S) (i : a ∈ S) (j : b ∈ S) (o : a ≤ b)
    (k : ∀ x ∈ Icc a b, 0 ≤ f x) : 0 ≤ area f a b := by
  rw [areaEq o (ucCont (h i j))]
  exact intervalIntegral.integral_nonneg o k

lemma absCompare (s : OrdConnected S) (u : LocalUC f S) (v : LocalUC g S)
    (i : a ∈ S) (j : b ∈ S) (h : ∀ x ∈ S, |f x| ≤ g x) :
    |area f a b| ≤ |area g a b| := by
  have aux {x y} (p : x ∈ S) (q : y ∈ S) (o : x ≤ y) :
      |area f x y| ≤ |area g x y| :=
    (exercise_5_2_3 o (u p q)).trans ((areaMono o (ucCont (u p q)).abs (ucCont (v p q))
      (fun z r => h z (s.out p q r))).trans (le_abs_self _))
  rcases le_total a b with o|o
  · exact aux i j o
  · rw [areaFlip f b a,areaFlip g b a,abs_neg,abs_neg]; exact aux j i o

theorem p197_l19 (s : OrdConnected S) (u : LocalUC f S) (v : LocalUC g S)
    (i : a ∈ S) (j : b ∈ S) (k : c ∈ S) (h : ∀ x ∈ S, |f x| ≤ g x) :
    |area f a b-area f a c| ≤ |area g a b-area g a c| := by
  rw [← localCut s u i j k,← localCut s v i j k,add_sub_cancel_left,add_sub_cancel_left]
  exact absCompare s u v k j h
abbrev IntegralTailControl := @p197_l19

lemma dominated [l.NeBot] (s : OrdConnected S) (u : LocalUC f S) (v : LocalUC g S)
    (i : a ∈ S) (m : S ∈ l) (h : ∀ x ∈ S, |f x| ≤ g x)
    (t : Converges l (area g a)) : Converges l (area f a) := by
  apply smallIff.mp
  intro e p
  obtain ⟨T,k,r⟩ := smallIff.mpr t e p
  exact ⟨T ∩ S,inter_mem k m,fun x j y q =>
    (p197_l19 s u v i j.2 q.2 h).trans_lt (r x j.1 y q.1)⟩

theorem proposition_5_3_18_1 (u : LocalUC f (Ici a)) (v : LocalUC g (Ici a))
    (h : ∀ x ∈ Ici a, 0 ≤ f x ∧ f x ≤ g x) (t : AtRight g a) : AtRight f a :=
  dominated ordConnected_Ici u v (Set.mem_Ici.mpr le_rfl) (Ici_mem_atTop a)
    (fun x i => by rw [abs_of_nonneg (h x i).1]; exact (h x i).2) t
abbrev IntegralComparison := @proposition_5_3_18_1

theorem proposition_5_3_18_2 (u : LocalUC f (Ici a)) (v : LocalUC g (Ici a))
    (h : ∀ x ∈ Ici a, 0 ≤ f x ∧ f x ≤ g x) (t : Diverges atTop (area f a)) :
    Tendsto (area g a) atTop atTop := by
  rcases t with t|t
  · obtain ⟨x,i,j⟩ := ((eventually_ge_atTop a).and (t.eventually (eventually_lt_atBot 0))).exists
    exact (j.not_ge (localNonneg u (Set.mem_Ici.mpr le_rfl) i i (fun y k => (h y k.1).1))).elim
  · apply tendsto_atTop_mono' _ _ t
    filter_upwards [eventually_ge_atTop a] with x i
    exact areaMono i (ucCont (u (mem_Ici.mpr le_rfl) i)) (ucCont (v (Set.mem_Ici.mpr le_rfl) i)) (fun y j => (h y j.1).2)
abbrev IntegralDivergenceComparison := @proposition_5_3_18_2

abbrev exercise_5_3_2 := @proposition_5_3_18_2
abbrev DivergenceExercise := @exercise_5_3_2
abbrev exercise_5_3_3 := @proposition_5_3_18_2
abbrev ComparisonProofExercise := @exercise_5_3_3

lemma dominatedEventually (u : LocalUC f (Ici a)) (v : LocalUC g (Ici a))
    (h : ∀ᶠ x in atTop, |f x| ≤ g x) (t : AtRight g a) : AtRight f a := by
  obtain ⟨b,q⟩ := eventually_atTop.1 h
  have o := le_max_left a b
  exact (lemma_5_3_12 u o).1.mp (dominated ordConnected_Ici
    (localRestrict u (Ici_subset_Ici.mpr o)) (localRestrict v (Ici_subset_Ici.mpr o))
    (Set.mem_Ici.mpr le_rfl) (Ici_mem_atTop _) (fun x i => q x ((le_max_right _ _).trans i))
    ((lemma_5_3_12 v o).1.mpr t))

lemma scaledRight (u : LocalUC f (Ici a)) (t : AtRight f a) (r : ℝ) :
    AtRight (fun x => r*f x) a := by
  obtain ⟨x,h⟩ := t
  refine ⟨r*x,(h.const_mul r).congr' ?_⟩
  filter_upwards [eventually_ge_atTop a] with b o
  exact (areaScale o (ucCont (u (Set.mem_Ici.mpr le_rfl) o)) r).symm

theorem proposition_5_3_19 (u : LocalUC f (Ici a)) (v : LocalUC g (Ici a))
    (p : ∀ x ∈ Ici a, 0 ≤ f x) (q : ∀ x ∈ Ici a, 0 ≤ g x)
    (k : Tendsto (fun x => f x/g x) atTop (𝓝 L)) (z : 0 < L) :
    AtRight f a ↔ AtRight g a := by
  have B : ∀ᶠ x in atTop, |f x| ≤ 2*L*g x ∧ |g x| ≤ (2/L)*f x := by
    filter_upwards [eventually_ge_atTop a,k.eventually (Ioo_mem_nhds (half_lt_self z)
      (show L < 2*L by linarith))] with x i j
    have n : 0 < g x := (q x i).lt_of_ne fun h => by
      have r : 0 < f x/g x := (half_pos z).trans j.1
      simp [← h] at r
    rw [abs_of_nonneg (p x i),abs_of_pos n]
    refine ⟨((div_lt_iff₀ n).mp j.2).le,?_⟩
    rw [div_mul_eq_mul_div,le_div_iff₀ z]; linarith [(lt_div_iff₀ n).mp j.1]
  exact ⟨fun t => dominatedEventually v
    (fun _ i _ j => proposition_4_1_11_2 (u i j) (2/L)) (B.mono fun _ r => r.2)
    (scaledRight u t _),fun t => dominatedEventually u
      (fun _ i _ j => proposition_4_1_11_2 (v i j) (2*L)) (B.mono fun _ r => r.1)
      (scaledRight v t _)⟩
abbrev IntegralLimitComparison := @proposition_5_3_19
abbrev exercise_5_3_4 := @proposition_5_3_19
abbrev LimitComparisonExercise := @exercise_5_3_4

def definition_5_3_20 (f : ℝ → ℝ) := LocalUC f univ ∧ ∃ L, Whole (fun x => |f x|) L
abbrev AbsolutelyIntegrable := definition_5_3_20

def p197_l65 (f : ℝ → ℝ) (x : ℝ) := (|f x|+f x)/2
abbrev PositivePart := p197_l65
def p197_l68 (f : ℝ → ℝ) (x : ℝ) := (|f x|-f x)/2
abbrev NegativePart := p197_l68

theorem p197_l63 (f : ℝ → ℝ) (x : ℝ) : f x = PositivePart f x-NegativePart f x := by
  unfold PositivePart NegativePart p197_l65 p197_l68; ring
abbrev DifferenceOfParts := @p197_l63

theorem lemma_5_3_22 (x : ℝ) :
    (|x|+x)/2 = max x 0 ∧ (|x|-x)/2 = max (-x) 0 := by
  rcases le_total 0 x with o|o
  · rw [abs_of_nonneg o,max_eq_left o,max_eq_right (neg_nonpos.mpr o)]
    constructor <;> ring
  · rw [abs_of_nonpos o,max_eq_right o,max_eq_left (neg_nonneg.mpr o)]
    constructor <;> ring
abbrev PositiveNegativeMax := @lemma_5_3_22

theorem p197_l71 (f : ℝ → ℝ) (x : ℝ) :
    PositivePart f x ∈ Icc 0 |f x| ∧ NegativePart f x ∈ Icc 0 |f x| := by
  simp only [PositivePart,NegativePart,p197_l65,p197_l68,mem_Icc]
  constructor <;> constructor <;> linarith [le_abs_self (f x),neg_le_abs (f x)]
abbrev MagnitudeControlsParts := @p197_l71

theorem p198_l04 (k : UC f S) : UC (PositivePart f) S ∧ UC (NegativePart f) S := by
  have t : UC (fun x => |f x|) S := by
    intro e q
    obtain ⟨d,p,r⟩ := k e q
    exact ⟨d,p,fun x i y j z => (abs_abs_sub_abs_le_abs_sub _ _).trans (r x i y j z)⟩
  change UC (fun x => (|f x|+f x)/2) S ∧ UC (fun x => (|f x|-f x)/2) S
  simpa only [div_eq_mul_inv,mul_comm] using
    And.intro (proposition_4_1_11_2 (proposition_4_1_11_1 t k) (2:ℝ)⁻¹)
      (proposition_4_1_11_2 (exercise_4_1_2_difference t k) (2:ℝ)⁻¹)
abbrev UniformParts := @p198_l04

theorem corollary_5_3_23_1_corrected (u : LocalUC f (Ici a))
    (t : AtRight (fun x => |f x|) a) : AtRight f a :=
  dominated ordConnected_Ici u (localAbs u) (Set.mem_Ici.mpr le_rfl) (Ici_mem_atTop a) (fun _ _ => le_rfl) t
abbrev AbsoluteRightConvergence := @corollary_5_3_23_1_corrected

theorem corollary_5_3_23_2_corrected (h : AbsolutelyIntegrable f) : ∃ L, Whole f L := by
  obtain ⟨u,_,_,a,x,y,k,t,_⟩ := h
  have z : Converges atBot (area (fun x => |f x|) a) :=
    ⟨-x,k.neg.congr' (Eventually.of_forall fun b => (areaFlip _ b a).symm)⟩
  obtain ⟨X,v⟩ := dominated ordConnected_univ u (localAbs u)
    (mem_univ a) univ_mem (fun _ _ => le_rfl) z
  obtain ⟨Y,w⟩ := dominated ordConnected_univ u (localAbs u)
    (mem_univ a) univ_mem (fun _ _ => le_rfl) (l := atTop) ⟨_,t⟩
  exact ⟨-X+Y,u,a,-X,Y,v.neg.congr' (Eventually.of_forall fun b => (areaFlip _ a b).symm),w,rfl⟩
abbrev AbsoluteWholeConvergence := @corollary_5_3_23_2_corrected

end
end Bridger.RealAnalysisConstructive.Chapter05
