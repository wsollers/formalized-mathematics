import Kinsey.TopologyOfSurfaces.Chapter09.Paths

namespace Kinsey.TopologyOfSurfaces.Chapter09
open unitInterval
noncomputable section

variable {X : Type} [TopologicalSpace X] {x y z w : X}
  (p : Path x y) (q : Path y z) (r : Path z w)

theorem p199_l14 :
    Set.range (p.trans (q.trans r)) = Set.range ((p.trans q).trans r) := by
  simp only [Path.trans_range,Set.union_assoc]
abbrev ReassociationPreservesTrace := @p199_l14

def cut₁ (t : I) : ℝ := (2-t.val)/4
def cut₂ (t : I) : ℝ := (3-t.val)/4

theorem figure_9_13 (t : I) :
    0 < cut₁ t ∧ cut₁ t < cut₂ t ∧ cut₂ t < 1 ∧
      cut₂ t - cut₁ t = 1/4 ∧ 1-cut₂ t = (1+t.val)/4 := by
  unfold cut₁ cut₂
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith [t.property.1,t.property.2]
abbrev MovingThreeWidths := figure_9_13

def pace (t : I) (s : ℝ) : X :=
  if s ≤ cut₁ t then p.extend (s / cut₁ t)
  else if s ≤ cut₂ t then q.extend (4*(s-cut₁ t))
  else r.extend ((s-cut₂ t)/(1-cut₂ t))

theorem exercise_9_8_first (t : I) :
    p.extend (cut₁ t / cut₁ t) = q.extend (4*(cut₁ t-cut₁ t)) := by
  rw [div_self (figure_9_13 t).1.ne',sub_self,mul_zero,Path.extend_one,Path.extend_zero]
abbrev MatchFirstSlantedLine := @exercise_9_8_first

theorem exercise_9_8_second (t : I) :
    q.extend (4*(cut₂ t-cut₁ t)) = r.extend ((cut₂ t-cut₂ t)/(1-cut₂ t)) := by
  rw [(figure_9_13 t).2.2.2.1,sub_self,zero_div]
  norm_num
abbrev MatchSecondSlantedLine := @exercise_9_8_second

private lemma pace_cont : Continuous (fun u : I × I => pace p q r u.1 u.2.val) := by
  have a : Continuous (fun u : I × I => cut₁ u.1) := by unfold cut₁; fun_prop
  have b : Continuous (fun u : I × I => cut₂ u.1) := by unfold cut₂; fun_prop
  have s : Continuous (fun u : I × I => u.2.val) := continuous_subtype_val.comp continuous_snd
  have c := p.continuous_extend.comp (s.div a (fun u => (figure_9_13 u.1).1.ne'))
  have d := q.continuous_extend.comp
    ((show Continuous (fun _ : I × I => (4 : ℝ)) from continuous_const).mul (s.sub a))
  have e := r.continuous_extend.comp ((s.sub b).div (continuous_const.sub b)
    (fun u => (sub_pos.mpr (figure_9_13 u.1).2.2.1).ne'))
  refine Continuous.if_le c (Continuous.if_le d e s b ?_) s a ?_
  · intro u hu
    change u.2.val = cut₂ u.1 at hu
    change q.extend (4*(u.2.val-cut₁ u.1)) = r.extend ((u.2.val-cut₂ u.1)/(1-cut₂ u.1))
    rw [hu]
    exact exercise_9_8_second q r u.1
  · intro u hu
    change u.2.val = cut₁ u.1 at hu
    change p.extend (u.2.val / cut₁ u.1) =
      if u.2.val ≤ cut₂ u.1 then q.extend (4*(u.2.val-cut₁ u.1))
      else r.extend ((u.2.val-cut₂ u.1)/(1-cut₂ u.1))
    rw [hu,if_pos (figure_9_13 u.1).2.1.le]
    exact exercise_9_8_first p q u.1

private lemma early (s : I) : pace p q r 0 s = p.trans (q.trans r) s := by
  rw [← Path.extend_extends']
  unfold pace
  have a : cut₁ 0 = 1/2 := by norm_num [cut₁]
  have b : cut₂ 0 = 3/4 := by norm_num [cut₂]
  rw [a,b]
  split
  · rw [Path.extend_trans_of_le_half _ _ (by assumption)]
    congr 1; ring
  · rw [Path.extend_trans_of_half_le _ _ (by linarith)]
    split
    · rw [Path.extend_trans_of_le_half _ _ (by linarith)]
      congr 1; ring
    · rw [Path.extend_trans_of_half_le _ _ (by linarith)]
      congr 1; ring

private lemma late (s : I) : pace p q r 1 s = (p.trans q).trans r s := by
  rw [← Path.extend_extends']
  unfold pace
  have a : cut₁ 1 = 1/4 := by norm_num [cut₁]
  have b : cut₂ 1 = 1/2 := by norm_num [cut₂]
  rw [a,b]
  split
  · rw [Path.extend_trans_of_le_half _ _ (by linarith),
      Path.extend_trans_of_le_half _ _ (by linarith)]
    congr 1; ring
  · split
    · rw [Path.extend_trans_of_le_half _ _ (by linarith),
        Path.extend_trans_of_half_le _ _ (by linarith)]
      congr 1; ring
    · rw [Path.extend_trans_of_half_le _ _ (by linarith)]
      congr 1; ring

def exercise_9_8_homotopy :
    (p.trans (q.trans r)).Homotopy ((p.trans q).trans r) where
  toFun u := pace p q r u.1 u.2.val
  continuous_toFun := pace_cont p q r
  map_zero_left := early p q r
  map_one_left := late p q r
  prop' t s hs := by
    have ⟨a,b,c,_⟩ := figure_9_13 t
    rcases hs with h | h
    · subst s
      simp [pace,a.le]
    · rw [Set.mem_singleton_iff] at h
      subst s
      simp [pace,not_le_of_gt (b.trans c),not_le_of_gt c,div_self (sub_pos.mpr c).ne']
abbrev ThreeStagePathHomotopy := @exercise_9_8_homotopy

theorem theorem_9_11 : (p.trans (q.trans r)).Homotopic ((p.trans q).trans r) :=
  ⟨exercise_9_8_homotopy p q r⟩
abbrev AssociativityUpToHomotopy := @theorem_9_11

end
end Kinsey.TopologyOfSurfaces.Chapter09
