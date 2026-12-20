import Lebl.GuideToCultivatingComplexAnalysis.Chapter04.Homotopy
import Lebl.GuideToCultivatingComplexAnalysis.Chapter04.Crossings

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter04
open Complex Set Metric Chapter01 Chapter02 Chapter03
open scoped Real
variable {γ : ℝ → ℂ} {a b : ℝ}

lemma expBridge {l : a ≤ b} {g h : C(Icc a b,ℂ)} {v : ℂ}
    (k : logChange l 0 g v) (j : logChange l 0 h v) (c : g (startAt l) = g (stopAt l)) :
    FreeHomotopy Punctured l g h := by
  obtain ⟨A,u,e⟩ := k
  obtain ⟨B,w,d⟩ := j
  have q : exp v = 1 := by
    rw [← e,exp_sub,u,u,c,div_self (by rw [← u]; exact exp_ne_zero _)]
  let F := fun x : unitInterval × Icc a b =>
    (1-(x.1:ℂ))*A x.2 + (x.1:ℂ)*B x.2
  refine ⟨{ toFun := fun x => exp (F x)
            continuous_toFun := by unfold F; fun_prop
            map_zero_left := fun x => by simp [F,u]
            map_one_left := fun x => by simp [F,w]
            prop' := fun t => ⟨?_,fun _ => exp_ne_zero _⟩ }⟩
  change exp (F (t,startAt l)) = exp (F (t,stopAt l))
  rw [show F (t,stopAt l) = F (t,startAt l) + v by
    unfold F; dsimp; linear_combination (1-(t:ℂ))*e + (t:ℂ)*d,exp_add _ v,q,mul_one]

lemma logTurns (k : ClosedPath γ a b) (m : MapsTo γ (Icc a b) Punctured) :
    ∃ n : ℤ, logChange k.1.lt.le 0 (onInterval (p052_l28 k.1)) (turn n) := by
  have n : 0 ∉ γ '' Icc a b := fun h => m.image_subset h rfl
  obtain ⟨F,h,_⟩ := p093_l32 k.1.lt.le (p052_l28 k.1) n
    (exp_log (sub_ne_zero.mpr (ne_of_mem_of_not_mem
      (mem_image_of_mem γ (left_mem_Icc.mpr k.1.lt.le)) n)))
  obtain ⟨i,e⟩ := exp_eq_exp_iff_exists_int.mp
    ((h.2 b (right_mem_Icc.mpr k.1.lt.le)).trans
      (by rw [h.2 a (left_mem_Icc.mpr k.1.lt.le),k.2]))
  exact ⟨i,onInterval h.1,fun t => h.2 _ t.property,sub_eq_iff_eq_add.mpr
    (e.trans (add_comm _ _))⟩

lemma linearPhase (l : a < b) (n : ℤ) (h : n ≠ 0) :
    ∃ η : ℝ → ℂ, ∃ k : ClosedPath η a b, MapsTo η (Icc a b) (sphere 0 1) ∧
      logChange l.le 0 (onInterval (p052_l28 k.1)) (turn n) := by
  let v := n * (2*π) / (b-a)
  let F := fun t : ℝ => ((-v*a+v*t:ℝ):ℂ)*I
  have hp : v ≠ 0 := div_ne_zero (mul_ne_zero (by exact_mod_cast h)
    Real.two_pi_pos.ne') (sub_pos.mpr l).ne'
  have A : F a = 0 := by unfold F; simp
  have B : F b = turn n := by
    have E : -v*a+v*b = n*(2*π) := by unfold v; field_simp [(sub_pos.mpr l).ne']; ring
    unfold F turn; rw [E]; push_cast; ring
  have q : ClosedPath (fun t => exp (F t)) a b :=
    ⟨phaseArc l (-v*a) v hp,by dsimp only; rw [A,B]; simp [turn,exp_int_mul_two_pi_mul_I]⟩
  refine ⟨_,q,fun t _ => ?_,onInterval (γ := F) (by unfold F; fun_prop),
    fun x => by simp [onInterval],?_⟩
  · simp [F,mem_sphere,norm_exp]
  · change F b - F a = _; rw [A,B,sub_zero]

lemma backtrackPhase (l : a < b) :
    ∃ η : ℝ → ℂ, ∃ k : ClosedPath η a b, MapsTo η (Icc a b) (sphere 0 1) ∧
      logChange l.le 0 (onInterval (p052_l28 k.1)) (turn 0) := by
  let m := (a+b)/2
  have u : a < m := by unfold m; linarith
  have v : m < b := by unfold m; linarith
  let x := fun t => if t ≤ m then -a+t else b-t
  have q : Continuous x := Continuous.if_le (by fun_prop) (by fun_prop)
    continuous_id continuous_const (by intro t e; change t = m at e; unfold m at e; linarith)
  let F := fun t => (x t:ℂ)*I
  let g := fun t => exp (F t)
  have e : F a = 0 := by simp [F,x,u.le]
  have d : F b = 0 := by simp [F,x,v.not_ge]
  have k : ClosedPath g a b := by
    refine ⟨Pieces.join (b := m) ?_ ?_,by simp only [g,e,d]⟩
    · exact (phaseArc u (-a) 1 one_ne_zero).congr fun t ht => by simp [g,F,x,ht.2]
    · apply (phaseArc v b (-1) (by norm_num)).congr
      intro t ht
      have z : x t = b-t := by unfold x; split <;> unfold m at * <;> linarith [ht.1]
      simp [g,F,z,sub_eq_add_neg]
  refine ⟨_,k,fun t _ => ?_,onInterval (γ := F) (by unfold F; fun_prop),
    fun _ => by simp [onInterval,g],?_⟩
  · simp [g,F,mem_sphere,norm_exp]
  · change F b - F a = _; simp [d,e,turn]

theorem exercise_4_5_4_a (k : ClosedPath γ a b) (m : MapsTo γ (Icc a b) Punctured) :
    ∃ η : ℝ → ℂ, ∃ h : ClosedPath η a b, MapsTo η (Icc a b) (sphere 0 1) ∧
      FreeHomotopy Punctured k.1.lt.le (onInterval (p052_l28 k.1)) (onInterval (p052_l28 h.1)) := by
  obtain ⟨n,e⟩ := logTurns k m
  by_cases h : n = 0
  · subst n
    obtain ⟨η,j,b,d⟩ := backtrackPhase k.1.lt
    exact ⟨_,j,b,expBridge e d k.2⟩
  · obtain ⟨η,j,b,d⟩ := linearPhase k.1.lt n h
    exact ⟨_,j,b,expBridge e d k.2⟩
abbrev RegularCircleRepresentative := @exercise_4_5_4_a

theorem exercise_4_5_4_b (k : ClosedPath γ 0 (2*π)) (m : MapsTo γ (Icc 0 (2*π)) Punctured) :
    ∃ n : ℤ, FreeHomotopy Punctured k.1.lt.le (onInterval (p052_l28 k.1))
      (onInterval (γ := revolutions 0 1 n) (by unfold revolutions; fun_prop)) := by
  obtain ⟨η,j,b,H⟩ := exercise_4_5_4_a k m
  obtain ⟨n,e⟩ := logTurns j (fun _ ht => unitInPuncture (b ht))
  refine ⟨n,ContinuousMap.HomotopicWith.trans H (expBridge e ?_ j.2)⟩
  let F := fun t : ℝ => (n:ℂ)*t*I
  refine ⟨onInterval (γ := F) (by unfold F; fun_prop),fun _ => by simp [onInterval,F,revolutions],?_⟩
  change F (2*π) - F 0 = _
  unfold F turn; push_cast; ring
abbrev PuncturedLoopNormalForm := @exercise_4_5_4_b

end Lebl.GuideToCultivatingComplexAnalysis.Chapter04
