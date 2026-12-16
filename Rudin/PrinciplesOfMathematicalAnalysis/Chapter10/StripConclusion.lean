import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.StripIteration
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.StripBridge

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open MeasureTheory Set Filter Topology
local notation "P" => (Fin 2 → ℝ)
local notation "e" i:max => (Pi.single (i : Fin 2) (1:ℝ))
local notation "D" => (fun (i : Fin 2) (f : P → ℝ) (x : P) =>
  fderiv ℝ f x (Pi.single i 1))
local notation "avg" => helper_strip_mean
local notation "den" => helper_strip_density
local notation "step" => helper_strip_transition
local notation "con" => helper_strip_constraint
variable {O : Set P} {ρ σ f g : P → ℝ} {B t ε : ℝ}

local notation "dir" => (fun (s : ℝ) => ((ContinuousLinearMap.proj 0 : P →L[ℝ] ℝ) +
  s • (ContinuousLinearMap.proj 1 : P →L[ℝ] ℝ)))

theorem helper_strip_schedule {a : ℝ} (ha : 0 < a) (hl : a ≤ 1) :
    ∃ T A X Y : ℕ → ℝ, X 0 = 0 ∧ Y 0 = 0 ∧
      (∀ i, X (i+1) = X i + A i) ∧ (∀ i, Y (i+1) = Y i + A i*T i) ∧
      (∀ i, |T i| ≤ 1 ∧ |A i| ≤ 2 ∧ |X i| ≤ 2 ∧ |Y i| ≤ 2) ∧
      ∀ i j : ℕ, ∀ s b : ℝ, (j = 0 ∧ s = a ∧ b = 1) ∨ (j = 1 ∧ s = -a ∧ b = 1) ∨
        (j = 2 ∧ s = 0 ∧ b = -2) → T (3*i+j) = s ∧ A (3*i+j) = b := by
  let T := fun i : ℕ => if i%3 = 0 then a else if i%3 = 1 then -a else 0
  let A := fun i : ℕ => if i%3 = 2 then (-2:ℝ) else 1
  let X := fun i : ℕ => ((i%3:ℕ) : ℝ)
  let Y := fun i : ℕ => if i%3 = 1 then a else 0
  have cases3 (i : ℕ) : i%3 = 0 ∨ i%3 = 1 ∨ i%3 = 2 := by omega
  refine ⟨T,A,X,Y,by simp [X],by simp [Y],?_,?_,?_,?_⟩
  · intro i
    rcases cases3 i with h|h|h
    · norm_num [X,A,h,show (i+1)%3=1 by omega]
    · norm_num [X,A,h,show (i+1)%3=2 by omega]
    · norm_num [X,A,h,show (i+1)%3=0 by omega]
  · intro i
    rcases cases3 i with h|h|h
    · norm_num [Y,A,T,h,show (i+1)%3=1 by omega]
    · norm_num [Y,A,T,h,show (i+1)%3=2 by omega]
    · norm_num [Y,A,T,h,show (i+1)%3=0 by omega]
  · intro i
    rcases cases3 i with h|h|h <;> norm_num [T,A,X,Y,h,abs_of_pos ha,hl] <;> linarith
  · intro i j s b h
    rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
      simp [A,T,Nat.add_mod]
noncomputable abbrev ThreeSlopeSchedule := @helper_strip_schedule

theorem helper_strip_refutation :
    ¬ (∀ F : (Fin 3 → ℝ) → Fin 3 → ℝ, ContDiff ℝ 1 F → definition_10_42_div F = 0 →
      ∃ G, ContDiff ℝ 2 G ∧ F = definition_10_42_curl G) := by
  obtain ⟨K,W,H,C,k,w,h,kp,dw,bd,sep⟩ := helper_strip_profile
  have hc : 0 ≤ C := (abs_nonneg _).trans (bd 0).1
  apply helper_strip_global (C := 5+4*C)
  intro O o ne B hb
  obtain ⟨n,hn⟩ := exists_nat_gt (1+7*B)
  have hn' : 0 < (n:ℝ) := by linarith
  have hn0 : 0 < n := by exact_mod_cast hn'
  have hn1 : 1/(n:ℝ) ≤ 1 := (div_le_iff₀ hn').mpr (by linarith)
  obtain ⟨T,A,X,Y,x,y,r,s,b,cycle⟩ := helper_strip_schedule (by positivity) hn1
  let ε := 1/(12*(n:ℝ)^3)
  let N := 3*n^3
  let η := ε/(2*(N:ℝ))
  have nn : 0 < (N:ℝ) := by unfold N; positivity
  have ep : 0 < ε := by unfold ε; positivity
  have et : 0 < η := by unfold η; positivity
  have z : (N:ℝ)*η = ε/2 := by unfold η; field_simp
  have le : (N:ℝ)*η ≤ 1 := by
    rw [z]
    have l : (1:ℝ) ≤ (n:ℝ)^3 := one_le_pow₀ (by linarith)
    have l' : ε ≤ 1 := (div_le_iff₀ (by positivity : (0:ℝ)<12*(n:ℝ)^3)).mpr (by linarith)
    linarith
  obtain ⟨f,v,cf,sf,bf,p,q,r',_⟩ :=
    helper_strip_iterate k w h kp dw bd sep o ne ep et T A X Y x y r s b N
  refine ⟨f,cf,sf,fun u => ⟨(bf u).1.trans (le.trans (by linarith)),(bf u).2⟩,?_⟩
  apply helper_strip_bridge hn0 hb (by linarith) v p
  intro i hi j t m hj
  obtain ⟨ht,hm⟩ := cycle i j t m hj
  have l : 3*i+j < N := by unfold N; rcases hj with h|h|h <;> omega
  refine ⟨ht ▸ q _ l,?_⟩
  have a1 := r' _ (le_of_lt l)
  have a2 := r' (3*i+j+1) l
  rw [r,hm] at a2
  rw [abs_le] at a1 a2 ⊢
  change _ ∧ _ ≤ ε
  constructor <;> linarith only [a1.1,a1.2,a2.1,a2.2,z]
noncomputable abbrev NoUniversalTwiceDifferentiableVectorPotential := @helper_strip_refutation

theorem helper_vector_counterexample :
    ∃ F : (Fin 3 → ℝ) → Fin 3 → ℝ, ContDiff ℝ 1 F ∧ definition_10_42_div F = 0 ∧
      ¬ ∃ G, ContDiff ℝ 2 G ∧ F = definition_10_42_curl G := by
  by_contra h
  apply helper_strip_refutation
  intro F c d
  by_contra z
  exact h ⟨F,c,d,z⟩
noncomputable abbrev DivergenceFreeFieldWithoutC2Potential := @helper_vector_counterexample

local notation "R" => (Fin 3 → ℝ)

theorem helper_refute_10_43_b_converse :
    ¬ ∀ (E V : Set R) (T S F : R → R), IsOpen E → IsOpen V → Convex ℝ V →
      MapsTo T V E → MapsTo S E V → ContDiffOn ℝ 2 T V → ContDiffOn ℝ 2 S E →
      RightInvOn S T E → LeftInvOn S T V → ContDiffOn ℝ 1 F E →
      EqOn (definition_10_42_div F) 0 E →
      ∃ G, ContDiffOn ℝ 2 G E ∧ EqOn F (definition_10_42_curl G) E := by
  intro claim
  obtain ⟨F,c,d,z⟩ := helper_vector_counterexample
  obtain ⟨G,h,l⟩ := claim univ univ id id F isOpen_univ isOpen_univ (convex_univ)
    (fun _ _ => trivial) (fun _ _ => trivial) contDiff_id.contDiffOn contDiff_id.contDiffOn
    (fun _ _ => rfl) (fun _ _ => rfl) c.contDiffOn (fun _ _ => congrFun d _)
  exact z ⟨G,contDiffOn_univ.mp h,funext fun x => l (mem_univ x)⟩
noncomputable abbrev PrintedVectorPotentialConverseRefuted := @helper_refute_10_43_b_converse

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
