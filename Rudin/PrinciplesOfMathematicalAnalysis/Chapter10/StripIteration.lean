import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.StripWave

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

theorem helper_strip_iterate {K W H : ℝ → ℝ} {C η : ℝ}
    (k : ContDiff ℝ 2 K) (w : ContDiff ℝ 2 W) (h : ContDiff ℝ 2 H)
    (kp : ∀ x, 0 ≤ K x) (dw : ∀ x, deriv W x = K x - 1)
    (bd : ∀ x, |W x| ≤ C ∧ |H x| ≤ C ∧ |deriv H x| ≤ C)
    (sep : ∀ x ∈ tsupport K, ∀ᶠ y in 𝓝 x, deriv H y = 1)
    (o : IsOpen O) (ne : O.Nonempty) (hε : 0 < ε) (hη : 0 < η)
    (T A X Y : ℕ → ℝ) (x0 : X 0 = 0) (y0 : Y 0 = 0)
    (recX : ∀ i, X (i+1) = X i + A i) (recY : ∀ i, Y (i+1) = Y i + A i*T i)
    (small : ∀ i, |T i| ≤ 1 ∧ |A i| ≤ 2 ∧ |X i| ≤ 2 ∧ |Y i| ≤ 2) (N : ℕ) :
    ∃ (f : P → ℝ) (v : ℕ → P → ℝ), ContDiff ℝ 1 f ∧ Function.support f ⊆ O ∧
      (∀ x, |f x| ≤ N*η ∧ ‖fderiv ℝ f x‖ ≤ 5+4*C) ∧
      (∀ i ≤ N, den O (v i)) ∧
      (∀ i < N, step O (T i) ε (v i) (v (i+1))) ∧
      (∀ i ≤ N, |avg (v i) (D 0 f) - X i| ≤ N*η) ∧
      ∀ x ∈ tsupport (v N), ∀ᶠ y in 𝓝 x, ∀ z, fderiv ℝ f y z = X N*z 0 + Y N*z 1 := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (bd 0).1
  induction N with
  | zero =>
    obtain ⟨ρ,p⟩ := helper_strip_start o ne
    refine ⟨0,fun _ => ρ,contDiff_const,by simp,fun x => ?_,fun _ _ => p,
      by simp,?_,?_⟩
    · simp
      linarith
    · intro i hi
      obtain rfl : i = 0 := by omega
      simp [x0,helper_strip_mean]
    · intro x _
      filter_upwards with y
      simp [x0,y0]
  | succ n ih =>
    obtain ⟨f,v,cf,sf,bf,p,q,r,d⟩ := ih
    let U := O ∩ interior {y | ∀ z, fderiv ℝ f y z = X n*z 0 + Y n*z 1}
    have sub : tsupport (v n) ⊆ U := fun x hx =>
      ⟨(p n le_rfl).2.2.1 hx, mem_interior_iff_mem_nhds.mpr (d x hx)⟩
    obtain ⟨σ,g,j,l,sub',cg,sg,bg,m,b⟩ := helper_wave_increment k w h kp dw bd sep
      (show IsOpen U from o.inter isOpen_interior) sub (small n).1 (small n).2.1
      hε hη (p n le_rfl) v n p
    let u := fun i => if i ≤ n then v i else σ
    have last : u (n+1) = σ := if_neg (by omega)
    have add (x z : P) : fderiv ℝ (f+g) x z = fderiv ℝ f x z + fderiv ℝ g x z := by
      rw [fderiv_add (cf.differentiable one_ne_zero x) (cg.differentiable one_ne_zero x)]
      rfl
    have new (x) (hx : x ∈ tsupport σ) :
        ∀ᶠ y in 𝓝 x, ∀ z, fderiv ℝ (f+g) y z = X (n+1)*z 0 + Y (n+1)*z 1 := by
      filter_upwards [d x (sub' hx),b x hx] with y hy hz
      intro z
      rw [add,hy,hz,recX,recY]
      ring
    refine ⟨f+g,u,cf.add cg,?_,?_,?_,?_,?_,by rw [last]; exact new⟩
    · intro x hx
      by_contra a
      have ef : f x = 0 := Classical.byContradiction fun hn => a (sf hn)
      have eg : g x = 0 := Classical.byContradiction fun hn => a (sg (subset_closure hn)).1
      exact hx (by simp [ef,eg])
    · intro x
      constructor
      · rw [Pi.add_apply,Nat.cast_succ,add_mul,one_mul]
        exact (abs_add_le _ _).trans (add_le_add (bf x).1 (bg x).1)
      · rw [fderiv_add (cf.differentiable one_ne_zero x) (cg.differentiable one_ne_zero x)]
        by_cases hx : x ∈ tsupport g
        · have bound : ‖fderiv ℝ f x‖ ≤ 4 := by
            apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
            intro z
            have t' : ∀ z, fderiv ℝ f x z = X n*z 0 + Y n*z 1 := interior_subset (sg hx).2
            rw [t',Real.norm_eq_abs]
            exact helper_wave_linear (small n).2.2.1 (small n).2.2.2 z
          exact (norm_add_le _ _).trans (by linarith [bound,(bg x).2])
        · rw [fderiv_of_notMem_tsupport ℝ hx,add_zero]
          exact (bf x).2
    · intro i hi
      unfold u
      split
      · exact p i ‹_›
      · exact j
    · intro i hi
      by_cases he : i = n
      · subst i
        rw [last,show u n = v n from if_pos le_rfl]
        exact l
      · simpa [u,show i ≤ n by omega,show i+1 ≤ n by omega] using q i (by omega)
    · intro i hi
      by_cases he : i = n+1
      · subst i
        rw [last,helper_weight_congr (show den (tsupport σ) σ from ⟨j.1,j.2.1,Subset.rfl,j.2.2.2⟩) (f := D 0 (f+g)) (g := fun _ => X (n+1)) (by
          intro y hy
          have z := (new y hy).self_of_nhds (e 0)
          simpa [Pi.single_apply] using z),helper_weight_const j,sub_self,abs_zero]
        positivity
      · have a : i ≤ n := by omega
        have h0 : D 0 (f+g) = D 0 f + D 0 g := funext fun x => add x _
        have s : Continuous (D 0 f) := (cf.continuous_fderiv one_ne_zero).clm_apply continuous_const
        have t' : Continuous (D 0 g) := (cg.continuous_fderiv one_ne_zero).clm_apply continuous_const
        rw [show u i = v i from if_pos a,h0,helper_weight_add (p i a) s t',Nat.cast_succ]
        rw [show avg (v i) (D 0 f) + avg (v i) (D 0 g) - X i =
          (avg (v i) (D 0 f) - X i) + avg (v i) (D 0 g) by ring]
        exact (abs_add_le _ _).trans (by linarith [r i a,m i a])
noncomputable abbrev NestedStripConstruction := @helper_strip_iterate

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
