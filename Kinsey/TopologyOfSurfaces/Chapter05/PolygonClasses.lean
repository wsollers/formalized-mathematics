import Kinsey.TopologyOfSurfaces.Chapter05.Jumps

/-! How many independent classes the standard closed surfaces have, modulo two and modulo an
odd prime. -/

namespace Kinsey.TopologyOfSurfaces.Chapter05.Differences
open Chapter03 Chapter04 Chapter04.Words TwistBound Topology Filter Set Function
noncomputable section

private abbrev D := Chapter01.Disc
private abbrev I := unitInterval

theorem handle_classes (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 0 < n) :
    Module.finrank (ZMod p) (Classes (Pasted [HandleWord n]) (ZMod p)) = 2*n := by
  have S := handle_seams n
  rw [dimension S]
  have top : LinearMap.range (jumps S : Closed (Pasted [HandleWord n]) (ZMod p) →ₗ[ZMod p] _) = ⊤ := by
    refine eq_top_iff.mpr fun x _ => ?_
    choose y hy using fun c : ℕ => ZMod.intCast_surjective
      (if h : c < 2*n then x ⟨c,h⟩ else (0 : ZMod p))
    obtain ⟨H,hH⟩ := handle_jumps hn y
    have := winding (K := ZMod p) S H y (fun c hc t => by rw [handle_length]; exact hH c hc t)
    convert this using 1
    funext c
    rw [hy,dif_pos c.isLt]
  rw [top,finrank_top,Module.finrank_fin_fun]

theorem sphere_classes (K : Type*) [Field K] :
    Module.finrank K (Classes (Pasted [[Mark.mk 0 true,Mark.mk 0 false]]) K) = 0 := by
  rw [dimension sphere_seams]
  have : (jumps sphere_seams : Closed (Pasted [[Mark.mk 0 true,Mark.mk 0 false]]) K →ₗ[K] _) = 0 := by
    ext s c : 2
    have p := integral_primitive disc_simple (Chapter01.rim 1)
      (pull (tile [[Mark.mk 0 true,Mark.mk 0 false]] 0) s)
    rw [← jumps_of sphere_seams p c 1]
    have e : side 2 1 (toward false 1) = side 2 0 1 := by simp [side,toward_false]
    change integral _ _ _ (side 2 1 (toward false 1)) - integral _ _ _ (side 2 0 1) = 0
    rw [e,sub_self]
  rw [this,LinearMap.range_zero,finrank_bot]

/-- With odd coefficients the crosscaps satisfy one relation. -/
theorem crosscap_odd {K : Type*} [Field K] (two : (2:K) ≠ 0) {n : ℕ} (hn : 0 < n) :
    Module.finrank K (Classes (Pasted [CrosscapWord n]) K) + 1 ≤ n := by
  have S := crosscap_seams n
  rw [dimension S]
  let total : (Fin n → K) →ₗ[K] K := Fintype.linearCombination K (fun _ => (1:K))
  have ht (x : Fin n → K) : total x = ∑ c, x c := by
    simp [total,Fintype.linearCombination_apply]
  have le : LinearMap.range (jumps S : Closed (Pasted [CrosscapWord n]) K →ₗ[K] _) ≤
      LinearMap.ker total := by
    rintro _ ⟨s,rfl⟩
    rw [LinearMap.mem_ker,ht]
    have p := integral_primitive disc_simple (Chapter01.rim 1) (pull (tile [CrosscapWord n] 0) s)
    have := crosscap_sum two hn _ (fun c => if h : c < n then jumps S s ⟨c,h⟩ else 0)
      (fun c hc t => by
        have := jumps_of S p ⟨c,hc⟩ t
        rw [dif_pos hc,← this]
        have e : (CrosscapWord n).length = 2*n := crosscap_length n
        simp only [e,toward_true]
        ring)
    rw [Finset.sum_range] at this
    simpa using this
  have sur : LinearMap.range total = ⊤ := by
    refine LinearMap.range_eq_top.mpr fun r => ⟨Pi.single ⟨0,hn⟩ r,?_⟩
    rw [ht]; simp
  have rk := LinearMap.finrank_range_add_finrank_ker total
  rw [sur,finrank_top,Module.finrank_self,Module.finrank_fin_fun] at rk
  have := Submodule.finrank_mono le
  omega

/-- One line that makes half a turn along the first crosscap and rests elsewhere. -/
private lemma half_turn {n : ℕ} (hn : 0 < n) : ∃ V : Fin 3 → C(D,ℝ), (∀ z, ∃ i, V i z ≠ 0) ∧
    ∀ c < n, ∀ t : I, if c = 0 then ∀ i, V i (side (2*n) (2*c+1) t) = - V i (side (2*n) (2*c) t)
      else ∀ i, V i (side (2*n) (2*c+1) t) = V i (side (2*n) (2*c) t) := by
  let m : ℝ → ℝ := fun s => Real.pi * (climb s + climb (s-1))
  have hm : Continuous m := by unfold m; fun_prop
  have N : (2:ℝ) ≤ (2*n : ℕ) := by exact_mod_cast (by omega : 2 ≤ 2*n)
  have m0 : m 0 = 0 := by
    simp only [m]; rw [climb_low le_rfl,climb_low (by norm_num)]; ring
  have mhigh (s : ℝ) (h : 2 ≤ s) : m s = 2 * Real.pi := by
    simp only [m]; rw [climb_high (by linarith),climb_high (by linarith)]; ring
  have pos : 0 < 2*n := by omega
  obtain ⟨A,hA⟩ := fill pos (fun s => Real.cos (m s)) (Real.continuous_cos.comp hm)
    (by rw [m0,mhigh _ N,Real.cos_zero,Real.cos_two_pi])
  obtain ⟨B,hB⟩ := fill pos (fun s => Real.sin (m s)) (Real.continuous_sin.comp hm)
    (by rw [m0,mhigh _ N,Real.sin_zero,Real.sin_two_pi])
  let R : C(D,ℝ) := ⟨fun z => 1 - ‖z.val‖,by fun_prop⟩
  have hR (x : ℝ) : R (post (2*n) x) = 0 := by
    change 1 - ‖((Wrap _ : Circle) : ℂ)‖ = 0
    rw [Circle.norm_coe,sub_self]
  have hz (i : ℕ) (hi : i < 2*n) (t : I) : A (side (2*n) i t) = Real.cos (m (i+t.val)) ∧
      B (side (2*n) i t) = Real.sin (m (i+t.val)) ∧ R (side (2*n) i t) = 0 := by
    obtain ⟨a,b⟩ := side_bounds hi t
    exact ⟨hA _ a b,hB _ a b,hR _⟩
  refine ⟨![A,B,R],fun z => ?_,fun c hc t => ?_⟩
  · by_cases h : ‖z.val‖ = 1
    · let u : Circle := ⟨z.val,mem_sphere_zero_iff_norm.mpr h⟩
      obtain ⟨x,x0,x1,hx⟩ := rim_position pos u
      have : z = post (2*n) x := by rw [hx]; rfl
      subst this
      by_cases c : Real.cos (m x) = 0
      · refine ⟨1,?_⟩
        change B _ ≠ 0
        rw [hB x x0 x1]
        intro s
        have := Real.sin_sq_add_cos_sq (m x)
        change Real.sin (m x) = 0 at s
        rw [s,c] at this; norm_num at this
      · refine ⟨0,?_⟩
        change A _ ≠ 0
        rw [hA x x0 x1]; exact c
    · exact ⟨2,sub_ne_zero.mpr (Ne.symm h)⟩
  · obtain ⟨a1,b1,r1⟩ := hz (2*c) (by omega) t
    obtain ⟨a2,b2,r2⟩ := hz (2*c+1) (by omega) t
    have t0 := t.property.1
    have t1 := t.property.2
    split_ifs with h
    · subst h
      have e1 : m ((2*0 : ℕ)+t.val) = Real.pi * t.val := by
        simp only [m]; push_cast
        rw [climb_mid (by linarith) (by linarith),climb_low (by linarith)]; ring
      have e2 : m ((2*0+1 : ℕ)+t.val) = Real.pi * t.val + Real.pi := by
        simp only [m]; push_cast
        rw [climb_high (by linarith),climb_mid (by linarith) (by linarith)]; ring
      rw [e1] at a1 b1
      rw [e2,Real.cos_add_pi] at a2
      rw [e2,Real.sin_add_pi] at b2
      intro i
      fin_cases i
      · change A _ = -A _; rw [a2,a1]
      · change B _ = -B _; rw [b2,b1]
      · change R _ = -R _; rw [r2,r1,neg_zero]
    · have c1 : (1:ℝ) ≤ c := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
      rw [mhigh _ (by push_cast; linarith)] at a1 b1 a2 b2
      intro i
      fin_cases i
      · change A _ = A _; rw [a2,a1]
      · change B _ = B _; rw [b2,b1]
      · change R _ = R _; rw [r2,r1]

/-- Modulo two the crosscaps are independent. -/
theorem crosscap_two {n : ℕ} (hn : 0 < n) :
    Module.finrank (ZMod 2) (Classes (Pasted [CrosscapWord n]) (ZMod 2)) = n := by
  have S := crosscap_seams n
  rw [dimension S]
  have top : LinearMap.range (jumps S : Closed (Pasted [CrosscapWord n]) (ZMod 2) →ₗ[ZMod 2] _) = ⊤ := by
    refine eq_top_iff.mpr fun x _ => ?_
    obtain ⟨V,nz,hV⟩ := half_turn hn
    have one := lines_class S V nz (fun c => if c = 0 then 1 else 0) (fun c hc t => by
      have := hV c hc t
      rw [crosscap_length]
      split_ifs at this ⊢
      · exact .inr ⟨rfl,this⟩
      · exact .inl ⟨rfl,this⟩)
    choose y hy using fun c : ℕ => ZMod.intCast_surjective
      (if h : c < n then x ⟨c,h⟩ else (0 : ZMod 2))
    let q := ∑ c ∈ Finset.range n, y c
    obtain ⟨H,hH⟩ := crosscap_jumps hn (fun c => y c - if c = 0 then q else 0) (by
      rw [Finset.sum_sub_distrib,Finset.sum_ite_eq',if_pos (Finset.mem_range.mpr hn),sub_self])
    have two := winding (K := ZMod 2) S H _ (fun c hc t => by rw [crosscap_length]; exact hH c hc t)
    have := add_mem two (Submodule.smul_mem _ (q : ZMod 2) one)
    convert this using 1
    funext c
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    push_cast
    rw [hy,dif_pos c.isLt]
    split_ifs <;> simp
  rw [top,finrank_top,Module.finrank_fin_fun]

end
end Kinsey.TopologyOfSurfaces.Chapter05.Differences
