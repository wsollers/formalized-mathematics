import Lebl.GuideToCultivatingComplexAnalysis.Chapter04.Laurent

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter04
open Complex Set Metric Filter Chapter02 Chapter03
open scoped Topology
variable {p : ℂ} {r : ℝ} {R : WithTop ℝ} {f : ℂ → ℂ} {c : ℤ → ℂ} {U : Set ℂ}

def modes (p : ℂ) (b : ℤ → ℂ → ℂ) (j : ℕ → ℤ) (n : ℕ) (z : ℂ) :=
  b (j n) (z-p)
def fullLimit (p : ℂ) (b : ℤ → ℂ → ℂ) (f : ℂ → ℂ) (U : Set ℂ) :=
  ∃ g h : ℂ → ℂ, CompactLimit (sectionSum (modes p b Nat.cast)) g U ∧
    CompactLimit (sectionSum (modes p b (fun n => -(n:ℤ)-1))) h U ∧ EqOn f (g+h) U

def monomials (c : ℤ → ℂ) (n : ℤ) (z : ℂ) := c n * z^n
def derived (c : ℤ → ℂ) (n : ℤ) (z : ℂ) := n * c n * z^(n-1)
def integrated (c : ℤ → ℂ) (n : ℤ) (z : ℂ) := c n / ((n:ℂ)+1) * z^(n+1)

lemma tailDeriv {b d : ℤ → ℂ → ℂ} {j : ℕ → ℤ}
    (o : IsOpen U) (l : CompactLimit (sectionSum (modes p b j)) f U)
    (k : ∀ n z, z ∈ U → HasDerivAt (b n) (d n (z-p)) (z-p)) :
    Holomorphic f U ∧ CompactLimit (sectionSum (modes p d j)) (deriv f) U := by
  have e (N : ℕ) (z) (hz : z ∈ U) : HasDerivAt (sectionSum (modes p b j) N)
      (sectionSum (modes p d j) N z) z := by
    refine HasDerivAt.fun_sum fun n _ => ?_
    unfold modes; simpa only [Function.comp_def,mul_one] using!
      (k (j n) z hz).comp z ((hasDerivAt_id' z).sub_const p)
  have h := theorem_3_4_5 o l (fun N z hz => (e N z hz).differentiableAt.differentiableWithinAt)
  refine ⟨(p027_l15 o).mpr h.1,fun K u a => ?_⟩
  have y := h.2 1 K u a
  simp only [iteratedDeriv_one] at y
  exact y.congr (Eventually.of_forall fun N z hz => (e N z (u hz)).deriv)

theorem proposition_4_4_3_i (hr : 0 ≤ r) (l : fullLimit p (monomials c) f (Ann p r R)) :
    Holomorphic f (Ann p r R) ∧ fullLimit p (derived c) (deriv f) (Ann p r R) := by
  obtain ⟨g,h,a,b,e⟩ := l
  have D (n : ℤ) (z) (hz : z ∈ Ann p r R) :
      HasDerivAt (monomials c n) (derived c n (z-p)) (z-p) := by
    unfold monomials derived; simpa only [mul_assoc,mul_left_comm,mul_comm] using!
      (hasDerivAt_zpow n (z-p) (.inl (annAvoid hr hz))).const_mul (c n)
  obtain ⟨d,u⟩ := tailDeriv (openAnn p r R) a D
  obtain ⟨k,v⟩ := tailDeriv (openAnn p r R) b D
  have H (z) (hz : z ∈ Ann p r R) : HasDerivAt f (deriv g z + deriv h z) z :=
    ((d z hz).hasDerivAt.add (k z hz).hasDerivAt).congr_of_eventuallyEq
      (((openAnn p r R).eventually_mem hz).mono fun _ hw => e hw)
  exact ⟨fun z hz => (H z hz).differentiableAt,_,_,u,v,fun z hz => (H z hz).deriv⟩
abbrev DifferentiateBothTails := @proposition_4_4_3_i

lemma fullPointwise (l : fullLimit p (monomials c) f U) (z) (hz : z ∈ U) :
    Bilateral c p z (f z) := by
  obtain ⟨g,h,a,b,e⟩ := l
  have m : ({z} : Set ℂ) ⊆ U := singleton_subset_iff.mpr hz
  refine ⟨g z,h z,?_,?_,e hz⟩
  · simpa only [OrderedSum,p041_l11,sectionSum,modes,monomials,(p104_l49 c p z _).1] using
      (a _ m isCompact_singleton).tendsto_at (mem_singleton z)
  · simpa only [OrderedSum,p041_l11,sectionSum,modes,monomials,(p104_l49 c p z _).2] using
      (b _ m isCompact_singleton).tendsto_at (mem_singleton z)

lemma integratedBound {K : Set ℂ} {j : ℕ → ℤ} (k : IsCompact K) (pK : p ∉ K)
    (d : Dominated (modes p (monomials c) j) K) :
    Dominated (modes p (integrated c) j) K := by
  obtain ⟨u,a,b⟩ := d
  obtain ⟨M,h⟩ := k.exists_bound_of_continuousOn
    (show ContinuousOn (fun z => z-p) K by fun_prop)
  refine ⟨_,a.mul_right M,fun n z hz => ?_⟩
  have e := b n z hz
  by_cases w : j n + 1 = 0
  · have t : (j n : ℂ)+1 = 0 := by exact_mod_cast w
    simp only [modes,integrated,t,div_zero,zero_mul,norm_zero]
    exact mul_nonneg ((norm_nonneg _).trans e) ((norm_nonneg _).trans (h _ hz))
  have l : 1 ≤ ‖(j n:ℂ)+1‖ := by
    rw [show (j n:ℂ)+1=↑(j n+1) by push_cast; rfl,Complex.norm_intCast]
    exact_mod_cast (show 1 ≤ |j n+1| by rw [le_abs]; omega)
  have nz := sub_ne_zero.mpr (ne_of_mem_of_not_mem hz pK)
  have T : (z-p)^(j n+1) = (z-p)^(j n) * (z-p) := by
    rw [zpow_add₀ nz,zpow_one]
  rw [modes,integrated,T,norm_mul,norm_mul,norm_div,← mul_assoc]
  exact mul_le_mul ((mul_le_mul_of_nonneg_right (div_le_self (norm_nonneg _) l)
    (norm_nonneg _)).trans (by simpa [modes,monomials,norm_mul] using e)) (h z hz)
    (norm_nonneg _) ((norm_nonneg _).trans e)

theorem proposition_4_4_3_ii (hr : 0 ≤ r) (l : fullLimit p (monomials c) f (Ann p r R))
    (zero : c (-1) = 0) : ∃ F, fullLimit p (integrated c) F (Ann p r R) ∧
      Primitive F f (Ann p r R) := by
  have N := normalOfPointwise hr (fullPointwise l)
  have D (n : ℤ) (z) (hz : z ∈ Ann p r R) :
      HasDerivAt (integrated c n) (monomials c n (z-p)) (z-p) := by
    by_cases e : n = -1
    · unfold integrated; simp [monomials,e,zero]; exact hasDerivAt_const _ _
    · unfold integrated monomials; simpa only [div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using!
        (p091_l07 n e (.inl (annAvoid hr hz))).const_mul (c n)
  let u := series (modes p (integrated c) Nat.cast)
  let v := series (modes p (integrated c) (fun n => -(n:ℤ)-1))
  have a : CompactLimit (sectionSum (modes p (integrated c) Nat.cast)) u (Ann p r R) := by
    intro K h k
    apply Dominated.uniform
    apply integratedBound k (fun j => annAvoid hr (h j) (sub_self _))
    unfold modes monomials; have q := (N K h k).1; unfold posPart at q; simpa only [zpow_natCast] using q
  have b : CompactLimit (sectionSum (modes p (integrated c) (fun n => -(n:ℤ)-1))) v
      (Ann p r R) := by
    intro K h k
    apply Dominated.uniform
    apply integratedBound k (fun j => annAvoid hr (h j) (sub_self _))
    have e : negPart c p = modes p (monomials c) (fun n => -(n:ℤ)-1) :=
      funext fun n => funext fun w => (p104_l49 c p w n).2
    rw [← e]; exact (N K h k).2
  obtain ⟨du,A⟩ := tailDeriv (openAnn p r R) a D
  obtain ⟨dv,B⟩ := tailDeriv (openAnn p r R) b D
  obtain ⟨g,h,G,H,E⟩ := l
  refine ⟨u+v,⟨_,_,a,b,fun _ _ => rfl⟩,fun z hz => ?_⟩
  have w : ({z} : Set ℂ) ⊆ Ann p r R := singleton_subset_iff.mpr hz
  have e := tendsto_nhds_unique ((G _ w isCompact_singleton).tendsto_at (mem_singleton z))
    ((A _ w isCompact_singleton).tendsto_at (mem_singleton z))
  have j := tendsto_nhds_unique ((H _ w isCompact_singleton).tendsto_at (mem_singleton z))
    ((B _ w isCompact_singleton).tendsto_at (mem_singleton z))
  rw [E hz,Pi.add_apply,e,j]
  exact (du z hz).hasDerivAt.add (dv z hz).hasDerivAt
abbrev IntegrateResidueFreeTails := @proposition_4_4_3_ii

abbrev exercise_4_4_1_i := @proposition_4_4_3_i
abbrev LaurentDerivativeExercise := @exercise_4_4_1_i
abbrev exercise_4_4_1_ii := @proposition_4_4_3_ii
abbrev LaurentPrimitiveExercise := @exercise_4_4_1_ii

end Lebl.GuideToCultivatingComplexAnalysis.Chapter04
