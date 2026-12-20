import Lebl.GuideToCultivatingComplexAnalysis.Chapter04.Primitives

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter04
open Complex Set Chapter01 Chapter02 Chapter03
variable {U : Set ℂ} {p : ℂ} {k : ℕ}

def HasRoots (U : Set ℂ) (k : ℕ) :=
  ∀ f, Holomorphic f U → (∀ z ∈ U, f z ≠ 0) →
    ∃ g, Holomorphic g U ∧ ∀ z ∈ U, (g z)^k = f z

lemma iteratedRoot (h : HasRoots U k) (n : ℕ) : HasRoots U (k^n) := by
  induction n with
  | zero =>
    intro f d _
    exact ⟨f,d,by simp⟩
  | succ n ih =>
    intro f d v
    obtain ⟨g,u,w⟩ := h f d v
    by_cases e : k = 0
    · subst k
      exact ⟨g,u,by simpa using w⟩
    have j : ∀ z ∈ U, g z ≠ 0 := fun z hz a =>
      v z hz (by rw [← w z hz,a,zero_pow e])
    obtain ⟨F,b,c⟩ := ih g u j
    exact ⟨F,b,fun z hz => by rw [pow_succ,pow_mul,c z hz,w z hz]⟩

lemma vanishingTurns (o : IsOpen U) (h : HasRoots U k) (l : 1 < k)
    (T : Track U) (e : T.closed) (m : p ∉ U) : T.run (poleAt p) = 0 := by
  obtain ⟨n,b⟩ := pow_unbounded_of_one_lt ‖τ⁻¹*T.run (poleAt p)‖
    (show (1:ℝ) < k by exact_mod_cast l)
  have d (z) (hz : z ∈ U) : z-p ≠ 0 := sub_ne_zero.mpr (ne_of_mem_of_not_mem hz m)
  obtain ⟨g,u,v⟩ := iteratedRoot h n (fun z => z-p)
    (fun z _ => differentiableAt_id.sub_const p) d
  have q : k^n ≠ 0 := pow_ne_zero _ (by omega)
  have r (t) (ht : t ∈ Icc T.start T.stop) : g (T.curve t) ≠ 0 :=
    fun j => d _ (T.inside ht) (by rw [← v _ (T.inside ht),j,zero_pow q])
  have s := T.path.lt.le
  have c := ((p027_l15 o).mp u).continuousOn.comp (p052_l28 T.path) T.inside
  obtain ⟨L,a,_⟩ := p093_l32 s c (p := 0) (by
    rintro ⟨t,ht,j⟩; exact r t ht j) (exp_log (by
      rw [sub_zero]; exact r _ (left_mem_Icc.mpr s)))
  have z (t) (ht : t ∈ Icc T.start T.stop) : exp (L t) = g (T.curve t) :=
    by simpa using a.2 t ht
  obtain ⟨j,w⟩ := exp_eq_exp_iff_exists_int.mp
    ((z _ (right_mem_Icc.mpr s)).trans (by
      rw [z _ (left_mem_Icc.mpr s),show T.curve T.start = T.curve T.stop from e]))
  have F : follows T.curve p T.start T.stop (fun t => ((k^n:ℕ):ℂ)*L t) :=
    ⟨continuousOn_const.mul a.1,fun t ht => by rw [exp_nat_mul,z t ht,v _ (T.inside ht)]⟩
  have B : T.run (poleAt p) = ((k^n:ℕ):ℂ)*j*τ := by
    rw [Track.run,p095_l03 T.path (fun i => m (T.inside.image_subset i)) F,w,τ]
    ring
  rw [B,mul_comm _ τ,inv_mul_cancel_left₀ tau_ne,norm_mul,
    Complex.norm_natCast,Complex.norm_intCast,Nat.cast_pow] at b
  have J : j = 0 := by
    by_contra hj
    have w : (1:ℝ) ≤ |(j:ℝ)| := by exact_mod_cast (show (1:ℤ) ≤ |j| by have := abs_pos.mpr hj; omega)
    exact (not_lt_of_ge (le_mul_of_one_le_right (by positivity) w)) b
  simp [B,J]

theorem p102_l60 (o : PlaneDomain U) (l : 1 < k) : Simply U ↔ HasRoots U k := by
  refine ⟨fun s _ d n => corollary_4_3_5 s d n k (by omega),fun h => ⟨o,?_⟩⟩
  intro A a p hp
  obtain ⟨B,e,j⟩ := a
  rw [Winding,definition_4_1_1,e _ (poleContinuous hp)]
  apply mul_eq_zero_of_right
  unfold Along p058_l90
  apply List.sum_eq_zero
  intro y hy
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  rw [vanishingTurns o.1 h l x.2 (j x hx) hp,mul_zero]
abbrev RootCriterion := @p102_l60

end Lebl.GuideToCultivatingComplexAnalysis.Chapter04
