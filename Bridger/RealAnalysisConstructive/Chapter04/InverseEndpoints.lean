import Bridger.RealAnalysisConstructive.Chapter04.Inverse

namespace Bridger.RealAnalysisConstructive.Chapter04
noncomputable section
open Chapter02 Set Filter
open scoped Topology

variable {f g G : ℝ → ℝ} {A B K D C : ℝ}

lemma rightValue (d : 0 < D) (v : UC G (Icc 0 D)) (r : EqOn G g (Ioc 0 D)) :
    Tendsto g (𝓝[>] 0) (𝓝 (G 0)) := by
  rw [← nhdsWithin_Ioc_eq_nhdsGT d]
  exact (((p156_l04.mp v).continuousOn 0 ⟨le_rfl,d.le⟩).mono
    Ioc_subset_Icc_self).tendsto.congr' (eventually_mem_nhdsWithin.mono fun _ i => r i)

lemma leftValue (c : C < 0) (v : UC G (Icc C 0)) (r : EqOn G g (Ico C 0)) :
    Tendsto g (𝓝[<] 0) (𝓝 (G 0)) := by
  rw [← nhdsWithin_Ico_eq_nhdsLT c]
  exact (((p156_l04.mp v).continuousOn 0 ⟨c.le,le_rfl⟩).mono
    Ico_subset_Icc_self).tendsto.congr' (eventually_mem_nhdsWithin.mono fun _ i => r i)

lemma rightNear (d : 0 < D) : ∀ᶠ z in 𝓝[>] (0:ℝ), z ∈ Ioc 0 D := by
  rw [← nhdsWithin_Ioc_eq_nhdsGT d]; exact self_mem_nhdsWithin

theorem p179_l75 (b : 0 < B) (e₀ : f 0 = 0) (p : PosSide f B)
    (s : SectionOn f g 0 B 0 (f B)) : UC g (Ioc 0 (f B)) := by
  have pos {z} (i : z ∈ Ioc 0 (f B)) : 0 < g z := by
    have j : z ∈ Icc 0 (f B) := ⟨i.1.le,i.2⟩
    apply (s.1 j).1.lt_of_ne
    intro w
    have t := s.2 j
    rw [← w,e₀] at t; exact i.1.ne t
  intro e q
  let a := min (e/4) B
  have t : 0 < a := lt_min (by positivity) b
  have v : a ≤ B := min_le_right _ _
  have w : a ≤ e/4 := min_le_left _ _
  obtain ⟨L,l,r⟩ := p a t v
  have aux (x) (i : x ∈ Ioc 0 (f B)) (y) (j : y ∈ Ioc 0 (f B))
      (h : |x-y| < L*a) : g y-g x ≤ e := by
    by_contra! o
    have X : x ∈ Icc 0 (f B) := ⟨i.1.le,i.2⟩
    have Y : y ∈ Icc 0 (f B) := ⟨j.1.le,j.2⟩
    have m := pos i
    have u := s.2 X
    have z := s.2 Y
    have k := (abs_lt.mp h).1
    rcases le_total a (g x) with c|c
    · have fxy := r c (show g x ≤ g y by linarith) (s.1 Y).2
      rw [u,z] at fxy
      linarith [mul_lt_mul_of_pos_left (show a < g y-g x by linarith) l]
    · obtain ⟨M,n,d⟩ := p _ m (s.1 X).2
      have left := d le_rfl c v
      have right := r le_rfl (show a ≤ g y by linarith) (s.1 Y).2
      rw [u] at left; rw [z] at right
      linarith [mul_lt_mul_of_pos_left (show a < g y-a by linarith) l,
        mul_nonneg n.le (sub_nonneg.mpr c)]
  refine ⟨_,mul_pos l t,fun x i y j h => abs_le.mpr ⟨?_,?_⟩⟩
  · linarith [aux x i y j h]
  · exact aux y j x i (by rwa [abs_sub_comm])

lemma rightSectionLimit (d : 0 < f B) (e₀ : f 0 = 0) (p : PosSide f B)
    (k : 0 < K) (u : Upper f 0 B K) (s : SectionOn f g 0 B 0 (f B))
    (v : UC G (Icc 0 (f B))) (r : EqOn G g (Ioc 0 (f B))) :
    SectionOn f G 0 B 0 (f B) := by
  have t := rightValue d v r
  have i : ∀ᶠ z in 𝓝[>] (0:ℝ), g z ∈ Icc 0 B :=
    (rightNear d).mono (fun _ j => s.1 ⟨j.1.le,j.2⟩)
  have m : G 0 ∈ Icc 0 B := isClosed_Icc.mem_of_tendsto t i
  have z : f (G 0) = 0 := by
    rcases m.1.eq_or_lt with a|a
    · rw [← a,e₀]
    · obtain ⟨l,w,y⟩ := p _ (half_pos a) ((half_lt_self a).le.trans m.2)
      have c : UC f (Icc (G 0/2) B) := fromBi ⟨min l K,K,lt_min w k,min_le_right _ _,
        fun x y' h o b => (mul_le_mul_of_nonneg_right (min_le_left _ _) (sub_nonneg.mpr o)).trans
          (y h o b),fun _ _ h => u ((half_pos a).le.trans h)⟩
      have j := (p156_l04.mp c).continuousOn _ ⟨(half_lt_self a).le,m.2⟩
      have t' : Tendsto g (𝓝[>] 0) (𝓝[Icc (G 0/2) B] (G 0)) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨t,?_⟩
        filter_upwards [t.eventually (Ioi_mem_nhds (half_lt_self a)),i] with x h b
        exact ⟨h.le,b.2⟩
      have e : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      have eq : f ∘ g =ᶠ[𝓝[>] (0:ℝ)] (fun x => x) :=
        (rightNear d).mono (fun _ h => s.2 ⟨h.1.le,h.2⟩)
      exact tendsto_nhds_unique ((j.tendsto.comp t').congr' eq) e
  constructor <;> intro x h <;> rcases h.1.eq_or_lt with a|a
  · subst x; exact m
  · rw [r ⟨a,h.2⟩]; exact s.1 h
  · subst x; exact z
  · rw [r ⟨a,h.2⟩]; exact s.2 h

theorem appendix_4_ii_one (o : 0 ≤ B) (e₀ : f 0 = 0) (d : 0 < f B) (p : PosSide f B)
    (k : 0 < K) (u : Upper f 0 B K) :
    ∃ G, SectionOn f G 0 B 0 (f B) ∧ UC G (Icc 0 (f B)) := by
  obtain ⟨g,s,h⟩ := theorem_2_2_7 o e₀ d p k u
  have b := o.lt_of_ne (by intro t; rw [← t,e₀] at d; exact lt_irrefl _ d)
  obtain ⟨F,v,r,_⟩ := corollary_4_2_13_left d (p179_l75 b e₀ p s)
  obtain ⟨_,G,w,j,_⟩ := p171_l37 d (fun _ _ i t m =>
    restrictUC (fromBi (h _ i (t.trans m))) (Icc_subset_Icc le_rfl m)) (rightValue d v r)
  exact ⟨G,rightSectionLimit d e₀ p k u s w j,w⟩

theorem appendix_4_ii_two_corrected (a : A < 0) (b : 0 < B) (e₀ : f 0 = 0)
    (n : NegSide f A) (p : PosSide f B) (k : 0 < K) (u : Upper f A B K)
    (w : PreservesSign f A B) :
    ∃ G, SectionOn f G A B (f A) (f B) ∧ UC G (Icc (f A) (f B)) := by
  obtain ⟨g,s,r,l⟩ := theorem_2_2_8_corrected a b e₀ n p k u w
  have m := p178_l20_corrected a b n p w
  have zero : (0:ℝ) ∈ Icc A B := ⟨a.le,b.le⟩
  have c : f A < 0 := (m ⟨le_rfl,(a.trans b).le⟩ zero a).trans_eq e₀
  have d : 0 < f B := e₀.symm.trans_lt (m zero ⟨(a.trans b).le,le_rfl⟩ b)
  have i : Tendsto g (𝓝[<] 0) (𝓝 0) := by
    apply Metric.tendsto_nhdsWithin_nhds.mpr
    intro e h
    obtain ⟨t,q,y,z,_⟩ := p178_l29 a b h
    have v : -t/2 ∈ Icc A B := ⟨z,by linarith⟩
    have j : f (-t/2) < 0 := (m v zero (by linarith)).trans_eq e₀
    refine ⟨_,lt_min (neg_pos.mpr c) (neg_pos.mpr j),fun x (t' : x < 0) o => ?_⟩
    rw [Real.dist_eq,sub_zero,abs_of_neg t',lt_min_iff] at o
    have X : x ∈ Icc (f A) (f B) := ⟨by linarith [o.1],(t'.trans d).le⟩
    have Y : -t/2 < g x := (m.lt_iff_lt v (s.1 X)).mp (by rw [s.2 X]; linarith [o.2])
    have Z : g x < 0 := (m.lt_iff_lt (s.1 X) zero).mp (by rw [s.2 X,e₀]; exact t')
    rw [Real.dist_eq,sub_zero,abs_of_neg Z]; linarith
  have j : Tendsto g (𝓝[>] 0) (𝓝 0) := by
    apply Metric.tendsto_nhdsWithin_nhds.mpr
    intro e h
    obtain ⟨t,q,y,_,z⟩ := p178_l29 a b h
    have v : t/2 ∈ Icc A B := ⟨by linarith,z⟩
    have o : 0 < f (t/2) := e₀.symm.trans_lt (m zero v (half_pos q))
    refine ⟨_,lt_min d o,fun x (t' : 0 < x) h' => ?_⟩
    rw [Real.dist_eq,sub_zero,abs_of_pos t',lt_min_iff] at h'
    have X : x ∈ Icc (f A) (f B) := ⟨(c.trans t').le,h'.1.le⟩
    have Y : g x < t/2 := (m.lt_iff_lt (s.1 X) v).mp (by rw [s.2 X]; exact h'.2)
    have Z : 0 < g x := (m.lt_iff_lt zero (s.1 X)).mp (by rw [s.2 X,e₀]; exact t')
    rw [Real.dist_eq,sub_zero,abs_of_pos Z]; linarith
  obtain ⟨_,F,v,h,_⟩ := lemma_4_2_24 c (fun _ _ x t y =>
    restrictUC (fromBi (l _ (x.trans t) y)) (Icc_subset_Icc x le_rfl)) i
  obtain ⟨_,G,v',h',_⟩ := p171_l37 d (fun _ _ x t y =>
    restrictUC (fromBi (r _ x (t.trans y))) (Icc_subset_Icc le_rfl y)) j
  have f₀ := tendsto_nhds_unique (leftValue c v h) i
  have g₀ := tendsto_nhds_unique (rightValue d v' h') j
  obtain ⟨H,t,u₁,u₂,_⟩ := proposition_4_2_21 c.le d.le v v' (f₀.trans g₀.symm)
  have eq : EqOn H g (Icc (f A) (f B)) := by
    intro x X
    rcases lt_trichotomy x 0 with z|z|z
    · exact (u₁ ⟨X.1,z.le⟩).trans (h ⟨X.1,z⟩)
    · subst x
      exact ((u₁ ⟨c.le,le_rfl⟩).trans f₀).trans (m.injOn zero (s.1 X) (e₀.trans (s.2 X).symm))
    · exact (u₂ ⟨z.le,X.2⟩).trans (h' ⟨z,X.2⟩)
  exact ⟨g,s,replaceUC t eq⟩

abbrev OneSidedUniformCore := @p179_l75
abbrev OneSidedInverseExtension := @appendix_4_ii_one
abbrev GlueInverseExtensions := @appendix_4_ii_two_corrected
end
end Bridger.RealAnalysisConstructive.Chapter04
