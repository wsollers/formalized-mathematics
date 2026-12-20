import Lebl.TastyBitsOfSeveralComplexVariables.Chapter01.Automorphisms

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter01
open Set Complex Function Metric Filter
open scoped Topology ComplexConjugate
variable {n : ℕ} {g : Space n → ℂ} {F G : Space n → Space n}

private lemma fill_coordinates (hg : definition_1_1_2 (UnitPolydisc n) g)
    (h : (regularSet (UnitPolydisc n) g).Nonempty)
    (hf : definition_1_3_4 (regularSet (UnitPolydisc n) g) F)
    (hm : MapsTo F (regularSet (UnitPolydisc n) g) (regularSet (UnitPolydisc n) g)) :
    ∃ H, definition_1_3_4 (UnitPolydisc n) H ∧ MapsTo H (UnitPolydisc n) (UnitPolydisc n) ∧
      EqOn H F (regularSet (UnitPolydisc n) g) := by
  let D := regularSet (UnitPolydisc n) g
  obtain ⟨p,hp⟩ := h
  have hu := (p039_l08 n).2.2.1.1
  have hn : ¬ EqOn g 0 (UnitPolydisc n) := fun he => hp.2 (he hp.1)
  have dense := (p041_l37 hu hg hn).2
  have b (i) (x) (hx : x ∈ D) : ‖F x i‖ < 1 := p013_l32.mp (hm hx).1 i
  have ext (i) := theorem_1_6_1 hu hg hn (hf i) (fun _ _ =>
    ⟨1,(eventually_mem_set.mpr self_mem_nhdsWithin).mono fun _ hx => (b i _ hx).le⟩)
  choose f hf' he _ using ext
  refine ⟨fun x i => f i x,hf',fun x hx => p013_l32.mpr (fun i => ?_),
    fun x hx => funext fun i => he i hx⟩
  have bound (y) (hy : y ∈ UnitPolydisc n) : ‖f i y‖ ≤ 1 := by
    haveI : (𝓝[D] y).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (dense hy)
    apply le_of_tendsto (((p015_l90 hu.1 (hf' i)).continuousAt
      (hu.1.mem_nhds hy)).norm.tendsto.mono_left (nhdsWithin_le_nhds (s := D)))
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [he i hz]; exact (b i z hz).le
  by_contra! h
  have e := theorem_1_2_8 hu (hf' i) hx
    ((eventually_mem_set.mpr (hu.1.mem_nhds hx)).mono fun y hy => (bound y hy).trans h) p hp.1
  rw [← e,he i hp] at h
  exact (b i p hp).not_ge h

private lemma fill_automorphism (hg : definition_1_1_2 (UnitPolydisc n) g)
    (h : (regularSet (UnitPolydisc n) g).Nonempty)
    (hf : p037_l14 (regularSet (UnitPolydisc n) g) F) :
    ∃ H, p037_l14 (UnitPolydisc n) H ∧ EqOn H F (regularSet (UnitPolydisc n) g) := by
  obtain ⟨G,hF,hG,mF,mG,lF,lG⟩ := hf
  obtain ⟨H,hH,mH,eH⟩ := fill_coordinates hg h hF mF
  obtain ⟨K,hK,mK,eK⟩ := fill_coordinates hg h hG mG
  obtain ⟨p,hp⟩ := h
  have hu := (p039_l08 n).2.2.1.1
  have hn : ¬ EqOn g 0 (UnitPolydisc n) := fun he => hp.2 (he hp.1)
  have h₁ := ((map_iff hu.1).mp hH).continuousOn
  have h₂ := ((map_iff hu.1).mp hK).continuousOn
  refine ⟨H,⟨K,hH,hK,mH,mK,?_,?_⟩,eH⟩
  · exact p041_l35 hu hg hn (h₂.comp h₁ mH) continuousOn_id
      (fun z hz => by simp [eH hz,eK (mF hz),lF hz])
  · exact p041_l35 hu hg hn (h₁.comp h₂ mK) continuousOn_id
      (fun z hz => by simp [eK hz,eH (mG hz),lG hz])

private def marked (S : Fin n → Set ℂ) := {z ∈ UnitPolydisc n | ∀ i, z i ∉ S i}

-- In a product with finitely many omitted values per coordinate, surjectivity
-- on the smaller product forces each individual factor to preserve the marks.
private lemma marks {S : Fin n → Set ℂ} (hg : definition_1_1_2 (UnitPolydisc n) g)
    (he : marked S = regularSet (UnitPolydisc n) g) (hne : (marked S).Nonempty)
    (h0 : ∀ i, (0 : ℂ) ∈ S i) (hf : p037_l14 (marked S) F) :
    ∃ (a c : Space n) (σ : Equiv.Perm (Fin n)), (∀ i, a i ∈ S i) ∧ (∀ i, ‖c i‖ = 1) ∧
      (∀ z ∈ marked S, ∀ i, F z (σ i) = c i * p039_l44 (a i) (z i)) ∧
      ∀ i t, ‖t‖ < 1 → t ∈ S i → c i * p039_l44 (a i) t ∈ S (σ i) := by
  obtain ⟨H,hH,hHF⟩ := fill_automorphism hg (he ▸ hne) (he ▸ hf)
  rw [← he] at hHF
  obtain ⟨a,θ,σ,ha,hform⟩ := exercise_1_5_3 hH
  let c := fun i => -exp ((θ i : ℂ)*I)
  have hc (i) : ‖c i‖ = 1 := by simp [c,norm_exp]
  have e (z) (hz : z ∈ marked S) (i) : F z (σ i) = c i * p039_l44 (a i) (z i) := by
    rw [← hHF hz,hform z hz.1 i]
    simp only [c,p039_l44]; ring
  obtain ⟨p,hp⟩ := hne
  have replace (j) (w : ℂ) (hw : ‖w‖ < 1) (h : w ∉ S j) : update p j w ∈ marked S := by
    refine ⟨p013_l32.mpr fun k => ?_,fun k => ?_⟩ <;> by_cases hk : k = j
    · simpa [hk]
    · rw [update_of_ne hk]; exact p013_l32.mp hp.1 k
    · simpa [hk]
    · rw [update_of_ne hk]; exact hp.2 k
  obtain ⟨G,_,_,mF,mG,_,lG⟩ := hf
  refine ⟨a,c,σ,fun i => ?_,hc,e,fun i t ht hti => ?_⟩
  · by_contra hn
    have hh := replace i (a i) (p013_l32.mp ha i) hn
    apply (mF hh).2 (σ i)
    rw [e _ hh]; simpa [p039_l44] using h0 (σ i)
  · by_contra hn
    have aux := disc_shift (p013_l32.mp ha i) ht
    have hy := replace (σ i) (c i * p039_l44 (a i) t)
      (by rw [norm_mul,hc,one_mul]; exact aux.2.1) hn
    have heq := e _ (mG hy) i
    rw [lG hy,update_self] at heq
    have heq' := mul_left_cancel₀ (norm_ne_zero_iff.mp (by simp [hc i])) heq
    have hh := congrArg (p039_l44 (a i)) heq'
    rw [aux.2.2,(disc_shift (p013_l32.mp ha i) (p013_l32.mp (mG hy).1 i)).2.2] at hh
    exact (mG hy).2 i (hh ▸ hti)

theorem exercise_1_6_3 :
    let U := {z ∈ UnitPolydisc 2 | ∀ i, z i ≠ 0}
    ∀ F : Space 2 → Space 2, p037_l14 U F ↔
      ∃ (σ : Equiv.Perm (Fin 2)) (c : Space 2), (∀ i, ‖c i‖ = 1) ∧
        ∀ z ∈ U, ∀ i, F z (σ i) = c i * z i := by
  intro U F
  let S := fun _ : Fin 2 => ({0} : Set ℂ)
  have hU : U = marked S := rfl
  let g (x : Space 2) := x 0 * x 1
  have he : marked S = regularSet (UnitPolydisc 2) g := by
    ext z; simp [marked,S,regularSet,g,Fin.forall_fin_two,mul_ne_zero_iff]
  have hn : (marked S).Nonempty :=
    ⟨fun _ => 1/2,p013_l32.mpr (fun _ => by norm_num),fun _ => by norm_num [S]⟩
  constructor
  · intro hf
    obtain ⟨a,c,σ,ha,hc,hf',_⟩ := marks (of_joint isOpen_ball (by apply Differentiable.differentiableOn; unfold g; fun_prop))
      he hn (by simp [S]) hf
    have hz : ∀ i, a i = 0 := ha
    exact ⟨σ,-c,by simp [hc],fun z h i => by simp [hf' z h,hz,p039_l44]⟩
  · rintro ⟨σ,c,hc,h⟩
    let H (z : Space 2) : Space 2 := fun j => c (σ.symm j) * z (σ.symm j)
    let G (z : Space 2) : Space 2 := fun i => (c i)⁻¹ * z (σ i)
    have hcn (i) : c i ≠ 0 := norm_ne_zero_iff.mp (by simp [hc i])
    have ho : IsOpen U := by
      rw [hU,he]
      obtain ⟨p,hp⟩ := hn
      rw [he] at hp
      exact (p041_l37 (p039_l08 2).2.2.1.1 (of_joint isOpen_ball (by apply Differentiable.differentiableOn; unfold g; fun_prop))
        (fun hh => hp.2 (hh hp.1))).1
    have eq : EqOn F H U := by
      intro z hz; funext i; simpa [H] using h z hz (σ.symm i)
    have mH : MapsTo F U U := by
      intro z hz; rw [eq hz]
      exact ⟨p013_l32.mpr fun j => by simpa [H,norm_mul,hc] using p013_l32.mp hz.1 (σ.symm j),
        fun j => mul_ne_zero (hcn _) (hz.2 _)⟩
    have mG : MapsTo G U U := fun z hz => ⟨p013_l32.mpr fun i => by
      simpa [G,norm_mul,hc] using p013_l32.mp hz.1 (σ i),
      fun i => mul_ne_zero (inv_ne_zero (hcn _)) (hz.2 _)⟩
    refine ⟨G,(map_iff ho).mpr ((show DifferentiableOn ℂ H U by unfold H; fun_prop).congr eq),
      (map_iff ho).mpr (by unfold G; fun_prop),mH,mG,?_,?_⟩
    · intro x hx; rw [eq hx]; funext i; simp [G,H,hcn]
    · intro x hx; rw [eq (mG hx)]; funext i; simp [G,H,hcn]
abbrev PuncturedBidiscAutomorphisms := exercise_1_6_3

private def triple (r : ℝ) : Set ℂ := {0,(r:ℂ),((1/2:ℝ):ℂ)}

private lemma rigid_triple {r s : ℝ} (hr : 1/3 < r) (hr' : r < 1/2)
    (hs : 1/3 < s) (hs' : s < 1/2) {a c : ℂ} (ha : a ∈ triple r) (hc : ‖c‖ = 1)
    (h : ∀ t, ‖t‖ < 1 → t ∈ triple r → c * p039_l44 a t ∈ triple s) :
    r = s ∧ ∀ z, c * p039_l44 a z = z := by
  have rp : 0 < r := by linarith
  have sp : 0 < s := by linarith
  have real {z} (hz : z ∈ triple s) : z = (‖z‖ : ℂ) := by
    rcases hz with h|h|h <;> rw [h] <;> simp [abs_of_pos sp]
  have excluded {x : ℝ} (hx : x < 1/3) (hn : x ≠ 0) : (x:ℂ) ∉ triple s := by
    simp [triple,hn,show x ≠ s by linarith,show x ≠ 1/2 by linarith]
    intro e; have := congrArg Complex.re e; norm_num at this; linarith
  have h₀ := real (h 0 (by simp) (by simp [triple]))
  simp only [p039_l44,sub_zero,mul_zero,div_one,norm_mul,hc,one_mul] at h₀
  have h₁ := h ((1/2:ℝ):ℂ) (by norm_num) (by simp [triple])
  have h₂ := h (r:ℂ) (by rw [norm_real,Real.norm_of_nonneg rp.le]; linarith)
    (by simp [triple])
  rcases ha with e|e|e
  · have h' := real h₁
    rw [norm_mul,hc,one_mul] at h'
    simp [e,p039_l44] at h'
    have eq : c = -1 := by linear_combination -2 * h'
    have form (z) : c * p039_l44 a z = z := by simp [e,eq,p039_l44]
    rw [form] at h₂
    refine ⟨?_,form⟩
    rcases h₂ with h|h|h <;> have := congrArg Complex.re h <;> simp at this <;> linarith
  · rw [e,norm_real,Real.norm_of_nonneg rp.le] at h₀
    have eq : c = 1 := mul_right_cancel₀ (ofReal_ne_zero.mpr rp.ne') (h₀.trans (one_mul _).symm)
    have hx : (r - 1/2) / (1-r*(1/2)) < 0 :=
      div_neg_of_neg_of_pos (by linarith) (by linarith)
    exact False.elim (excluded (hx.trans (by norm_num)) hx.ne
      (by simpa [eq,e,p039_l44] using h₁))
  · have eq : c = 1 := by
      rw [e,norm_real,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)] at h₀
      exact mul_right_cancel₀ (by norm_num : ((1/2:ℝ):ℂ) ≠ 0) (h₀.trans (one_mul _).symm)
    have hd : 0 < 1-(1/2)*r := by linarith
    have hx : (1/2-r) / (1-(1/2)*r) < 1/3 := (div_lt_iff₀ hd).mpr (by linarith)
    exact False.elim (excluded hx (div_pos (by linarith) hd).ne'
      (by rw [eq,e] at h₂; simpa [p039_l44,map_ofNat] using h₂))

-- Give each factor a different third mark. A factor cannot exchange
-- the two ends of its triple, nor can two different factors be swapped.
theorem exercise_1_5_7 (n : ℕ) :
    ∃ U : Set (Space n), Chapter00.p006_l08 U ∧ ∀ F, p037_l14 U F → EqOn F id U := by
  let r (i : Fin n) : ℝ := 1/2 - 1/((i.val:ℝ)+7)
  have lo (i) : 1/3 < r i := by
    have h : 1/((i.val:ℝ)+7) < 1/6 :=
      one_div_lt_one_div_of_lt (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) i.val])
    unfold r; linarith
  have hi (i) : r i < 1/2 := sub_lt_self _ (by positivity)
  have ri : Injective r := by
    intro i j h
    simp [r,one_div] at h
    exact Fin.ext h
  let S := fun i => triple (r i)
  let g (z : Space n) := ∏ i, z i * (z i - r i) * (z i - ((1/2:ℝ):ℂ))
  have hg : definition_1_1_2 (UnitPolydisc n) g := of_joint isOpen_ball (by apply Differentiable.differentiableOn; unfold g; fun_prop)
  have e : marked S = regularSet (UnitPolydisc n) g := by
    ext z
    simp [marked,S,triple,regularSet,g,Finset.prod_ne_zero_iff,mul_ne_zero_iff,sub_ne_zero,
      and_assoc]
  have hn : (marked S).Nonempty := by
    refine ⟨fun _ => -1/2,p013_l32.mpr (fun _ => by norm_num),fun i h => ?_⟩
    rcases h with h|h|h <;> have := congrArg Complex.re h <;> norm_num at this <;> linarith [lo i]
  have hu := (p039_l08 n).2.2.1.1
  refine ⟨marked S,?_,fun F hf => ?_⟩
  · rw [e] at hn ⊢
    obtain ⟨p,hp⟩ := hn
    exact ⟨(p041_l37 hu hg (fun h => hp.2 (h hp.1))).1,
      ⟨⟨p,hp⟩,exercise_1_6_5 hu hg⟩⟩
  · obtain ⟨a,c,σ,ha,hc,hF,hm⟩ := marks hg e hn (by simp [S,triple]) hf
    intro z hz
    funext i
    obtain ⟨h,h'⟩ := rigid_triple (lo i) (hi i) (lo (σ i)) (hi (σ i)) (ha i) (hc i) (hm i)
    simpa [← ri h] using (hF z hz i).trans (h' _)
abbrev RigidMarkedDomain := exercise_1_5_7

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter01
