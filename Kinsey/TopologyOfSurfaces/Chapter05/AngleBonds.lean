import Kinsey.TopologyOfSurfaces.Chapter05.AnglePlane

/-! Any two points of a connected surface are joined by a circle-valued map that turns once
around each of them and is continuous everywhere else. -/

namespace Kinsey.TopologyOfSurfaces.Chapter05.Angles
open Set Topology Filter
noncomputable section

variable {X : Type*} [TopologicalSpace X]

/-- A point with a neighborhood like the plane. -/
def Flat (p : X) : Prop := ∃ ψ : ℂ → X, IsOpenEmbedding ψ ∧ ψ 0 = p

lemma flat_chart {ψ : ℂ → X} (h : IsOpenEmbedding ψ) (a : ℂ) : Flat (ψ a) :=
  ⟨ψ ∘ (· + a),h.comp (Homeomorph.addRight a).isOpenEmbedding,by simp⟩

lemma ring_connected (r : ℝ) : IsPreconnected (Metric.ball (0 : ℂ) r \ {0}) := by
  have c : Continuous fun p : ℝ × Circle => (p.1 : ℂ)*p.2 :=
    (Complex.continuous_ofReal.comp continuous_fst).mul
      ((continuous_subtype_val (p := fun z : ℂ => z ∈ Submonoid.unitSphere ℂ)).comp continuous_snd)
  convert ((isPreconnected_Ioo (a := (0 : ℝ)) (b := r)).prod (isPreconnected_univ (α := Circle))).image _
    c.continuousOn using 1
  ext z
  constructor
  · rintro ⟨hz,hn⟩
    exact ⟨(‖z‖,dir z),⟨⟨norm_pos_iff.mpr hn,by simpa using hz⟩,mem_univ _⟩,dir_polar z⟩
  · rintro ⟨⟨s,u⟩,⟨⟨a,b⟩,-⟩,rfl⟩
    refine ⟨?_,mul_ne_zero (by exact_mod_cast ne_of_gt a) (Circle.coe_ne_zero u)⟩
    rw [mem_ball_zero_iff,norm_mul,Circle.norm_coe,Complex.norm_real,Real.norm_of_nonneg (le_of_lt a),mul_one]
    exact b

lemma Flat.punctured {p : X} (h : Flat p) {N : Set X} (hN : N ∈ 𝓝 p) :
    ∃ V ∈ 𝓝 p, V ⊆ N ∧ IsPreconnected (V \ {p}) := by
  obtain ⟨ψ,hψ,rfl⟩ := h
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (hψ.continuous.continuousAt hN)
  refine ⟨ψ '' Metric.ball 0 r,hψ.isOpenMap.image_mem_nhds (Metric.ball_mem_nhds _ hr),
    image_subset_iff.mpr sub,?_⟩
  rw [← image_singleton,← image_sdiff hψ.injective]
  exact (ring_connected r).image _ hψ.continuous.continuousOn

lemma integral_const {V : Set X} (hV : IsPreconnected V) {δ : X → ℝ} (hδ : ContinuousOn δ V)
    (h : ∀ x ∈ V, Circle.exp (δ x) = 1) : ∀ x ∈ V, ∀ y ∈ V, δ x = δ y := by
  intro x hx y hy
  have c : ContinuousOn (fun x => δ x/(2*Real.pi)) V := hδ.div_const _
  have pi := Real.two_pi_pos
  have int (x) (hx : x ∈ V) : ∃ n : ℤ, δ x/(2*Real.pi) = n := by
    obtain ⟨n,hn⟩ := Circle.exp_eq_exp.mp ((h x hx).trans Circle.exp_zero.symm)
    exact ⟨n,by rw [hn]; field_simp; ring⟩
  have pre := (hV.image _ c).ordConnected
  by_contra hne
  obtain ⟨m,hm⟩ := int x hx
  obtain ⟨n,hn⟩ := int y hy
  have mn : m ≠ n := by
    rintro rfl
    exact hne (by have := hm.trans hn.symm; field_simp at this; exact this)
  have key {m n : ℤ} (l : m < n) (a : (m : ℝ) ∈ (fun x => δ x/(2*Real.pi)) '' V)
      (b : (n : ℝ) ∈ (fun x => δ x/(2*Real.pi)) '' V) : False := by
    have l' : (m : ℝ)+1 ≤ n := by exact_mod_cast l
    obtain ⟨z,hz,e⟩ := pre.out a b (show (m : ℝ)+1/2 ∈ _ from ⟨by linarith,by linarith⟩)
    obtain ⟨k,hk⟩ := int z hz
    have : (k : ℝ) = m+1/2 := hk.symm.trans e
    have : (2*k : ℤ) = 2*m+1 := by
      have : (2*k : ℝ) = 2*m+1 := by linarith
      exact_mod_cast this
    omega
  rcases lt_or_gt_of_ne mn with l | l
  · exact key l ⟨x,hx,hm⟩ ⟨y,hy,hn⟩
  · exact key l ⟨y,hy,hn⟩ ⟨x,hx,hm⟩

/-- An angle defined off a flat point extends over it. -/
lemma angle_extends [T1Space X] {S : Set X} {p : X} (hp : Flat p) (hS : S ∈ 𝓝 p)
    {f : X → Circle} (hf : f ∈ cont S) {θ : X → ℝ} (hθ : ContinuousOn θ (S \ {p}))
    (e : ∀ x ∈ S \ {p}, Circle.exp (θ x) = f x) :
    ∃ η : X → ℝ, ContinuousOn η S ∧ (∀ x ∈ S, Circle.exp (η x) = f x) ∧ EqOn η θ (S \ {p}) := by
  classical
  obtain ⟨U,hU,US,α,hα,a⟩ := local_angle hS hf
  obtain ⟨V,hV,VU,cV⟩ := hp.punctured hU
  have diff : ∀ x ∈ V \ {p}, ∀ y ∈ V \ {p}, θ x-α x = θ y-α y := by
    refine integral_const cV ((hθ.mono ?_).sub (hα.mono ?_)) fun x hx => ?_
    · exact sdiff_subset_sdiff_left (VU.trans US)
    · exact sdiff_subset.trans VU
    · rw [Circle.exp_sub,e x ⟨US (VU hx.1),hx.2⟩,a x (VU hx.1),div_self']
  obtain ⟨c,hc,hc1⟩ : ∃ c, (∀ x ∈ V \ {p}, θ x = α x+c) ∧ Circle.exp c = 1 := by
    rcases (V \ {p}).eq_empty_or_nonempty with h | ⟨y,hy⟩
    · exact ⟨0,by simp [h],by simp⟩
    · refine ⟨θ y-α y,fun x hx => by linarith [diff x hx y hy],?_⟩
      rw [Circle.exp_sub,e y ⟨US (VU hy.1),hy.2⟩,a y (VU hy.1),div_self']
  have near_eq : ∀ x ∈ V, Function.update θ p (α p+c) x = α x+c := by
    intro x hx
    by_cases h : x = p
    · subst h; simp
    · rw [Function.update_of_ne h]; exact hc x ⟨hx,h⟩
  refine ⟨Function.update θ p (α p+c),?_,?_,fun x hx => Function.update_of_ne hx.2 _ _⟩
  · intro x hx
    by_cases h : x = p
    · subst h
      have : ContinuousAt (fun y => α y+c) x := (hα.continuousAt hU).add continuousAt_const
      exact (this.congr (eventually_of_mem hV fun y hy => (near_eq y hy).symm)).continuousWithinAt
    · have o : S \ {p} ∈ 𝓝[S] x := by
        rw [sdiff_eq]; exact inter_mem self_mem_nhdsWithin
          (mem_nhdsWithin_of_mem_nhds (isOpen_compl_singleton.mem_nhds h))
      have := (hθ x ⟨hx,h⟩).mono_of_mem_nhdsWithin o
      refine this.congr_of_eventuallyEq ?_ (Function.update_of_ne h _ _)
      filter_upwards [o] with y hy
      exact Function.update_of_ne hy.2 _ _
  · intro x hx
    by_cases h : x = p
    · subst h
      rw [near_eq x (mem_of_mem_nhds hV),Circle.exp_add,hc1,mul_one,a x (mem_of_mem_nhds hU)]
    · rw [Function.update_of_ne h]; exact e x ⟨hx,h⟩

/-- A function with an angle around a missing point can be changed near it, by a function with
an angle, so as to become continuous there. -/
lemma fill [T4Space X] {S N : Set X} {p : X} {f : X → Circle} (hS : S ∈ 𝓝 p) (hN : N ∈ 𝓝 p)
    (hf : f ∈ cont (S \ {p})) (h : f ∈ near p) :
    ∃ k ∈ cont S, EqOn k f Nᶜ ∧ f*k⁻¹ ∈ ang (S \ {p}) := by
  classical
  obtain ⟨U,hU,L,cL,e⟩ := h
  have O : interior (U ∩ N ∩ S) ∈ 𝓝 p := interior_mem_nhds.mpr (inter_mem (inter_mem hU hN) hS)
  obtain ⟨W,hW,cW,WO⟩ := exists_mem_nhds_isClosed_subset O
  obtain ⟨W',hW',cW',WW⟩ := exists_mem_nhds_isClosed_subset (interior_mem_nhds.mpr hW)
  obtain ⟨χ,χ0,χ1,-⟩ := exists_continuous_zero_one_of_isClosed cW' isOpen_interior.isClosed_compl
    (disjoint_compl_right_iff_subset.mpr WW)
  let O := interior (U ∩ N ∩ S)
  have OU : O ⊆ U := interior_subset.trans (inter_subset_left.trans inter_subset_left)
  have cL' : ContinuousOn L (O \ {p}) := cL.mono (sdiff_subset_sdiff_left OU)
  have oO : IsOpen (O \ {p}) := isOpen_interior.sdiff isClosed_singleton
  let α (x : X) : ℝ := if x ∈ W then χ x*L x else L x
  have hα : ∀ x, α x = χ x*L x := by
    intro x
    by_cases hx : x ∈ W
    · exact if_pos hx
    · have := χ1 (show x ∈ (interior W)ᶜ from fun h => hx (interior_subset h))
      rw [show α x = L x from if_neg hx,this]; simp
  let k (x : X) : Circle := if x ∈ W then Circle.exp (χ x*L x) else f x
  have kO : ∀ x ∈ O \ {p}, k x = Circle.exp (χ x*L x) := by
    intro x hx
    by_cases h : x ∈ W
    · exact if_pos h
    · have := χ1 (show x ∈ (interior W)ᶜ from fun h' => h (interior_subset h'))
      rw [show k x = f x from if_neg h,this]
      simpa using (e x ⟨OU hx.1,hx.2⟩).symm
  let β (x : X) : ℝ := if x ∈ W then (1-χ x)*L x else 0
  have βO : ∀ x, β x = (1-χ x)*L x := by
    intro x
    by_cases h : x ∈ W
    · exact if_pos h
    · have := χ1 (show x ∈ (interior W)ᶜ from fun h' => h (interior_subset h'))
      rw [show β x = 0 from if_neg h,this]; simp
  refine ⟨k,?_,fun x hx => if_neg fun h => hx (interior_subset (WO h)).1.2,β,?_,?_⟩
  · intro x hx
    by_cases hp : x = p
    · subst hp
      have : ContinuousAt (fun _ : X => (1 : Circle)) x := continuousAt_const
      refine (this.congr ?_).continuousWithinAt
      filter_upwards [hW',hW] with y hy hy'
      rw [show k y = _ from if_pos hy',χ0 hy]; simp
    · by_cases hO : x ∈ O
      · have : ContinuousAt (fun y => Circle.exp (χ y*L y)) x :=
          Circle.exp.continuous.continuousAt.comp
            (χ.continuous.continuousAt.mul (cL'.continuousAt (oO.mem_nhds ⟨hO,hp⟩)))
        refine (this.congr ?_).continuousWithinAt
        filter_upwards [oO.mem_nhds ⟨hO,hp⟩] with y hy
        exact (kO y hy).symm
      · have hxW : x ∉ W := fun h => hO (WO h)
        have o : S \ {p} ∈ 𝓝[S] x := by
          rw [sdiff_eq]; exact inter_mem self_mem_nhdsWithin
            (mem_nhdsWithin_of_mem_nhds (isOpen_compl_singleton.mem_nhds hp))
        have := (hf x ⟨hx,hp⟩).mono_of_mem_nhdsWithin o
        refine this.congr_of_eventuallyEq ?_ (if_neg hxW)
        filter_upwards [mem_nhdsWithin_of_mem_nhds (cW.isOpen_compl.mem_nhds hxW)] with y hy
        exact if_neg hy
  · intro x hx
    by_cases hO : x ∈ O
    · refine ContinuousAt.continuousWithinAt ?_
      rw [show β = fun x => (1-χ x)*L x from funext βO]
      exact (continuousAt_const.sub χ.continuous.continuousAt).mul (cL'.continuousAt (oO.mem_nhds ⟨hO,hx.2⟩))
    · have hxW : x ∉ W := fun h => hO (WO h)
      refine ContinuousAt.continuousWithinAt ((continuousAt_const (y := (0 : ℝ))).congr ?_)
      filter_upwards [cW.isOpen_compl.mem_nhds hxW] with y hy
      exact (if_neg hy).symm
  · intro x hx
    change _ = f x*(k x)⁻¹
    by_cases h : x ∈ W
    · rw [show β x = _ from if_pos h,show k x = _ from if_pos h,← Circle.exp_neg,
        ← e x ⟨OU (WO h),hx.2⟩,← Circle.exp_add]
      congr 1; ring
    · rw [show β x = _ from if_neg h,show k x = _ from if_neg h]; simp

/-- Some map turns once around `p` and around `q` and is continuous elsewhere. -/
def Bond (p q : X) : Prop := p = q ∨ ∃ g ∈ cont ({p,q}ᶜ : Set X), Once p g ∧ Once q g

lemma Bond.symm {p q : X} (h : Bond p q) : Bond q p := by
  rcases h with h | ⟨g,a,b,c⟩
  · exact .inl h.symm
  · exact .inr ⟨g,by rwa [pair_comm],c,b⟩

lemma Bond.trans [T4Space X] {p q r : X} (h : Bond p q) (k : Bond q r) : Bond p r := by
  rcases h with rfl | ⟨g,cg,gp,gq⟩
  · exact k
  rcases k with rfl | ⟨k,ck,kq,kr⟩
  · exact .inr ⟨g,cg,gp,gq⟩
  by_cases pr : p = r
  · exact .inl pr
  by_cases pq : p = q
  · subst pq; exact .inr ⟨k,ck,kq,kr⟩
  by_cases qr : q = r
  · subst qr; exact .inr ⟨g,cg,gp,gq⟩
  have near1 {a b c : X} {g : X → Circle} (h : g ∈ cont ({a,b}ᶜ : Set X)) (h1 : c ≠ a) (h2 : c ≠ b) :
      g ∈ near c := near_of_cont ((Set.toFinite {a,b}).isClosed.isOpen_compl.mem_nhds (by simp [h1,h2])) h
  have step (k : X → Circle) (ck : k ∈ cont ({q,r}ᶜ : Set X)) (kr : Once r k) (hn : g*k ∈ near q) :
      Bond p r := by
    have c : g*k ∈ cont (({p,r}ᶜ : Set X) \ {q}) := by
      refine mul_mem (cont_mono ?_ cg) (cont_mono ?_ ck)
      · rintro x ⟨a,b⟩; simp only [mem_compl_iff,mem_insert_iff,mem_singleton_iff] at *; tauto
      · rintro x ⟨a,b⟩; simp only [mem_compl_iff,mem_insert_iff,mem_singleton_iff] at *; tauto
    have o : ({p,r}ᶜ : Set X) ∈ 𝓝 q :=
      (Set.toFinite {p,r}).isClosed.isOpen_compl.mem_nhds (by simp [Ne.symm pq,qr])
    obtain ⟨N,hN,cN,sub⟩ := exists_mem_nhds_isClosed_subset o
    obtain ⟨l,cl,el,-⟩ := fill o hN c hn
    have same {x : X} (hx : x ∈ ({p,r} : Set X)) : g*k =ᶠ[𝓝 x] l := by
      filter_upwards [cN.isOpen_compl.mem_nhds fun h => sub h hx] with y hy
      exact (el hy).symm
    have once {x : X} (hx : x ∈ ({p,r} : Set X)) (h : Once x (g*k)) : Once x l := by
      have e : l = (g*k)*((g*k)⁻¹*l) := by group
      rw [e]
      refine h.mul (near_congr (one_mem _) ?_)
      filter_upwards [(same hx).filter_mono nhdsWithin_le_nhds] with y hy
      change 1 = ((g*k) y)⁻¹*l y
      rw [hy,inv_mul_cancel]
    refine .inr ⟨l,cl,once (by simp) (gp.mul (near1 ck pq pr)),once (by simp) ?_⟩
    rw [mul_comm]
    exact kr.mul (near1 cg (Ne.symm pr) (Ne.symm qr))
  rcases gq.compare kq with h | h
  · exact step k ck kr h
  · exact step k⁻¹ (inv_mem ck) kr.inv h

end
end Kinsey.TopologyOfSurfaces.Chapter05.Angles
