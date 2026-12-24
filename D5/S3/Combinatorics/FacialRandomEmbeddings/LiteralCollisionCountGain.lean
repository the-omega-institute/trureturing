/- GID: D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralCollisionCountGain
   generality: I
   mirror-B: D5/B/S3/Combinatorics/FacialRandomEmbeddings/LiteralCollisionCountGain
   mirror-E: none(waiver:literal-signed-word-count-gain)
   anchors: []
   utility: none
   digest: Exact support and Pearson divergence gains from the physical cap count. -/
import D5.S3.Combinatorics.FacialRandomEmbeddings.LiteralCollisionCountMinimax

namespace UniformFibreDecoder
open FiniteDecoder
open scoped BigOperators
variable {W A : Type*} [Fintype W] [DecidableEq W] [DecidableEq A]
noncomputable section

/-- Conditioning on a nested uniform event turns conditional TV into a
weighted acceptance defect. Zero-event fibres use the original row. -/
theorem acceptance_defect (S E : Finset W) (he : E ⊆ S) (f : W → A)
    (hne : E.Nonempty) (a : labels S f) :
    tv (row S S f a) (row S E f a) =
      if weight S E f a = 0 then 0 else
        1-(E.card:ℚ)/S.card * weight S E f a / weight S S f a := by
  have hs := source_nonempty S f a
  have hs' : (0:ℚ)<(fibre S f a.val).card := by exact_mod_cast hs.card_pos
  have he' : (0:ℚ)<E.card := by exact_mod_cast hne.card_pos
  have hS : (0:ℚ)<S.card := by exact_mod_cast (hne.mono he).card_pos
  by_cases h : (fibre E f a.val).Nonempty
  · have hcard : (0:ℚ)<(fibre E f a.val).card := by exact_mod_cast h.card_pos
    have hw : weight S E f a ≠ 0 := (div_pos hcard he').ne'
    rw [ite_eq_right hw]
    have sub : fibre E f a.val ⊆ fibre S f a.val := by
      intro w hw
      exact Finset.mem_filter.mpr ⟨he (Finset.mem_filter.mp hw).1,(Finset.mem_filter.mp hw).2⟩
    simp only [row,hs,h,ite_true,uniform_tv_nested _ _ sub h]
    unfold weight
    congr 1
    field_simp
  · have hempty : fibre E f a.val = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    have hw : weight S E f a = 0 := by simp [weight,hempty]
    simp [hw,row,hs,h,tv]

/-- The one-sided weighted distances are a support defect and a Pearson
chi-square defect of the observed laws themselves. -/
theorem acceptance_weighted (S E : Finset W) (he : E ⊆ S) (f : W → A)
    (hne : E.Nonempty) :
    let p := weight S S f
    let q := weight S E f
    let α := (E.card:ℚ)/S.card
    risk p (row S S f) (row S E f) =
      1-α-(∑ a : labels S f, if q a=0 then p a else 0) ∧
    risk q (row S S f) (row S E f) =
      1-α-α*(∑ a : labels S f,(q a-p a)^2/p a) := by
  dsimp only
  let p := weight S S f
  let q := weight S E f
  let α := (E.card:ℚ)/S.card
  have hp (a : labels S f) : 0<p a := by
    unfold p weight
    exact div_pos (by exact_mod_cast (source_nonempty S f a).card_pos)
      (by exact_mod_cast (hne.mono he).card_pos)
  have hp1 : ∑ a,p a=1 := mass S S (Finset.Subset.refl _) f (hne.mono he)
  have hq1 : ∑ a,q a=1 := mass S E he f hne
  have hD (a : labels S f) : tv (row S S f a) (row S E f a)=
      if q a=0 then 0 else 1-α*q a/p a := acceptance_defect S E he f hne a
  have hP (a : labels S f) : p a * tv (row S S f a) (row S E f a)=
      p a-α*q a-(if q a=0 then p a else 0) := by
    rw [hD]
    by_cases h:q a=0
    · simp [h]
    · rw [ite_eq_right h,ite_eq_right h]
      field_simp [(hp a).ne']; ring
  have hQ (a : labels S f) : q a * tv (row S S f a) (row S E f a)=
      q a-α*(q a-p a)^2/p a-α*(2*q a-p a) := by
    rw [hD]
    by_cases h:q a=0
    · rw [ite_eq_left h,h]
      field_simp [(hp a).ne']
      ring
    · rw [ite_eq_right h]
      field_simp [(hp a).ne']
      ring
  constructor
  · change (∑ a,p a*tv (row S S f a) (row S E f a))=_
    simp_rw [hP]
    rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,hp1,hq1,mul_one]
  · change (∑ a,q a*tv (row S S f a) (row S E f a))=_
    simp_rw [hQ,div_eq_mul_inv]
    have hsum : (∑ a : labels S f, ((2:ℚ)*q a-p a))=1 := by
      rw [Finset.sum_sub_distrib,←Finset.mul_sum,hp1,hq1]
      norm_num
    rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib]
    simp_rw [mul_assoc]
    rw [←Finset.mul_sum,←Finset.mul_sum,hq1,hsum,mul_one]
    ring

#print axioms acceptance_defect
#print axioms acceptance_weighted
end
end UniformFibreDecoder

namespace ActualDiamondDecoder
open scoped BigOperators
open DiamondExterior DiamondLiteralPartition DiamondDirectedJoin
open DiamondCapOwnedMarkGluing.CyclicFlags DiamondCapLabelledDeficit
open FiniteDecoder UniformFibreDecoder
noncomputable section

theorem cap_mark_one (a : Fin 64) : returnType a=2 → mark a=1 := by
  have h := DiamondLiteralMarkTable.inventory_of_exterior 2 2 [] 1
  dsimp only at h
  have hk : encoded (caps ([(2 : Fin 64)].map returnType))
      (swaps ([(2 : Fin 64)].map returnType))=2 := by decide
  have hr (w : Fin 64) : ownedMarkCount w (rawConsWord 2 [])=mark w := by
    simpa only [hk,mark] using ownedMarkCountExact w 2 []
  simp only [hr,hk] at h
  have hcap : (Finset.univ.filter (fun w : Fin 64 => returnType w=2)).card=18 := by decide
  have hsub : (Finset.univ.filter (fun w : Fin 64 => returnType w=2 ∧ mark w=1)) ⊆
    (Finset.univ.filter (fun w : Fin 64 => returnType w=2)) := by
    intro w hw
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hw ⊢
    exact hw.1
  have hc' : (Finset.univ.filter (fun w : Fin 64 => returnType w=2 ∧ mark w=1)).card=18 := h
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcap,hc'])
  intro ha
  have hm : a∈(Finset.univ.filter (fun w : Fin 64 => returnType w=2)) := by simp [ha]
  rw [←heq] at hm
  exact (Finset.mem_filter.mp hm).2.2

/-- A collision-free word has at least δ noncaps, hence the extra cap
count is bounded by the actual free-site shortfall, not a surrogate. -/
theorem collision_count_ceiling {n : ℕ} (R : Finset (Fin (n+2))) (δ : ℕ)
    (hR : 2≤R.card) {w : Fin (n+2)→Fin 64} (hw : w∈collisionFree R δ) :
    capCount w+δ≤n+2 := by
  have hm := (Finset.mem_filter.mp hw).2
  have hp := (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2
  have hc : 2≤(typePositions w 2).card := hR.trans (Finset.card_le_card hp.1)
  have hmt : literalOwnedMarkTotal w=∑ i,mark (w i) :=
    Finset.sum_congr rfl fun i _=>cyclic_ownedMarkCount_of_two_caps w i hc
  have hl (i : Fin (n+2)) : mark (w i)+(if returnType (w i)=2 then 1 else 0)≤2 := by
    by_cases hi : returnType (w i)=2
    · simp [hi,cap_mark_one (w i) hi]
    · rcases hm i with h|h <;> simp [hi,h]
  have hb := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hl i)
  rw [Finset.sum_add_distrib,←Finset.sum_filter] at hb
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_univ,Fintype.card_fin] at hb
  rw [←hmt,hp.2] at hb
  change n+2+δ+capCount w≤(n+2)*2 at hb
  omega

#print axioms cap_mark_one
#print axioms collision_count_ceiling

/-- With shortfall at least two there is a physical count above the
entire collision-free support: one mark-three site replaces two mark-two sites. -/
theorem physical_tail_nonempty {n : ℕ} (R : Finset (Fin (n+2))) (δ : ℕ)
    (hR : 2≤R.card) (hd2 : 2≤δ) (hδ : δ≤n+2-R.card) :
    ∃ w ∈ physical R δ, n+2<capCount w+δ := by
  classical
  have hd' : δ-1≤(Finset.univ \ R).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
    omega
  obtain ⟨D,hDR,hD⟩ := Finset.exists_subset_card_eq hd'
  have hDne : D.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨d,hd⟩ := hDne
  have hc : ∃ c : Fin 64, returnType c=2 ∧ mark c=1 := by
    have h : (Finset.univ.filter (fun w : Fin 64 => returnType w=2)).card=18 := by decide
    obtain ⟨c,hc⟩ := Finset.card_pos.mp (by rw [h]; decide : 0 < (Finset.univ.filter (fun w : Fin 64 => returnType w=2)).card)
    exact ⟨c,(Finset.mem_filter.mp hc).2,cap_mark_one c (Finset.mem_filter.mp hc).2⟩
  have hk : encoded (caps ([(2 : Fin 64)].map returnType))
      (swaps ([(2 : Fin 64)].map returnType))=2 := by decide
  have hr (w : Fin 64) : ownedMarkCount w (rawConsWord 2 [])=mark w := by
    simpa only [hk,mark] using ownedMarkCountExact w 2 []
  have htwo : ∃ a : Fin 64, returnType a=0 ∧ mark a=2 := by
    have h := DiamondLiteralMarkTable.inventory_of_exterior 0 2 [] 2
    dsimp only at h
    simp only [hr,hk] at h
    have hc' : (Finset.univ.filter (fun w : Fin 64 => returnType w=0 ∧ mark w=2)).card=4 := h
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (by rw [hc']; decide : 0 < (Finset.univ.filter (fun w : Fin 64 => returnType w=0 ∧ mark w=2)).card)
    exact ⟨a,(Finset.mem_filter.mp ha).2⟩
  have hthree : ∃ a : Fin 64, returnType a=0 ∧ mark a=3 := by
    have h := DiamondLiteralMarkTable.inventory_of_exterior 0 2 [] 3
    dsimp only at h
    simp only [hr,hk] at h
    have hc' : (Finset.univ.filter (fun w : Fin 64 => returnType w=0 ∧ mark w=3)).card=8 := h
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (by rw [hc']; decide : 0 < (Finset.univ.filter (fun w : Fin 64 => returnType w=0 ∧ mark w=3)).card)
    exact ⟨a,(Finset.mem_filter.mp ha).2⟩
  obtain ⟨c,hct,hcm⟩ := hc
  obtain ⟨a,hat,ham⟩ := htwo
  obtain ⟨b,hbt,hbm⟩ := hthree
  let w : Fin (n+2)→Fin 64 := fun i=>if i=d then b else if i∈D then a else c
  have hcaps : typePositions w 2 = Finset.univ \ D := by
    ext i
    by_cases hi : i=d
    · subst i; simp [typePositions,w,hbt,hd]
    · by_cases hD' : i∈D <;> simp [typePositions,w,hi,hD',hat,hct]
  have hpin : R⊆typePositions w 2 := by
    intro i hi
    rw [hcaps]
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun h=> (Finset.mem_sdiff.mp (hDR h)).2 hi⟩
  have hc2 : 2≤(typePositions w 2).card := hR.trans (Finset.card_le_card hpin)
  have hm (i : Fin (n+2)) : mark (w i)=1+(if i∈D then 1 else 0)+(if i=d then 1 else 0) := by
    by_cases hi : i=d
    · subst i; simp [w,hbm,hd]
    · by_cases hD' : i∈D <;> simp [w,hi,hD',ham,hcm]
  have ht : literalOwnedMarkTotal w=n+2+δ := by
    unfold literalOwnedMarkTotal
    simp_rw [cyclic_ownedMarkCount_of_two_caps w _ hc2]
    change (∑ i,mark (w i))=n+2+δ
    simp_rw [hm]
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.sum_filter]
    simp [hD]
    omega
  refine ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hpin,ht⟩,?_⟩
  unfold capCount
  rw [hcaps,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin,hD]
  omega

#print axioms physical_tail_nonempty

end
end ActualDiamondDecoder

namespace UniformFibreDecoder
open scoped BigOperators
open FiniteDecoder
variable {W A : Type*} [Fintype W] [DecidableEq W] [DecidableEq A]
noncomputable section

theorem strict_half_bound_of_leak (S E : Finset W) (he : E⊆S) (f : W→A)
    (hne : E.Nonempty) (hleak : ∃ a : labels S f, weight S E f a=0) :
    ∃ K : labels S f → W→ℚ,
      (∀ a,∑ w,K a w=1) ∧ (∀ a w,0≤K a w) ∧
      (∀ a w,f w≠a.val → K a w=0) ∧
      max (risk (weight S S f) (row S S f) K)
          (risk (weight S E f) (row S E f) K) < (1-(E.card:ℚ)/S.card)/2 := by
  let p := weight S S f
  let q := weight S E f
  let F := row S S f
  let G := row S E f
  let α := (E.card:ℚ)/S.card
  let c := 1-α
  let X := risk p F G
  let Y := risk q F G
  have hp (a : labels S f) : 0<p a := by
    unfold p weight
    exact div_pos (by exact_mod_cast (source_nonempty S f a).card_pos)
      (by exact_mod_cast (hne.mono he).card_pos)
  have ha : 0≤α := by unfold α; positivity
  obtain ⟨a0,ha0⟩ := hleak
  have hsum : 0<(∑ a : labels S f, if q a=0 then p a else 0) := by
    apply Finset.sum_pos'
    · intro a _; split <;> have := hp a <;> linarith
    · refine ⟨a0,Finset.mem_univ _,?_⟩
      rw [ite_eq_left ha0]; exact hp a0
  have hχ : 0≤(∑ a : labels S f,(q a-p a)^2/p a) :=
    Finset.sum_nonneg fun a _=>div_nonneg (sq_nonneg _) (hp a).le
  have h := acceptance_weighted S E he f hne
  have hX : X<c := by
    have hh : X=c-(∑ a : labels S f, if q a=0 then p a else 0) := h.1
    linarith
  have hY : Y≤c := by
    have hh : Y=c-α*(∑ a : labels S f,(q a-p a)^2/p a) := h.2
    linarith [mul_nonneg ha hχ]
  have hX0 : 0≤X := Finset.sum_nonneg fun a _=>mul_nonneg (hp a).le (tv_nonneg _ _)
  have hY0 : 0≤Y := Finset.sum_nonneg fun a _=>mul_nonneg (weight_nonneg S E f a) (tv_nonneg _ _)
  have hc : 0<c := hX0.trans_lt hX
  have hcX : 0<c+X := by linarith
  let θ : ℚ := c/(c+X)
  have hθ0 : 0≤θ := div_nonneg hc.le hcX.le
  have hθ1 : θ≤1 := (div_le_one₀ hcX).2 (by linarith)
  have hθX : θ*X<c/2 := by
    unfold θ
    rw [div_mul_eq_mul_div]
    apply (div_lt_div_iff₀ hcX (by norm_num : (0:ℚ)<2)).2
    nlinarith [mul_pos hc (sub_pos.mpr hX)]
  have hθY : (1-θ)*Y<c/2 := by
    have h1 : 1-θ=X/(c+X) := by
      unfold θ
      field_simp
      ring
    rw [h1]
    have hh := mul_le_mul_of_nonneg_left hY (div_nonneg hX0 hcX.le)
    apply hh.trans_lt
    rw [div_mul_eq_mul_div]
    apply (div_lt_div_iff₀ hcX (by norm_num : (0:ℚ)<2)).2
    nlinarith [mul_pos hc (sub_pos.mpr hX)]
  let K := mix (fun _=>θ) F G
  have hlegal := mix_is_legal (fun (_ : labels S f)=>θ) F G (fun a w=>f w=a.val)
      (fun _=>⟨hθ0,hθ1⟩) (row_mass S S f) (row_mass S E f)
      (row_nonneg S S f) (row_nonneg S E f) (row_legal S S f) (row_legal S E f)
  refine ⟨K,hlegal.1,hlegal.2.1,hlegal.2.2,?_⟩
  apply max_lt
  · have hh := (mix_risks p q F G (fun _=>θ) (fun _=>⟨hθ0,hθ1⟩)).1
    change risk p F K=∑ a,p a*tv (F a) (G a)*θ at hh
    rw [hh,←Finset.sum_mul]
    change X*θ<c/2
    rw [mul_comm]
    exact hθX
  · have hh := (mix_risks p q F G (fun _=>θ) (fun _=>⟨hθ0,hθ1⟩)).2
    change risk q G K=∑ a,q a*tv (F a) (G a)*(1-θ) at hh
    rw [hh,←Finset.sum_mul]
    change Y*(1-θ)<c/2
    rw [mul_comm]
    exact hθY

#print axioms strict_half_bound_of_leak
end
end UniformFibreDecoder

namespace ActualDiamondDecoder
open scoped BigOperators
open FiniteDecoder UniformFibreDecoder
noncomputable section

/-- The actual cap count strictly improves the blind half-distance bound
whenever collisions become possible. This connects the original finite
physical carrier to a strict statistical decision gain. -/
theorem literal_strict_count_gain {n : ℕ} (R : Finset (Fin (n+2))) (δ : ℕ)
    (hR : 2≤R.card) (h2 : 2≤δ) (hδ : δ≤n+2-R.card) :
    let S := physical R δ
    let E := collisionFree R δ
    ∃ K : labels S capCount → (Fin (n+2)→Fin 64)→ℚ,
      (∀ a,∑ w,K a w=1) ∧ (∀ a w,0≤K a w) ∧
      (∀ a w,capCount w≠a.val→K a w=0) ∧
      max (risk (weight S S capCount) (row S S capCount) K)
          (risk (weight S E capCount) (row S E capCount) K) <
          (1-(E.card:ℚ)/S.card)/2 := by
  dsimp only
  let S := physical R δ
  let E := collisionFree R δ
  have he := collision_subset R δ
  have hne := actual_collision_nonempty R δ hR hδ
  obtain ⟨w,hw,ht⟩ := physical_tail_nonempty R δ hR h2 hδ
  let a : labels S capCount := ⟨capCount w,Finset.mem_image.mpr ⟨w,hw,rfl⟩⟩
  have hemp : fibre E capCount a.val=∅ := by
    apply Finset.not_nonempty_iff_eq_empty.mp
    intro hn
    obtain ⟨v,hv⟩ := hn
    have hv' := Finset.mem_filter.mp hv
    have hbound := collision_count_ceiling R δ hR hv'.1
    have heq : capCount v=capCount w := hv'.2
    omega
  have hq : weight S E capCount a=0 := by simp [weight,hemp]
  exact strict_half_bound_of_leak S E he capCount hne ⟨a,hq⟩

#print axioms literal_strict_count_gain

/-- The attained exact physical minimax risk itself is strictly below the
blind midpoint risk, not just a heuristic candidate. -/
theorem literal_minimax_strict_gain {n : ℕ} (R : Finset (Fin (n+2))) (δ : ℕ)
    (hR : 2≤R.card) (h2 : 2≤δ) (hδ : δ≤n+2-R.card) :
    let S := physical R δ
    let E := collisionFree R δ
    ∃ K : labels S capCount → (Fin (n+2)→Fin 64)→ℚ,
      (∀ a,∑ w,K a w=1) ∧ (∀ a w,0≤K a w) ∧
      (∀ a w,capCount w≠a.val→K a w=0) ∧
      risk (weight S S capCount) (row S S capCount) K=
        risk (weight S E capCount) (row S E capCount) K ∧
      risk (weight S S capCount) (row S S capCount) K <
        (1-(E.card:ℚ)/S.card)/2 ∧
      ∀ L : labels S capCount → (Fin (n+2)→Fin 64)→ℚ,
        risk (weight S S capCount) (row S S capCount) K≤
          max (risk (weight S S capCount) (row S S capCount) L)
              (risk (weight S E capCount) (row S E capCount) L) := by
  dsimp only
  obtain ⟨_,_,x,K,_,_,hm,hn,hs,he,_,hmin⟩ :=
    literal_physical_count_minimax R δ hR hδ
  obtain ⟨L,_,_,_,hL⟩ := literal_strict_count_gain R δ hR h2 hδ
  exact ⟨K,hm,hn,hs,he,(hmin L).trans_lt hL,hmin⟩

#print axioms literal_minimax_strict_gain

end
end ActualDiamondDecoder
