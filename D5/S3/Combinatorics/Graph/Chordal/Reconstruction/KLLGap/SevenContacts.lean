/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/KLLGap/SevenContacts
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Signed contact forms of a seven-dimensional maximal equiangular tight frame. -/
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.FrameContacts

/-! Local scalar contact inequalities for the seven-dimensional frame. -/

namespace KLLChordalGap

open Finset

noncomputable def sevenProfile (p w : Fin 7 → ℝ) : ℝ :=
  if 0 < dot p w then 1 else -1

theorem dot_neg_l (x y : Fin 7 → ℝ) : dot (-x) y = -dot x y := by
  simp [dot, ← sum_neg_distrib]

theorem dot_neg_r (x y : Fin 7 → ℝ) : dot x (-y) = -dot x y := by
  rw [dot_symm, dot_neg_l, dot_symm]

private theorem dot_smul_l (r : ℝ) (x y : Fin 7 → ℝ) :
    dot (r • x) y = r * dot x y := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, mul_assoc, mul_sum]

private theorem dot_add_l (x y z : Fin 7 → ℝ) : dot (x+y) z = dot x z + dot y z := by
  simp [dot, add_mul, sum_add_distrib]

private theorem dot_sum_l {I : Type*} (s : Finset I) (v : I → Fin 7 → ℝ) (x : Fin 7 → ℝ) :
    dot (∑ i ∈ s, v i) x = ∑ i ∈ s, dot (v i) x := by
  unfold dot
  simp only [Finset.sum_apply, sum_mul]
  exact sum_comm

private theorem label_self (v : Fin 28 → Fin 7 → ℝ) (hv : ∀ i, dot (v i) (v i)=1)
    (p : Fin 7 → ℝ) {i : Fin 28} (hp : p=v i ∨ p= -v i) : dot p p=1 := by
  rcases hp with rfl | rfl <;> simp [dot_neg_l, dot_neg_r, hv]

theorem label_pair (v : Fin 28 → Fin 7 → ℝ)
    (hoff : ∀ i j, i ≠ j → |dot (v i) (v j)|=1/3)
    (p : Fin 7 → ℝ) {i j : Fin 28} (hp : p=v i ∨ p= -v i) (hij : i ≠ j) :
    dot p (v j)=1/3 ∨ dot p (v j)= -(1/3) := by
  apply (abs_eq (by norm_num : (0:ℝ) ≤ 1/3)).mp
  rcases hp with rfl | rfl <;> simp [dot_neg_l, hoff i j hij]

private theorem label_curl (v : Fin 28 → Fin 7 → ℝ) (x p : Fin 7 → ℝ)
    (hx : ∀ j, |dot (v j) x| ≤ 1) {i : Fin 28} (hp : p=v i ∨ p= -v i) :
    dot p x ≤ 1 := by
  apply (le_abs_self _).trans
  rcases hp with rfl | rfl <;> simp [dot_neg_l, hx]

private theorem profile_signed_column (v : Fin 28 → Fin 7 → ℝ) (p : Fin 7 → ℝ)
    {j : Fin 28} (c : Fin 7 → ℝ) (hc : c=v j ∨ c= -v j) (ht : 0 < dot p c) :
    sevenProfile p (v j) • v j = c := by
  rcases hc with rfl | rfl
  · simp [sevenProfile, ht]
  · rw [dot_neg_r] at ht
    have hn : ¬ 0 < dot p (v j) := by linarith
    simp [sevenProfile, hn]

theorem profile_unit (p w : Fin 7 → ℝ) : |sevenProfile p w| = 1 := by
  unfold sevenProfile
  split <;> norm_num

private theorem profile_column (v : Fin 28 → Fin 7 → ℝ) (p x : Fin 7 → ℝ)
    {j : Fin 28} (c : Fin 7 → ℝ) (hc : c=v j ∨ c= -v j) (ht : 0 < dot p c) :
    sevenProfile p (v j) * dot (v j) x = dot c x := by
  rw [← dot_smul_l, profile_signed_column v p c hc ht]

theorem profile_equal_on_shared (v : Fin 28 → Fin 7 → ℝ) (p q : Fin 7 → ℝ)
    {j : Fin 28} (c : Fin 7 → ℝ) (hc : c=v j ∨ c= -v j)
    (hp : 0 < dot p c) (hq : 0 < dot q c) :
    sevenProfile p (v j) * sevenProfile q (v j) = 1 := by
  rcases hc with rfl | rfl
  · simp [sevenProfile, hp, hq]
  · rw [dot_neg_r] at hp hq
    have hn : ¬ 0 < dot p (v j) := by linarith
    have hn' : ¬ 0 < dot q (v j) := by linarith
    norm_num [sevenProfile, hn, hn']

theorem signed_support_data (v : Fin 28 → Fin 7 → ℝ)
    (hv : ∀ i, dot (v i) (v i)=1) (hoff : ∀ i j, i ≠ j → |dot (v i) (v j)|=1/3)
    (hframe : ∀ x : Fin 7 → ℝ, (∑ j, dot x (v j) • v j) = (4:ℝ) • x)
    {i k : Fin 28} (hik : i ≠ k) (p q : Fin 7 → ℝ)
    (hp : p=v i ∨ p= -v i) (hq : q=v k ∨ q= -v k)
    {c : ℝ} (hc : dot p q = c) (_hc' : c=1/3 ∨ c= -(1/3)) :
    ∃ S : Finset (Fin 28), ∃ col : Fin 28 → Fin 7 → ℝ,
      (∀ j ∈ S, j ≠ i ∧ j ≠ k ∧ dot p (col j)=1/3 ∧ dot q (col j)=1/3 ∧
        (col j = v j ∨ col j = -v j)) ∧
      (c=1/3 → S.card=16 ∧ ∑ j ∈ S, col j = (4:ℝ) • (p+q)) ∧
      (c= -(1/3) → S.card=10 ∧ ∑ j ∈ S, col j = (5:ℝ) • (p+q)) := by
  obtain ⟨S,col,hcol,hsum,hcard⟩ :=
    shared_columns_sum v hik p q hp hq (by norm_num : (0:ℝ) < 1/3) hv hc
      (fun j hj hk => ⟨label_pair v hoff p hp hj.symm, label_pair v hoff q hq hk.symm⟩)
      hframe
  have hnot (j : Fin 28) (hj : j ∈ S) : j ≠ i ∧ j ≠ k := by
    constructor
    · intro he
      subst j
      have ht := (hcol i hj).1
      rcases hp with rfl | rfl <;> rcases (hcol i hj).2.2 with h | h <;>
        rw [h] at ht <;> norm_num [dot_neg_l, dot_neg_r, hv] at ht
    · intro he
      subst j
      have ht := (hcol k hj).2.1
      rcases hq with rfl | rfl <;> rcases (hcol k hj).2.2 with h | h <;>
        rw [h] at ht <;> norm_num [dot_neg_l, dot_neg_r, hv] at ht
  refine ⟨S,col,fun j hj => ⟨(hnot j hj).1,(hnot j hj).2,hcol j hj⟩,?_ ,?_⟩
  · intro h
    rw [h] at hcard hsum
    have hn : (S.card : ℝ) = 16 := by linarith only [hcard]
    refine ⟨by exact_mod_cast hn, ?_⟩
    funext a
    have he := congrFun hsum a
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at he ⊢
    linarith only [he]
  · intro h
    rw [h] at hcard hsum
    have hn : (S.card : ℝ) = 10 := by linarith only [hcard]
    refine ⟨by exact_mod_cast hn, ?_⟩
    funext a
    have he := congrFun hsum a
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at he ⊢
    linarith only [he]

private theorem sum_eval_shared (v : Fin 28 → Fin 7 → ℝ) (p q x : Fin 7 → ℝ)
    (S : Finset (Fin 28)) (col : Fin 28 → Fin 7 → ℝ) {r : ℝ}
    (hcol : ∀ j ∈ S, dot p (col j)=1/3 ∧ (col j=v j ∨ col j= -v j))
    (h : ∑ j ∈ S, col j = r • (p+q)) :
    (∑ j ∈ S, sevenProfile p (v j) * dot (v j) x) = r*(dot p x+dot q x) := by
  calc
    _ = ∑ j ∈ S, dot (col j) x := sum_congr rfl fun j hj =>
      profile_column v p x (col j) (hcol j hj).2 (by rw [(hcol j hj).1]; norm_num)
    _ = _ := by rw [← dot_sum_l, h, dot_smul_l, dot_add_l]

private theorem sum_eval_profile (v : Fin 28 → Fin 7 → ℝ) (p q : Fin 7 → ℝ)
    (S : Finset (Fin 28)) (col : Fin 28 → Fin 7 → ℝ)
    (hcol : ∀ j ∈ S, dot p (col j)=1/3 ∧ dot q (col j)=1/3 ∧ (col j=v j ∨ col j= -v j)) :
    (∑ j ∈ S, sevenProfile p (v j) * sevenProfile q (v j)) = S.card := by
  convert sum_congr (s₂ := S) rfl (fun j hj =>
    profile_equal_on_shared v p q (col j) (hcol j hj).2.2
      (by rw [(hcol j hj).1]; norm_num) (by rw [(hcol j hj).2.1]; norm_num)) using 1
  simp

private theorem profile_folds (v : Fin 28 → Fin 7 → ℝ) (p : Fin 7 → ℝ)
    {i : Fin 28} (hp : p=v i ∨ p= -v i) (hv : ∀ i, dot (v i) (v i)=1) :
    sevenProfile p (v i) • v i = p := by
  apply profile_signed_column v p p hp
  rw [label_self v hv p hp]
  norm_num

theorem phase_companion (v : Fin 28 → Fin 7 → ℝ)
    (hoff : ∀ i j, i ≠ j → |dot (v i) (v j)|=1/3)
    (p : Fin 7 → ℝ) {i : Fin 28} (hp : p=v i ∨ p= -v i) :
    ∃ k, i ≠ k ∧ ∃ q, (q=v k ∨ q= -v k) ∧ dot p q=1/3 := by
  obtain ⟨k,hk⟩ := exists_ne i
  refine ⟨k,hk.symm,?_⟩
  rcases label_pair v hoff p hp hk.symm with h | h
  · exact ⟨v k,Or.inl rfl,h⟩
  · exact ⟨-v k,Or.inr rfl,by rw [dot_neg_r,h]; ring⟩

private theorem sum_on_support (S : Finset (Fin 28)) (f : Fin 28 → ℝ) :
    (∑ j, if j ∈ S then f j else 0) = ∑ j ∈ S, f j := by
  rw [← sum_filter]
  simp

private theorem seven_positive_form (v : Fin 28 → Fin 7 → ℝ)
    (hv : ∀ i, dot (v i) (v i)=1) (hoff : ∀ i j, i ≠ j → |dot (v i) (v j)|=1/3)
    (hframe : ∀ x : Fin 7 → ℝ, (∑ j, dot x (v j) • v j) = (4:ℝ) • x)
    {i k : Fin 28} (hik : i ≠ k) (p q : Fin 7 → ℝ)
    (hp : p=v i ∨ p= -v i) (hq : q=v k ∨ q= -v k)
    (hc : dot p q = 1/3) :
    ∃ c : Fin 28 → ℝ,
      (∑ j, |c j|) ≤ 1 ∧ (∀ j, |c j| ≤ 1/16) ∧
      (∀ x, (∀ j, |dot (v j) x| ≤ 1) → (∑ j,c j*dot (v j) x) ≤ 1/2) ∧
      (∑ j,c j*sevenProfile p (v j)) = 1 ∧
      (∑ j,c j*sevenProfile q (v j)) = 1 := by
  classical
  obtain ⟨S,col,hcol,hpos,_⟩ := signed_support_data v hv hoff hframe hik p q hp hq hc (Or.inl rfl)
  obtain ⟨hN,hS⟩ := hpos rfl
  let c (j : Fin 28) := if j ∈ S then sevenProfile p (v j)/16 else 0
  have hEval (r : Fin 28 → ℝ) :
      (∑ j, c j * r j) = (1/16:ℝ)*∑ j ∈ S, sevenProfile p (v j)*r j := by
    rw [mul_sum]
    simp only [c, ite_mul, zero_mul]
    rw [sum_on_support]
    exact sum_congr rfl fun j _ => by ring
  have habs (j : Fin 28) : |c j| = if j ∈ S then (1/16:ℝ) else 0 := by
    by_cases hj : j ∈ S <;> simp [c,hj,abs_div,profile_unit] <;> norm_num
  have hL1 : (∑ j, |c j|) = 1 := by
    simp_rw [habs]
    rw [sum_on_support]
    simp only [sum_const,nsmul_eq_mul,hN]
    norm_num
  have heq : ∀ (r : Fin 28 → ℝ), (∀ j ∈ S, sevenProfile p (v j)*r j = 1) →
      (∑ j,c j*r j) = 1 := by
    intro r hr
    rw [hEval, sum_congr rfl hr]
    norm_num [hN]
  refine ⟨c,hL1.le,fun j => by rw [habs]; split <;> norm_num,?_,?_,?_⟩
  · intro x hx
    rw [hEval, sum_eval_shared v p q x S col
      (fun j hj => ⟨(hcol j hj).2.2.1,(hcol j hj).2.2.2.2⟩) hS]
    linarith [label_curl v x p hx hp,label_curl v x q hx hq]
  · exact heq _ (fun j hj => profile_equal_on_shared v p p (col j) (hcol j hj).2.2.2.2
      (by rw [(hcol j hj).2.2.1]; norm_num) (by rw [(hcol j hj).2.2.1]; norm_num))
  · exact heq _ (fun j hj => profile_equal_on_shared v p q (col j) (hcol j hj).2.2.2.2
      (by rw [(hcol j hj).2.2.1]; norm_num) (by rw [(hcol j hj).2.2.2.1]; norm_num))

private theorem seven_negative_form (v : Fin 28 → Fin 7 → ℝ)
    (hv : ∀ i, dot (v i) (v i)=1) (hoff : ∀ i j, i ≠ j → |dot (v i) (v j)|=1/3)
    (hframe : ∀ x : Fin 7 → ℝ, (∑ j, dot x (v j) • v j) = (4:ℝ) • x)
    {i k : Fin 28} (hik : i ≠ k) (p q : Fin 7 → ℝ)
    (hp : p=v i ∨ p= -v i) (hq : q=v k ∨ q= -v k)
    (hc : dot p q = -(1/3)) :
    ∃ c : Fin 28 → ℝ,
      (∑ j, |c j|) ≤ 1 ∧ (∀ j, |c j| ≤ 1/4) ∧
      (∀ x, (∑ j,c j*dot (v j) x) = 0) ∧
      (∑ j,c j*sevenProfile p (v j)) = 1/2 ∧
      (∑ j,c j*sevenProfile q (v j)) = 1/2 := by
  classical
  obtain ⟨S,col,hcol,_,hneg⟩ := signed_support_data v hv hoff hframe hik p q hp hq hc (Or.inr rfl)
  obtain ⟨hN,hS⟩ := hneg rfl
  have hiS : i ∉ S := fun h => (hcol i h).1 rfl
  have hkS : k ∉ S := fun h => (hcol k h).2.1 rfl
  let c (j : Fin 28) :=
    (if j ∈ S then sevenProfile p (v j)/20 else 0) -
      (if j=i then sevenProfile p (v i)/4 else 0) -
      (if j=k then sevenProfile q (v k)/4 else 0)
  have hEval (r : Fin 28 → ℝ) :
      (∑ j, c j * r j) = (1/20:ℝ)*∑ j ∈ S, sevenProfile p (v j)*r j
        - sevenProfile p (v i)*r i/4 - sevenProfile q (v k)*r k/4 := by
    have hs : (∑ j, (if j ∈ S then sevenProfile p (v j)/20 else 0)*r j) =
        (1/20:ℝ)*∑ j ∈ S, sevenProfile p (v j)*r j := by
      rw [mul_sum]
      simp only [ite_mul, zero_mul]
      rw [sum_on_support]
      exact sum_congr rfl fun j _ => by ring
    simp only [c,sub_mul,sum_sub_distrib]
    rw [hs]
    simp only [ite_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]
    ring
  have habs (j : Fin 28) :
      |c j| = (if j ∈ S then (1/20:ℝ) else 0) +
        (if j=i then (1/4:ℝ) else 0) + (if j=k then (1/4:ℝ) else 0) := by
    by_cases hji : j=i
    · subst j
      norm_num [c,hiS,hik,abs_div,profile_unit]
    by_cases hjk : j=k
    · subst j
      norm_num [c,hkS,hik.symm,abs_div,profile_unit]
    by_cases hj : j ∈ S <;> norm_num [c,hji,hjk,hj,abs_div,profile_unit]
  have hL1 : (∑ j, |c j|) = 1 := by
    simp only [habs,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
    rw [sum_on_support]
    simp only [sum_const,nsmul_eq_mul,hN]
    norm_num
  have hcap (j : Fin 28) : |c j| ≤ 1/4 := by
    rw [habs]
    by_cases hji : j=i
    · subst j
      norm_num [hiS,hik]
    by_cases hjk : j=k
    · subst j
      norm_num [hkS,hik.symm]
    by_cases hj : j ∈ S <;> norm_num [hj,hji,hjk]
  have hpp : dot p p=1 := label_self v hv p hp
  have hqq : dot q q=1 := label_self v hv q hq
  have hcp : ¬ 0 < dot q p := by rw [dot_symm q p,hc]; norm_num
  have hcq : ¬ 0 < dot p q := by rw [hc]; norm_num
  have hfold (r x : Fin 7 → ℝ) {j : Fin 28} (hr : r=v j ∨ r= -v j) :
      sevenProfile r (v j)*dot (v j) x=dot r x :=
    profile_column v r x r hr (by rw [label_self v hv r hr]; norm_num)
  have hfoldP (r p : Fin 7 → ℝ) {j : Fin 28} (hr : r=v j ∨ r= -v j)
      (hne : dot p r ≠ 0) :
      sevenProfile r (v j)*sevenProfile p (v j)=sevenProfile p r := by
    rcases hr with rfl | h
    · rw [sevenProfile, hv, ite_eq_left (by norm_num : (0:ℝ) < 1), one_mul]
    rw [h]
    have hself : sevenProfile (-v j) (v j) = -1 := by
      norm_num [sevenProfile,dot_neg_l,hv]
    rw [hself, neg_one_mul]
    unfold sevenProfile
    rw [dot_neg_r]
    by_cases hh : 0 < dot p (v j)
    · have hhn : ¬ 0 < -dot p (v j) := by linarith
      norm_num [hh,hhn]
    · have hhn : 0 < -dot p (v j) := by
        rw [h, dot_neg_r] at hne
        exact lt_of_le_of_ne (neg_nonneg.mpr (le_of_not_gt hh)) hne.symm
      norm_num [hh,hhn]
  have hprof (r : Fin 7 → ℝ) (hr : ∀ j ∈ S, dot r (col j)=1/3) :
      (∑ j ∈ S, sevenProfile p (v j)*sevenProfile r (v j)) = 10 := by
    rw [sum_eval_profile v p r S col
      (fun j hj => ⟨(hcol j hj).2.2.1,hr j hj,(hcol j hj).2.2.2.2⟩),hN]
    norm_num
  refine ⟨c,hL1.le,hcap,?_,?_,?_⟩
  · intro x
    rw [hEval,sum_eval_shared v p q x S col
      (fun j hj => ⟨(hcol j hj).2.2.1,(hcol j hj).2.2.2.2⟩) hS,
      hfold p x hp,hfold q x hq]
    ring
  · rw [hEval,hprof p (fun j hj => (hcol j hj).2.2.1),
      hfoldP p p hp (by rw [hpp]; norm_num),hfoldP q p hq (by rw [hc]; norm_num)]
    norm_num [sevenProfile,hpp,hcq]
  · rw [hEval,hprof q (fun j hj => (hcol j hj).2.2.2.1),
      hfoldP p q hp (by rw [dot_symm q p,hc]; norm_num),hfoldP q q hq (by rw [hqq]; norm_num)]
    norm_num [sevenProfile,hqq,hcp]

/-- The strip form separates both profiles from admissible curls by one half. -/
theorem seven_strip_form (v : Fin 28 → Fin 7 → ℝ)
    (hv : ∀ i, dot (v i) (v i)=1) (hoff : ∀ i j, i ≠ j → |dot (v i) (v j)|=1/3)
    (hframe : ∀ x : Fin 7 → ℝ, (∑ j, dot x (v j) • v j) = (4:ℝ) • x)
    {i k : Fin 28} (p q : Fin 7 → ℝ) (hp : p=v i ∨ p= -v i) (hq : q=v k ∨ q= -v k)
    (hcompat : p=q ∨ i ≠ k) :
    ∃ (c : Fin 28 → ℝ) (a : ℝ),
      (∑ j, |c j|) ≤ 1 ∧ (∀ j, |c j| ≤ 1/4) ∧
      (∀ x, (∀ j, |dot (v j) x| ≤ 1) → (∑ j,c j*dot (v j) x) ≤ a) ∧
      a+1/2 ≤ (∑ j,c j*sevenProfile p (v j)) ∧
      a+1/2 ≤ (∑ j,c j*sevenProfile q (v j)) := by
  have pos (p q : Fin 7 → ℝ) {i k : Fin 28} (hik : i ≠ k)
      (hp : p=v i ∨ p= -v i) (hq : q=v k ∨ q= -v k) (hc : dot p q=1/3) :=
    seven_positive_form v hv hoff hframe hik p q hp hq hc
  rcases hcompat with rfl | hik
  · obtain ⟨l,hil,w,hw,hpw⟩ := phase_companion v hoff p hp
    obtain ⟨c,h1,h2,h3,h4,_⟩ := pos p w hil hp hw hpw
    exact ⟨c,1/2,h1,fun j => (h2 j).trans (by norm_num),h3, by linarith,by linarith⟩
  have hdot : dot p q=1/3 ∨ dot p q= -(1/3) := by
    rcases hq with rfl | rfl
    · exact label_pair v hoff p hp hik
    · rw [dot_neg_r]
      rcases label_pair v hoff p hp hik with h | h <;> rw [h] <;> norm_num
  rcases hdot with hc | hc
  · obtain ⟨c,h1,h2,h3,h4,h5⟩ := pos p q hik hp hq hc
    exact ⟨c,1/2,h1,fun j => (h2 j).trans (by norm_num),h3,by linarith,by linarith⟩
  · obtain ⟨c,h1,h2,h3,h4,h5⟩ := seven_negative_form v hv hoff hframe hik p q hp hq hc
    exact ⟨c,0,h1,h2,fun x _ => (h3 x).le,by linarith,by linarith⟩

private theorem profile_sum_is_ten (v : Fin 28 → Fin 7 → ℝ)
    (hv : ∀ i, dot (v i) (v i)=1) (hoff : ∀ i j, i ≠ j → |dot (v i) (v j)|=1/3)
    (hframe : ∀ x : Fin 7 → ℝ, (∑ j, dot x (v j) • v j) = (4:ℝ) • x)
    (p : Fin 7 → ℝ) {i : Fin 28} (hp : p=v i ∨ p= -v i) :
    (∑ j, sevenProfile p (v j) • v j) = (10:ℝ) • p := by
  have hnonself (j : Fin 28) (hj : j ∉ ({i} : Finset (Fin 28))) :
      sevenProfile p (v j) = 3 * dot p (v j) := by
    have hi : i ≠ j := by simpa [ne_comm] using hj
    rcases label_pair v hoff p hp hi with he | he <;> norm_num [sevenProfile,he]
  have hself : dot p (v i) • v i = p := by
    rcases hp with h | h
    · rw [h,hv,one_smul]
    · rw [h,dot_neg_l,hv,neg_one_smul]
  let S := univ.erase i
  have hsum : ∑ j ∈ S, dot p (v j) • v j = (3:ℝ) • p := by
    have he := sum_erase_add univ (fun j => dot p (v j) • v j) (mem_univ i)
    rw [hself,hframe] at he
    change (∑ j ∈ S, dot p (v j) • v j)+p = (4:ℝ) • p at he
    calc
      _ = (4:ℝ) • p - p := eq_sub_of_add_eq he
      _ = _ := by module
  have he := sum_erase_add univ (fun j => sevenProfile p (v j) • v j) (mem_univ i)
  rw [profile_folds v p hp hv] at he
  rw [← he]
  have hact : ∑ j ∈ S, sevenProfile p (v j) • v j = (3:ℝ) • ∑ j ∈ S, dot p (v j) • v j := by
    rw [smul_sum]
    apply sum_congr rfl
    intro j hj
    rw [hnonself j (by simpa using ne_of_mem_erase hj),mul_smul]
  change (∑ j ∈ S, sevenProfile p (v j) • v j)+p = _
  rw [hact,hsum]
  module

/-- Two edges of an equal-label ear have at least eighteen total signed deficits. -/
theorem seven_equal_ear_loss (v : Fin 28 → Fin 7 → ℝ)
    (hv : ∀ i, dot (v i) (v i)=1) (hoff : ∀ i j, i ≠ j → |dot (v i) (v j)|=1/3)
    (hframe : ∀ x : Fin 7 → ℝ, (∑ j, dot x (v j) • v j) = (4:ℝ) • x)
    (p : Fin 7 → ℝ) {i : Fin 28} (hp : p=v i ∨ p= -v i)
    (r₁ r₂ r₃ : Fin 28 → ℝ) (x : Fin 7 → ℝ)
    (hrows : ∀ j, r₁ j+r₂ j-r₃ j=dot (v j) x)
    (hcap : ∀ j, |r₃ j| ≤ 1) (hx : ∀ j, |dot (v j) x| ≤ 1) :
    18 ≤ ∑ j, ((1-sevenProfile p (v j)*r₁ j) + (1-sevenProfile p (v j)*r₂ j)) := by
  let σ (j : Fin 28) := sevenProfile p (v j)
  have hs : (∑ j, σ j*dot (v j) x) = 10*dot p x := by
    simp_rw [← dot_smul_l]
    rw [← dot_sum_l, show (∑ j, σ j • v j)=(10:ℝ) • p from profile_sum_is_ten v hv hoff hframe p hp,
      dot_smul_l]
  have hcap' (j : Fin 28) : σ j*r₃ j ≤ 1 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,show |σ j|=1 from profile_unit p (v j),one_mul]
    exact hcap j
  have heq (j : Fin 28) : 1-σ j*dot (v j) x ≤
      (1-σ j*r₁ j)+(1-σ j*r₂ j) := by
    rw [← hrows j]
    linarith only [hcap' j]
  have hsum := sum_le_sum (fun j (_ : j ∈ (univ : Finset (Fin 28))) => heq j)
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul,mul_one,card_univ,Fintype.card_fin, hs] at hsum
  exact (show (18:ℝ) ≤ 28-10*dot p x by linarith [label_curl v x p hx hp]).trans hsum

/-- Distinct positively paired transit labels force a sum of eight signed deficits. -/
theorem seven_positive_contact_loss (v : Fin 28 → Fin 7 → ℝ)
    (hv : ∀ i, dot (v i) (v i)=1) (hoff : ∀ i j, i ≠ j → |dot (v i) (v j)|=1/3)
    (hframe : ∀ x : Fin 7 → ℝ, (∑ j, dot x (v j) • v j) = (4:ℝ) • x)
    {i k : Fin 28} (hik : i ≠ k) (p q : Fin 7 → ℝ)
    (hp : p=v i ∨ p= -v i) (hq : q=v k ∨ q= -v k) (hc : dot p q=1/3)
    (r₁ r₂ r₃ : Fin 28 → ℝ) (x : Fin 7 → ℝ)
    (hrows : ∀ j, r₁ j+r₂ j-r₃ j=dot (v j) x)
    (hcap₁ : ∀ j, |r₁ j| ≤ 1) (hcap₂ : ∀ j, |r₂ j| ≤ 1)
    (hcap₃ : ∀ j, |r₃ j| ≤ 1) (hx : ∀ j, |dot (v j) x| ≤ 1) :
    8 ≤ ∑ j, ((1-sevenProfile p (v j)*r₁ j) + (1-sevenProfile q (v j)*r₂ j)) := by
  obtain ⟨S,col,hcol,hpos,_⟩ :=
    signed_support_data v hv hoff hframe hik p q hp hq hc (Or.inl rfl)
  obtain ⟨hN,hS⟩ := hpos rfl
  let σ (j : Fin 28) := sevenProfile p (v j)
  let τ (j : Fin 28) := sevenProfile q (v j)
  have heq (j : Fin 28) (hj : j ∈ S) : σ j=τ j := by
    have he := profile_equal_on_shared v p q (col j) (hcol j hj).2.2.2.2
      (by rw [(hcol j hj).2.2.1]; norm_num) (by rw [(hcol j hj).2.2.2.1]; norm_num)
    change σ j*τ j=1 at he
    rcases (abs_eq (show (0:ℝ) ≤ 1 by norm_num)).mp (profile_unit p (v j)) with hp | hp <;>
      change σ j = _ at hp <;> rw [hp] at he ⊢ <;> linarith
  have hs : (∑ j ∈ S, σ j*dot (v j) x) ≤ 8 := by
    change (∑ j ∈ S, sevenProfile p (v j)*dot (v j) x) ≤ _
    rw [sum_eval_shared v p q x S col
      (fun j hj => ⟨(hcol j hj).2.2.1,(hcol j hj).2.2.2.2⟩) hS]
    linarith [label_curl v x p hx hp,label_curl v x q hx hq]
  have hval (j : Fin 28) (hj : j ∈ S) :
      1-σ j*dot (v j) x ≤ (1-σ j*r₁ j)+(1-τ j*r₂ j) := by
    have hbound : σ j*r₃ j ≤ 1 := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul,show |σ j|=1 from profile_unit p (v j),one_mul]
      exact hcap₃ j
    rw [← heq j hj,← hrows j]
    linarith only [hbound]
  have hsup (r : Fin 28 → ℝ) (w : Fin 7 → ℝ) (hr : ∀ j, |r j| ≤ 1) (j : Fin 28) :
      sevenProfile w (v j)*r j ≤ 1 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,profile_unit,one_mul]
    exact hr j
  calc
    _ ≤ (S.card:ℝ) - ∑ j ∈ S, σ j*dot (v j) x := by rw [hN]; norm_num; linarith
    _ = ∑ j ∈ S, (1-σ j*dot (v j) x) := by simp [sum_sub_distrib,hN]
    _ ≤ ∑ j ∈ S, ((1 - σ j * r₁ j) + (1 - τ j * r₂ j)) := sum_le_sum hval
    _ ≤ ∑ j, ((1 - σ j * r₁ j) + (1 - τ j * r₂ j)) := by
      apply sum_le_sum_of_subset_of_nonneg (subset_univ S)
      intro j _ _
      exact add_nonneg (sub_nonneg.mpr (hsup r₁ p hcap₁ j))
        (sub_nonneg.mpr (hsup r₂ q hcap₂ j))

end KLLChordalGap
