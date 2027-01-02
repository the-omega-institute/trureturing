/- GID: D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalCore
   generality: I
   mirror-B: D5/B/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalCore
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Signed shared-axis tensor obstruction and squarefree outcome no-go from the literal quaternionic modal chart. -/
import D5.S3.Quantum.Measurement.HigherUnbiased.RankTwoModalTensorCore


set_option autoImplicit false
open scoped BigOperators
noncomputable section


namespace D5.S3.Quantum.Measurement.HigherUnbiased.RankTwoModalCore

open D5.S3.Quantum.Measurement.HigherUnbiased.RankTwoModalTensorCore

variable {n m : ℕ}

/-- A shared first axis and opposite transverse rotation coefficients kill the forbidden tensor at every third mode. -/
theorem single_edge_a_tensor_zero (U V W : ContrastBasis n m)
    (a b c : Fin m → Fin 3 → ℝ)
    (h : ∀ p q r, dot (a q) (b r)*tensor U p q r +
      dot (b p) (c q)*tensor W p q r - dot (a p) (c r)*tensor V p q r=0)
    (p q r : Fin m) (ha : a p=a q)
    (hopp : dot (b q) (c p) = -dot (b p) (c q))
    (hne : dot (b p) (c q) ≠ 0) : tensor W p q r=0 := by
  have h₁ := h p q r
  have h₂ := h q p r
  rw [tensor_swap12 U q p r,tensor_swap12 V q p r,tensor_swap12 W q p r,hopp,ha] at h₂
  rw [ha] at h₁
  have hh : dot (b p) (c q)*tensor W p q r=0 := by linarith
  exact (mul_eq_zero.mp hh).resolve_left hne

/-- A shared second axis kills the second forbidden tensor by swapping the outer modes. -/
theorem single_edge_b_tensor_zero (U V W : ContrastBasis n m)
    (a b c : Fin m → Fin 3 → ℝ)
    (h : ∀ p q r, dot (a q) (b r)*tensor U p q r +
      dot (b p) (c q)*tensor W p q r - dot (a p) (c r)*tensor V p q r=0)
    (p q r : Fin m) (hb : b p=b q)
    (hopp : dot (a q) (c p) = -dot (a p) (c q))
    (hne : dot (a p) (c q) ≠ 0) : tensor V p q r=0 := by
  have h₁ := h p r q
  have h₂ := h q r p
  rw [tensor_swap23 U p r q,tensor_swap23 V p r q,tensor_swap23 W p r q,hb] at h₁
  rw [tensor_swap13 U q r p,tensor_swap13 V q r p,tensor_swap13 W q r p,
    tensor_swap23 U p r q,tensor_swap23 V p r q,tensor_swap23 W p r q,hopp,hb] at h₂
  have hh : dot (a p) (c q)*tensor V p q r=0 := by linarith
  exact (mul_eq_zero.mp hh).resolve_left hne

/-- A shared third axis kills the third forbidden tensor by swapping the last two modes. -/
theorem single_edge_c_tensor_zero (U V W : ContrastBasis n m)
    (a b c : Fin m → Fin 3 → ℝ)
    (h : ∀ p q r, dot (a q) (b r)*tensor U p q r +
      dot (b p) (c q)*tensor W p q r - dot (a p) (c r)*tensor V p q r=0)
    (p q r : Fin m) (hc : c p=c q)
    (hopp : dot (a q) (b p) = -dot (a p) (b q))
    (hne : dot (a p) (b q) ≠ 0) : tensor U p q r=0 := by
  have h₁ := h r p q
  have h₂ := h r q p
  rw [tensor_swap13 U r p q,tensor_swap13 V r p q,tensor_swap13 W r p q,
    tensor_swap12 U q p r,tensor_swap12 V q p r,tensor_swap12 W q p r,hc] at h₁
  rw [tensor_swap13 U r q p,tensor_swap13 V r q p,tensor_swap13 W r q p,hopp,hc] at h₂
  have hh : dot (a p) (b q)*tensor U p q r=0 := by linarith
  exact (mul_eq_zero.mp hh).resolve_left hne

/-- A literal squared contrast column is reconstructed from its supported coefficient set. -/
theorem square_support_reconstruct (T : ContrastBasis n m) (i : Fin m)
    (C : Finset (Fin m)) (h : ∀ k, k∉C → tensor T i i k=0) (a : Fin n) :
    (T.val a i)^2 = 1/(n:ℝ)+∑ k ∈ C, tensor T i i k * T.val a k := by
  rw [pow_two,tensor_reconstruct]
  simp only [ite_true]
  congr 1
  symm
  apply Finset.sum_subset (Finset.subset_univ C)
  intro k hk hkC
  rw [h k hkC,zero_mul]

/-- Disjoint literal square-support sets force positive product norm. -/
theorem disjoint_square_product (T : ContrastBasis n m) (i j : Fin m)
    (C D : Finset (Fin m)) (hdisj : Disjoint C D)
    (hi : ∀ k, k∉C → tensor T i i k=0)
    (hj : ∀ k, k∉D → tensor T j j k=0) :
    ∑ a, (T.val a i)^2 * (T.val a j)^2 = 1/(n:ℝ) := by
  have hnorm : ∑ a, (T.val a j)^2=1 := by simpa [pow_two] using T.columnGram j j
  calc
    _ = ∑ a, (1/(n:ℝ)+∑ k ∈ C, tensor T i i k*T.val a k)*(T.val a j)^2 := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [square_support_reconstruct T i C hi a]
    _ = (1/(n:ℝ))*(∑ a,(T.val a j)^2)+
        ∑ k ∈ C, tensor T i i k*(∑ a,T.val a k*(T.val a j)^2) := by
      simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      ring
    _ = _ := by
      rw [hnorm,mul_one]
      have hz : ∑ k ∈ C, tensor T i i k*(∑ a,T.val a k*(T.val a j)^2)=0 := by
        apply Finset.sum_eq_zero
        intro k hk
        have hkD : k∉D := fun hmem => (Finset.disjoint_left.mp hdisj) hk hmem
        have hh : (∑ a,T.val a k*(T.val a j)^2)=tensor T j j k := by
          unfold tensor
          apply Finset.sum_congr rfl
          intro a ha
          ring
        rw [hh,hj k hkD,mul_zero]
      rw [hz,add_zero]

/-- A selected forbidden tensor cannot have both disjoint square supports and zero mixed tensor. -/
theorem zero_mixed_disjoint_square_no_go (T : ContrastBasis n m) (hn : n≠0)
    {i j : Fin m} (hij : i≠j) (C D : Finset (Fin m)) (hdisj : Disjoint C D)
    (hi : ∀ k, k∉C → tensor T i i k=0)
    (hj : ∀ k, k∉D → tensor T j j k=0)
    (hm : ∀ k, tensor T i j k=0) : False := by
  have hprod (a : Fin n) : T.val a i*T.val a j=0 := by
    rw [tensor_reconstruct]
    simp [hij,hm]
  have h := disjoint_square_product T i j C D hdisj hi hj
  have hz : ∑ a,(T.val a i)^2*(T.val a j)^2=0 := by
    apply Finset.sum_eq_zero
    intro a ha
    calc _ = (T.val a i*T.val a j)^2 := by ring
         _ = 0 := by rw [hprod a]; simp
  rw [hz] at h
  have hnR : (n:ℝ)≠0 := by exact_mod_cast hn
  exact (div_ne_zero one_ne_zero hnR) h.symm

/-- Orthogonality of two actual disjoint component kernels. -/
theorem kernel_disjoint_inner (T : ContrastBasis n m) (C D : Finset (Fin m))
    (hn : n≠0) (hdisj : Disjoint C D) (a b : Fin n) :
    ∑ x, componentKernel T C a x * componentKernel T D b x = 1/(n:ℝ) := by
  conv_lhs => simp only [componentKernel]
  -- Keep the first kernel intact while expanding the second.
  change (∑ x, componentKernel T C a x * (1/(n:ℝ)+∑ j ∈ D,T.val b j*T.val x j)) = _
  simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,Finset.mul_sum]
  rw [kernel_row_sum T C hn a,one_mul,Finset.sum_comm]
  have hz : ∑ j ∈ D, ∑ x, componentKernel T C a x*(T.val b j*T.val x j)=0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hjC : j∉C := fun hh => (Finset.disjoint_left.mp hdisj) hh hj
    have heq : (∑ x,componentKernel T C a x*(T.val b j*T.val x j)) =
        T.val b j * (∑ x,componentKernel T C a x*T.val x j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      ring
    rw [heq,kernel_outside_zero T C a j hjC,mul_zero]
  rw [hz,add_zero]

/-- Two disjoint closed square-separated literal components have independent integral cell sizes. -/
theorem component_pair_card_divides (T : ContrastBasis n m) (C D : Finset (Fin m))
    (hn : n≠0) (hsC : SquareSeparated T C) (hcC : ProductClosed T C)
    (hsD : SquareSeparated T D) (hcD : ProductClosed T D) (hdisj : Disjoint C D)
    (a b : Fin n) : (C.card+1)*(D.card+1) ∣ n := by
  classical
  let F := (Finset.univ : Finset (Fin n)).filter (fun x =>
      componentKernel T C a x ≠ 0 ∧ componentKernel T D b x ≠ 0)
  have hsum : (∑ x ∈ F, componentKernel T C a x * componentKernel T D b x) =
      ∑ x, componentKernel T C a x * componentKernel T D b x := by
    apply Finset.sum_subset (Finset.subset_univ F)
    intro x hx hnot
    have hh : ¬(componentKernel T C a x ≠ 0 ∧ componentKernel T D b x ≠ 0) := by
      simpa [F] using hnot
    by_cases hC : componentKernel T C a x=0
    · rw [hC,zero_mul]
    · have hD : componentKernel T D b x=0 := not_ne_iff.mp (fun hD => hh ⟨hC,hD⟩)
      rw [hD,mul_zero]
  rw [kernel_disjoint_inner T C D hn hdisj a b] at hsum
  have heq : (∑ x ∈ F,componentKernel T C a x*componentKernel T D b x) =
      (F.card:ℝ)*(((C.card:ℝ)+1)/(n:ℝ)*(((D.card:ℝ)+1)/(n:ℝ))) := by
    rw [show (∑ x ∈ F,componentKernel T C a x*componentKernel T D b x) =
        ∑ _x ∈ F, (((C.card:ℝ)+1)/(n:ℝ)*(((D.card:ℝ)+1)/(n:ℝ))) by
      apply Finset.sum_congr rfl
      intro x hx
      have hh : componentKernel T C a x ≠0 ∧ componentKernel T D b x ≠0 := by simpa [F] using hx
      rw [kernel_entry_flat T C hsC hcC a x hh.1,kernel_entry_flat T D hsD hcD b x hh.2]]
    simp [nsmul_eq_mul]
  rw [heq] at hsum
  have hnR : (n:ℝ)≠0 := by exact_mod_cast hn
  have hr : (F.card:ℝ)*(((C.card:ℝ)+1)*((D.card:ℝ)+1))=n := by
    field_simp [hnR] at hsum
    nlinarith
  have hnat : F.card*((C.card+1)*(D.card+1))=n := by exact_mod_cast hr
  exact ⟨F.card,by simpa [Nat.mul_comm] using hnat.symm⟩

/-- A finite product of integers at least two is at least one plus the sum of their excesses. -/
theorem prod_ge_sum_excess (g : ℕ) (h : Fin g → ℕ) (hh : ∀ i, 2≤h i) :
    1+(∑ i, (h i-1)) ≤ ∏ i,h i := by
  induction g with
  | zero => simp
  | succ g ih =>
    rw [Fin.sum_univ_succ,Fin.prod_univ_succ]
    have htail := ih (fun i => h i.succ) (fun i => hh i.succ)
    have hfirst := hh 0
    have h0 : 1+(h 0-1+(∑ i : Fin g,(h i.succ-1)))= h 0+(∑ i : Fin g,(h i.succ-1)) := by omega
    rw [h0]
    calc
      _ ≤ h 0+h 0*(∑ i : Fin g,(h i.succ-1)) := by
        apply Nat.add_le_add_left
        simpa using Nat.mul_le_mul_right (∑ i : Fin g, (h i.succ-1)) (show 1≤h 0 by omega)
      _ = h 0*(1+(∑ i : Fin g,(h i.succ-1))) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ htail

/-- Strict product/sum inequality for at least two positive nontrivial factors. -/
theorem prod_gt_sum_excess (g : ℕ) (h : Fin (g+2) → ℕ) (hh : ∀ i, 2≤h i) :
    1+(∑ i, (h i-1)) < ∏ i,h i := by
  rw [Fin.sum_univ_succ,Fin.prod_univ_succ]
  have htail := prod_ge_sum_excess (g+1) (fun i => h i.succ) (fun i => hh i.succ)
  have hfirst := hh 0
  have h0 : 1+(h 0-1+(∑ i : Fin (g+1),(h i.succ-1)))=h 0+(∑ i : Fin (g+1),(h i.succ-1)) := by omega
  rw [h0]
  have hpos : 1≤∑ i : Fin (g+1),(h i.succ-1) := by
    have hh0 := hh ((0:Fin (g+1)).succ)
    calc
      1 ≤ h ((0:Fin (g+1)).succ)-1 := by omega
      _ ≤ _ := Finset.single_le_sum (f := fun i : Fin (g+1) => h i.succ-1)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ (0 : Fin (g+1)))
  calc
    _ < h 0+h 0*(∑ i : Fin (g+1),(h i.succ-1)) := by
      apply Nat.add_lt_add_left
      simpa using Nat.mul_lt_mul_of_pos_right (show 1<h 0 by omega) (show 0<∑ i : Fin (g+1),(h i.succ-1) by omega)
    _ = h 0*(1+(∑ i : Fin (g+1),(h i.succ-1))) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ htail

/-- Pairwise independent uniform cell sizes cannot saturate contrast dimension at squarefree n. -/
theorem squarefree_partition_no_go (n g : ℕ) (hn : n≠0) (hsq : Squarefree n)
    (hg : 2≤g) (h : Fin g → ℕ) (hpos : ∀ i, 2≤h i)
    (hdvd : ∀ i,h i ∣ n) (hpair : ∀ i j,i≠j → h i*h j ∣ n)
    (hsum : 1+(∑ i, (h i-1))=n) : False := by
  classical
  have hcop (i j : Fin g) (hij : i≠j) : Nat.Coprime (h i) (h j) :=
    Nat.coprime_of_squarefree_mul (hsq.squarefree_of_dvd (hpair i j hij))
  have hprodSet (S : Finset (Fin g)) : (∏ i ∈ S, h i) ∣ n := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      rw [Finset.prod_insert ha]
      apply Nat.Coprime.mul_dvd_of_dvd_of_dvd _ (hdvd a) ih
      apply Nat.Coprime.prod_right
      intro i hi
      exact hcop a i (fun he => ha (he.symm ▸ hi))
  have hprod : (∏ i,h i) ∣ n := hprodSet Finset.univ
  have hle : (∏ i,h i)≤n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hprod
  cases g with
  | zero => omega
  | succ g =>
    cases g with
    | zero => omega
    | succ g =>
      have hgt : 1+(∑ i,(h i-1)) < ∏ i,h i := prod_gt_sum_excess g h hpos
      rw [hsum] at hgt
      exact (not_lt_of_ge hle) hgt

/-- Members of an actual finite mode group. -/
def modeGroup {g : ℕ} (group : Fin m → Fin g) (G : Fin g) : Finset (Fin m) :=
  Finset.univ.filter (fun p => group p=G)

theorem modeGroup_disjoint {g : ℕ} (group : Fin m → Fin g) {G H : Fin g} (h : G≠H) :
    Disjoint (modeGroup group G) (modeGroup group H) := by
  apply Finset.disjoint_left.mpr
  intro p hG hH
  simp only [modeGroup,Finset.mem_filter,Finset.mem_univ,true_and] at hG hH
  exact h (hG.symm.trans hH)

theorem modeGroup_card_sum {g : ℕ} (group : Fin m → Fin g) :
    ∑ G,(modeGroup group G).card=m := by
  unfold modeGroup
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  simp

/-- Squarefree no-go for an actual full grouped contrast basis with closed square-separated groups. -/
theorem squarefree_closed_groups_no_go {g : ℕ} (T : ContrastBasis n m)
    (group : Fin m → Fin g) (hnm : n=m+1) (hsq : Squarefree n) (hg : 2≤g)
    (hcover : Function.Surjective group)
    (hs : ∀ G, SquareSeparated T (modeGroup group G))
    (hc : ∀ G, ProductClosed T (modeGroup group G)) : False := by
  have hn : n≠0 := by omega
  let a : Fin n := ⟨0,by omega⟩
  let h : Fin g → ℕ := fun G => (modeGroup group G).card+1
  have hp : ∀ G,2≤h G := by
    intro G
    obtain ⟨p,hp⟩ := hcover G
    have hm : p∈modeGroup group G := by simp [modeGroup,hp]
    have hpos : 0<(modeGroup group G).card := Finset.card_pos.mpr ⟨p,hm⟩
    exact Nat.succ_le_succ hpos
  have hd : ∀ G,h G∣n := fun G => component_card_divides T (modeGroup group G) hn (hs G) (hc G) a
  have hpair : ∀ G H,G≠H → h G*h H∣n := fun G H hne =>
    component_pair_card_divides T (modeGroup group G) (modeGroup group H) hn
      (hs G) (hc G) (hs H) (hc H) (modeGroup_disjoint group hne) a a
  have hsum : 1+(∑ G,(h G-1))=n := by
    simp only [h,Nat.add_sub_cancel_right]
    rw [modeGroup_card_sum]
    omega
  exact squarefree_partition_no_go n g hn hsq hg h hp hd hpair hsum

/-- Allowed support of a literal group's square in the chosen forbidden-axis tensor. -/
def allowedModeSupport {g : ℕ} (group : Fin m → Fin g)
    (E : Fin g → Fin g → Fin 4) (forbidden : Fin 4) (G : Fin g) : Finset (Fin m) :=
  Finset.univ.filter (fun p => group p=G ∨ (E G (group p)≠0 ∧ E G (group p)≠forbidden))

/-- A shared axis entails disjoint square supports in its forbidden tensor by the monochrome triangle geometry. -/
theorem shared_edge_disjoint_support {g : ℕ} (group : Fin m → Fin g)
    (E : Fin g → Fin g → Fin 4) (hsym : ∀ G H,E G H=E H G)
    (htri : ∀ G H K,G≠H → H≠K → G≠K → E G H≠0 → E H K≠0 → E G K≠0 → E G K=E G H)
    {G H : Fin g} (hne : G≠H) (hedge : E G H≠0) :
    Disjoint (allowedModeSupport group E (E G H) G) (allowedModeSupport group E (E G H) H) := by
  apply Finset.disjoint_left.mpr
  intro p hp hq
  simp only [allowedModeSupport,Finset.mem_filter,Finset.mem_univ,true_and] at hp hq
  by_cases hpG : group p=G
  · rw [hpG] at hq
    rcases hq with hq | hq
    · exact hne hq
    · exact hq.2 (hsym H G)
  by_cases hpH : group p=H
  · rw [hpH] at hp
    rcases hp with hp | hp
    · exact hne hp.symm
    · exact hp.2 rfl
  have ha := hp.resolve_left hpG
  have hb := hq.resolve_left hpH
  exact ha.2 (htri G H (group p) hne (Ne.symm hpH) (Ne.symm hpG) hedge hb.1 ha.1)

/-- An actual grouped tensor chart with the single-edge mixed zero and repeated restrictions has no shared axis edges. -/
theorem no_shared_group_edges {g : ℕ} (T : Fin 4 → ContrastBasis n m) (hn : n≠0)
    (group : Fin m → Fin g) (hcover : Function.Surjective group)
    (E : Fin g → Fin g → Fin 4) (hsym : ∀ G H,E G H=E H G)
    (htri : ∀ G H K,G≠H → H≠K → G≠K → E G H≠0 → E H K≠0 → E G K≠0 → E G K=E G H)
    (hrepeat : ∀ f i k, f≠0 → group i≠group k →
      (E (group i) (group k)=0 ∨ E (group i) (group k)=f) → tensor (T f) i i k=0)
    (hmixed : ∀ f i j k, f≠0 → group i≠group j → E (group i) (group j)=f → tensor (T f) i j k=0)
    (G H : Fin g) (hGH : G≠H) : E G H=0 := by
  classical
  by_contra hedge
  obtain ⟨i,hi⟩ := hcover G
  obtain ⟨j,hj⟩ := hcover H
  have hij : i≠j := fun he => hGH (hi.symm.trans (he ▸ hj))
  have hiG : group i≠group j := by simpa [hi,hj] using hGH
  let f := E G H
  let C := allowedModeSupport group E f G
  let D := allowedModeSupport group E f H
  have hdisj : Disjoint C D := shared_edge_disjoint_support group E hsym htri hGH hedge
  have hiS : ∀ k,k∉C → tensor (T f) i i k=0 := by
    intro k hk
    have hnot : ¬(group k=G ∨ (E G (group k)≠0 ∧ E G (group k)≠f)) := by simpa [C,allowedModeSupport] using hk
    have hne : group k≠G := fun he => hnot (Or.inl he)
    have hcolor : E G (group k)=0 ∨ E G (group k)=f := by
      by_contra hbad
      push Not at hbad
      exact hnot (Or.inr hbad)
    apply hrepeat f i k hedge
    · simpa [hi] using Ne.symm hne
    · simpa [hi] using hcolor
  have hjS : ∀ k,k∉D → tensor (T f) j j k=0 := by
    intro k hk
    have hnot : ¬(group k=H ∨ (E H (group k)≠0 ∧ E H (group k)≠f)) := by simpa [D,allowedModeSupport] using hk
    have hne : group k≠H := fun he => hnot (Or.inl he)
    have hcolor : E H (group k)=0 ∨ E H (group k)=f := by
      by_contra hbad
      push Not at hbad
      exact hnot (Or.inr hbad)
    apply hrepeat f j k hedge
    · simpa [hj] using Ne.symm hne
    · simpa [hj] using hcolor
  have hm : ∀ k,tensor (T f) i j k=0 := fun k => hmixed f i j k hedge hiG (by simp [f,hi,hj])
  exact zero_mixed_disjoint_square_no_go (T f) hn hij C D hdisj hiS hjS hm

/-- Squarefree exclusion for literal grouped tensors with the explicit chart restrictions. The sum-square hypothesis is the rotated equal-axis polarization coefficient. -/
theorem squarefree_grouped_tensor_no_go {g : ℕ} (T : Fin 4 → ContrastBasis n m)
    (group : Fin m → Fin g) (hcover : Function.Surjective group)
    (hnm : n=m+1) (hsq : Squarefree n) (hg : 2≤g)
    (E : Fin g → Fin g → Fin 4) (hsym : ∀ G H,E G H=E H G)
    (htri : ∀ G H K,G≠H → H≠K → G≠K → E G H≠0 → E H K≠0 → E G K≠0 → E G K=E G H)
    (hrepeat : ∀ f i k, f≠0 → group i≠group k →
      (E (group i) (group k)=0 ∨ E (group i) (group k)=f) → tensor (T f) i i k=0)
    (hmixedEdge : ∀ f i j k, f≠0 → group i≠group j → E (group i) (group j)=f → tensor (T f) i j k=0)
    (hrotate : ∀ f i j k, f≠0 → group i=group j → group i≠group k → E (group i) (group k)=0 →
      ∑ a, ((T f).val a i+(T f).val a j)^2*(T f).val a k=0) : False := by
  classical
  have hn : n≠0 := by omega
  have hNo (G H : Fin g) (h : G≠H) : E G H=0 :=
    no_shared_group_edges T hn group hcover E hsym htri hrepeat hmixedEdge G H h
  apply squarefree_closed_groups_no_go (T 1) group hnm hsq hg hcover
  · intro G i k hh
    have hne : group i≠group k := by
      rcases hh with ⟨hi,hk⟩ | ⟨hi,hk⟩
      · simp only [modeGroup,Finset.mem_filter,Finset.mem_univ,true_and] at hi hk
        exact fun he => hk (he.symm.trans hi)
      · simp only [modeGroup,Finset.mem_filter,Finset.mem_univ,true_and] at hi hk
        exact fun he => hi (he.trans hk)
    exact hrepeat 1 i k (by decide) hne (Or.inl (hNo _ _ hne))
  · intro G i j k hi hj hk
    simp only [modeGroup,Finset.mem_filter,Finset.mem_univ,true_and] at hi hj hk
    have hij : group i=group j := hi.trans hj.symm
    have hik : group i≠group k := fun he => hk (he.symm.trans hi)
    have hjk : group j≠group k := fun he => hk (he.symm.trans hj)
    exact mixed_tensor_of_square_zero (T 1) i j k
      (hrepeat 1 i k (by decide) hik (Or.inl (hNo _ _ hik)))
      (hrepeat 1 j k (by decide) hjk (Or.inl (hNo _ _ hjk)))
      (hrotate 1 i j k (by decide) hij hik (hNo _ _ hik))

/-- One common axis forces an impossible nonintegral sign row overlap at n>2. -/
theorem one_axis_sign_no_go (n : ℕ) (hn : 2<n) (f g : Fin n → Bool)
    (h : ((n:ℝ)-1)*(∑ a,(sign (f a):ℝ)*(sign (g a):ℝ))=-(n:ℝ)) : False := by
  have hi : ((n:ℤ)-1)*(∑ a,sign (f a)*sign (g a))=-(n:ℤ) := by exact_mod_cast h
  have hd : ((n:ℤ)-1) ∣ (n:ℤ) := ⟨-(∑ a,sign (f a)*sign (g a)),by linarith⟩
  have hd1 : ((n:ℤ)-1) ∣ (1:ℤ) := by
    have hh := dvd_sub hd (dvd_refl ((n:ℤ)-1))
    convert hh using 1
    ring
  obtain ⟨z,hz⟩ := hd1
  have hp : (0:ℤ)≤(n:ℤ)-1 := by omega
  by_cases hzp : z≤0
  · have hh := mul_nonpos_of_nonneg_of_nonpos hp hzp
    omega
  · have hz1 : 1≤z := by omega
    have hh := mul_le_mul_of_nonneg_left hz1 hp
    omega

/-- Scalar multiplication of an actual imaginary coordinate vector. -/
def axisScale (s : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ := fun d => s*x d

theorem dot_scale_left (s : ℝ) (x y : Fin 3 → ℝ) : dot (axisScale s x) y=s*dot x y := by
  unfold dot axisScale
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  ring

theorem dot_scale_right (s : ℝ) (x y : Fin 3 → ℝ) : dot x (axisScale s y)=s*dot x y := by
  rw [dot_comm,dot_scale_left,dot_comm]

/-- Signed version of the shared first-axis literal tensor obstruction. -/
theorem single_edge_a_signed (U V W : ContrastBasis n m) (a b c : Fin m → Fin 3 → ℝ)
    (h : ∀ p q r, dot (a q) (b r)*tensor U p q r +
      dot (b p) (c q)*tensor W p q r - dot (a p) (c r)*tensor V p q r=0)
    (p q r : Fin m) (s : ℝ) (hs : s=1∨s= -1)
    (ha : a q=axisScale s (a p))
    (hopp : dot (b q) (c p)= -s*dot (b p) (c q))
    (hne : dot (b p) (c q)≠0) : tensor W p q r=0 := by
  have hh₁ := h p q r
  have hh₂ := h q p r
  rw [tensor_swap12 U q p r,tensor_swap12 V q p r,tensor_swap12 W q p r,hopp,ha,dot_scale_left] at hh₂
  rw [ha,dot_scale_left] at hh₁
  have hh : dot (b p) (c q)*tensor W p q r=0 := by
    rcases hs with rfl|rfl <;> linarith
  exact (mul_eq_zero.mp hh).resolve_left hne

/-- Signed version of the shared second-axis literal tensor obstruction. -/
theorem single_edge_b_signed (U V W : ContrastBasis n m) (a b c : Fin m → Fin 3 → ℝ)
    (h : ∀ p q r, dot (a q) (b r)*tensor U p q r +
      dot (b p) (c q)*tensor W p q r - dot (a p) (c r)*tensor V p q r=0)
    (p q r : Fin m) (s : ℝ) (hs : s=1∨s= -1)
    (hb : b q=axisScale s (b p))
    (hopp : dot (a q) (c p)= -s*dot (a p) (c q))
    (hne : dot (a p) (c q)≠0) : tensor V p q r=0 := by
  have hh₁ := h p r q
  have hh₂ := h q r p
  rw [tensor_swap23 U p r q,tensor_swap23 V p r q,tensor_swap23 W p r q,hb,dot_scale_right] at hh₁
  rw [tensor_swap13 U q r p,tensor_swap13 V q r p,tensor_swap13 W q r p,
    tensor_swap23 U p r q,tensor_swap23 V p r q,tensor_swap23 W p r q,hopp,hb,dot_scale_left] at hh₂
  have hh : dot (a p) (c q)*tensor V p q r=0 := by
    rcases hs with rfl|rfl <;> linarith
  exact (mul_eq_zero.mp hh).resolve_left hne

/-- Signed version of the shared third-axis literal tensor obstruction. -/
theorem single_edge_c_signed (U V W : ContrastBasis n m) (a b c : Fin m → Fin 3 → ℝ)
    (h : ∀ p q r, dot (a q) (b r)*tensor U p q r +
      dot (b p) (c q)*tensor W p q r - dot (a p) (c r)*tensor V p q r=0)
    (p q r : Fin m) (s : ℝ) (hs : s=1∨s= -1)
    (hc : c q=axisScale s (c p))
    (hopp : dot (a q) (b p)= -s*dot (a p) (b q))
    (hne : dot (a p) (b q)≠0) : tensor U p q r=0 := by
  have hh₁ := h r p q
  have hh₂ := h r q p
  rw [tensor_swap13 U r p q,tensor_swap13 V r p q,tensor_swap13 W r p q,
    tensor_swap12 U q p r,tensor_swap12 V q p r,tensor_swap12 W q p r,hc,dot_scale_right] at hh₁
  rw [tensor_swap13 U r q p,tensor_swap13 V r q p,tensor_swap13 W r q p,hopp,hc,dot_scale_right] at hh₂
  have hh : dot (a p) (b q)*tensor U p q r=0 := by
    rcases hs with rfl|rfl <;> linarith
  exact (mul_eq_zero.mp hh).resolve_left hne

/-- Tensor selected by the forbidden shared-axis color: a forbids W, b forbids V, c forbids U. -/
def forbiddenBasis (U V W : ContrastBasis n m) (f : Fin 4) : ContrastBasis n m :=
  if f=1 then W else if f=2 then V else U

/-- Literal relative repeated-mode determinant from the three mode axes. -/
def repeatedMinor (a b c : Fin m → Fin 3 → ℝ) (p q : Fin m) : ℝ :=
    dot (a p) (b q)*dot (b p) (c q)*dot (a q) (c p) +
      dot (a p) (c q)*dot (a q) (b p)*dot (b q) (c p)

/-- Full squarefree obstruction at the literal quaternionic grouped-modal-chart interface. -/
theorem squarefree_quaternion_modal_no_go {g : ℕ} (U V W : ContrastBasis n m)
    (a b c : Fin m → Fin 3 → ℝ) (t : ℝ)
    (hfour : ∀ j k l,
      quaternionProductReal t t (modal U V a j k) (modal V W c k l) +
      quaternionProductReal t t (modal U W b j l) (imagNeg (modal V W c k l)) +
      quaternionProductReal t t (imagNeg (modal U V a j k)) (modal U W b j l)=3*t^2)
    (hab : ∀ i,dot (a i) (b i)=0) (hac : ∀ i,dot (a i) (c i)=0) (hbc : ∀ i,dot (b i) (c i)=0)
    (group : Fin m → Fin g) (hcover : Function.Surjective group)
    (hnm : n=m+1) (hsq : Squarefree n) (hg : 2≤g)
    (E : Fin g → Fin g → Fin 4) (hsym : ∀ G H,E G H=E H G)
    (htri : ∀ G H K,G≠H → H≠K → G≠K → E G H≠0 → E H K≠0 → E G K≠0 → E G K=E G H)
    (hminor : ∀ p q,group p≠group q → E (group p) (group q)=0 → repeatedMinor a b c p q≠0)
    (hA : ∀ p q,group p≠group q → E (group p) (group q)=1 → ∃ s:ℝ,
      (s=1∨s= -1) ∧ a q=axisScale s (a p) ∧
      dot (b q) (c p)= -s*dot (b p) (c q) ∧ dot (b p) (c q)≠0)
    (hB : ∀ p q,group p≠group q → E (group p) (group q)=2 → ∃ s:ℝ,
      (s=1∨s= -1) ∧ b q=axisScale s (b p) ∧
      dot (a q) (c p)= -s*dot (a p) (c q) ∧ dot (a p) (c q)≠0)
    (hC : ∀ p q,group p≠group q → E (group p) (group q)=3 → ∃ s:ℝ,
      (s=1∨s= -1) ∧ c q=axisScale s (c p) ∧
      dot (a q) (b p)= -s*dot (a p) (b q) ∧ dot (a p) (b q)≠0)
    (hrotate : ∀ f i j k,f≠0 → group i=group j → group i≠group k → E (group i) (group k)=0 →
      ∑ a, ((forbiddenBasis U V W f).val a i+(forbiddenBasis U V W f).val a j)^2*
        (forbiddenBasis U V W f).val a k=0) : False := by
  have ht := quaternion_fourth_tensor U V W a b c t hfour
  have hmixed : ∀ f i j k,f≠0 → group i≠group j → E (group i) (group j)=f →
      tensor (forbiddenBasis U V W f) i j k=0 := by
    intro f i j k hf hne he
    fin_cases f
    · exact (hf rfl).elim
    · obtain ⟨s,hs,ha,hop,hne⟩ := hA i j hne he
      simpa [forbiddenBasis] using single_edge_a_signed U V W a b c ht i j k s hs ha hop hne
    · obtain ⟨s,hs,hb,hop,hne⟩ := hB i j hne he
      simpa [forbiddenBasis] using single_edge_b_signed U V W a b c ht i j k s hs hb hop hne
    · obtain ⟨s,hs,hc,hop,hne⟩ := hC i j hne he
      simpa [forbiddenBasis] using single_edge_c_signed U V W a b c ht i j k s hs hc hop hne
  apply squarefree_grouped_tensor_no_go (forbiddenBasis U V W) group hcover hnm hsq hg E hsym htri _ hmixed hrotate
  intro f i k hf hne he
  rcases he with h0 | he
  · obtain ⟨hu,hv,hw⟩ := repeated_tensor_zero U V W a b c ht hab hac hbc i k (hminor i k hne h0)
    unfold forbiddenBasis
    split <;> rename_i h
    · exact hw
    · split
      · exact hv
      · exact hu
  · rw [tensor_swap23]
    exact hmixed f i k i hf hne he

/-- Literal scalar matrix along a common imaginary axis cannot be flat and have the centered off-diagonal row Gram. -/
theorem parallel_scalar_chart_no_go (n : ℕ) (hn : 2<n) (M : Fin n → Fin n → ℝ)
    (hflat : ∀ i j,(M i j)^2=((n:ℝ)-1)/(n:ℝ)^2)
    (hrow : ∀ i j,i≠j → ∑ k,M i k*M j k= -1/(n:ℝ)) : False := by
  classical
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have hij : i≠j := by intro he; have hh := congrArg Fin.val he; simp [i,j] at hh
  let v := M i i
  let f : Fin n → Bool := fun k => decide (M i k=v)
  let g : Fin n → Bool := fun k => decide (M j k=v)
  have hv : v^2=((n:ℝ)-1)/(n:ℝ)^2 := hflat i i
  have hr (a k : Fin n) : M a k=v*(sign (decide (M a k=v)):ℝ) := by
    have hh := hflat a k
    have hprod : (M a k-v)*(M a k+v)=0 := by nlinarith
    by_cases he : M a k=v
    · simp [he,sign]
    · have hp := (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr he)
      simp [he,sign]
      linarith
  have hf (k : Fin n) : M i k=v*(sign (f k):ℝ) := hr i k
  have hg (k : Fin n) : M j k=v*(sign (g k):ℝ) := hr j k
  have heq : (∑ k,M i k*M j k)=v^2*(∑ k,(sign (f k):ℝ)*(sign (g k):ℝ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [hf k,hg k]
    ring
  rw [hv,hrow i j hij] at heq
  have hnR : (n:ℝ)≠0 := by exact_mod_cast (show n≠0 by omega)
  field_simp [hnR] at heq
  apply one_axis_sign_no_go n hn f g
  nlinarith [heq]

/-- Actual modal scalar matrix when all axes lie on one line. -/
def scalarModal (U V : ContrastBasis n m) (s : Fin m → ℝ) (j k : Fin n) : ℝ :=
  ∑ i,U.val j i*V.val k i*s i

theorem modal_parallel (U V : ContrastBasis n m) (a : Fin m → Fin 3 → ℝ)
    (s : Fin m → ℝ) (x : Fin 3 → ℝ) (h : ∀ i,a i=axisScale (s i) x) (j k : Fin n) :
    modal U V a j k=axisScale (scalarModal U V s j k) x := by
  funext d
  unfold modal scalarModal axisScale
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [h i]
  unfold axisScale
  ring

/-- One-mode-group quaternionic chart contradiction for every n>2. -/
theorem one_group_modal_no_go (U V : ContrastBasis n m) (a : Fin m → Fin 3 → ℝ)
    (hn : 2<n) (s : Fin m → ℝ) (x : Fin 3 → ℝ) (hx : dot x x=1)
    (hparallel : ∀ i,a i=axisScale (s i) x)
    (hflat : ∀ j k,dot (modal U V a j k) (modal U V a j k)=((n:ℝ)-1)/(n:ℝ)^2)
    (hrow : ∀ j j',j≠j' → ∑ k,dot (modal U V a j k) (modal U V a j' k)= -1/(n:ℝ)) : False := by
  apply parallel_scalar_chart_no_go n hn (scalarModal U V s)
  · intro j k
    have hh := hflat j k
    rw [modal_parallel U V a s x hparallel j k,dot_scale_left,dot_scale_right,hx] at hh
    simpa [pow_two] using hh
  · intro j j' hj
    have hh := hrow j j' hj
    simp only [modal_parallel U V a s x hparallel,dot_scale_left,dot_scale_right,hx,mul_one] at hh
    simpa [mul_comm] using hh

/-- All group counts are covered at a literal squarefree quaternionic modal chart, with actual fourth-order, flat row and axis-sharing hypotheses. -/
theorem squarefree_quaternion_chart_no_go {g : ℕ} (U V W : ContrastBasis n m)
    (a b c : Fin m → Fin 3 → ℝ) (t : ℝ) (hn : 2<n)
    (hfour : ∀ j k l,
      quaternionProductReal t t (modal U V a j k) (modal V W c k l) +
      quaternionProductReal t t (modal U W b j l) (imagNeg (modal V W c k l)) +
      quaternionProductReal t t (imagNeg (modal U V a j k)) (modal U W b j l)=3*t^2)
    (hab : ∀ i,dot (a i) (b i)=0) (hac : ∀ i,dot (a i) (c i)=0) (hbc : ∀ i,dot (b i) (c i)=0)
    (group : Fin m → Fin g) (hcover : Function.Surjective group)
    (hnm : n=m+1) (hsq : Squarefree n)
    (hflat : ∀ j k,dot (modal U V a j k) (modal U V a j k)=((n:ℝ)-1)/(n:ℝ)^2)
    (hrow : ∀ j j',j≠j' → ∑ k,dot (modal U V a j k) (modal U V a j' k)= -1/(n:ℝ))
    (hunit : ∀ p,dot (a p) (a p)=1)
    (hSame : ∀ p q,group p=group q → ∃ s:ℝ,a q=axisScale s (a p))
    (E : Fin g → Fin g → Fin 4) (hsym : ∀ G H,E G H=E H G)
    (htri : ∀ G H K,G≠H → H≠K → G≠K → E G H≠0 → E H K≠0 → E G K≠0 → E G K=E G H)
    (hminor : ∀ p q,group p≠group q → E (group p) (group q)=0 → repeatedMinor a b c p q≠0)
    (hA : ∀ p q,group p≠group q → E (group p) (group q)=1 → ∃ s:ℝ,
      (s=1∨s= -1) ∧ a q=axisScale s (a p) ∧
      dot (b q) (c p)= -s*dot (b p) (c q) ∧ dot (b p) (c q)≠0)
    (hB : ∀ p q,group p≠group q → E (group p) (group q)=2 → ∃ s:ℝ,
      (s=1∨s= -1) ∧ b q=axisScale s (b p) ∧
      dot (a q) (c p)= -s*dot (a p) (c q) ∧ dot (a p) (c q)≠0)
    (hC : ∀ p q,group p≠group q → E (group p) (group q)=3 → ∃ s:ℝ,
      (s=1∨s= -1) ∧ c q=axisScale s (c p) ∧
      dot (a q) (b p)= -s*dot (a p) (b q) ∧ dot (a p) (b q)≠0)
    (hrotate : ∀ f i j k,f≠0 → group i=group j → group i≠group k → E (group i) (group k)=0 →
      ∑ a, ((forbiddenBasis U V W f).val a i+(forbiddenBasis U V W f).val a j)^2*
        (forbiddenBasis U V W f).val a k=0) : False := by
  classical
  by_cases hg : 2≤g
  · exact squarefree_quaternion_modal_no_go U V W a b c t hfour hab hac hbc group hcover hnm hsq hg E hsym htri hminor hA hB hC hrotate
  · let p : Fin m := ⟨0,by omega⟩
    have hp' := (group p).isLt
    have hgPos : 0<g := by omega
    have hgOne : g=1 := by omega
    have hs : ∀ q,∃ s:ℝ,a q=axisScale s (a p) := by
      intro q
      apply hSame p q
      apply Fin.ext
      have hp' := (group p).isLt
      have hq' := (group q).isLt
      omega
    choose s hs using hs
    exact one_group_modal_no_go U V a hn s (a p) (hunit p) hs hflat hrow

/-- The relative repeated-mode polynomial is strictly positive when three quaternion coordinates are nonzero. -/
theorem repeated_rotation_positive (w x y z : ℝ)
    (h : (w≠0∧x≠0∧y≠0) ∨ (w≠0∧x≠0∧z≠0) ∨
      (w≠0∧y≠0∧z≠0) ∨ (x≠0∧y≠0∧z≠0)) :
    0 < 16*(w^2*x^2*y^2+w^2*x^2*z^2+w^2*y^2*z^2+x^2*y^2*z^2) := by
  have hn₁ : 0≤w^2*x^2*y^2 := by positivity
  have hn₂ : 0≤w^2*x^2*z^2 := by positivity
  have hn₃ : 0≤w^2*y^2*z^2 := by positivity
  have hn₄ : 0≤x^2*y^2*z^2 := by positivity
  rcases h with h|h|h|h
  · obtain ⟨hw,hx,hy⟩ := h
    have hp : 0<w^2*x^2*y^2 := by positivity
    linarith
  · obtain ⟨hw,hx,hz⟩ := h
    have hp : 0<w^2*x^2*z^2 := by positivity
    linarith
  · obtain ⟨hw,hy,hz⟩ := h
    have hp : 0<w^2*y^2*z^2 := by positivity
    linarith
  · obtain ⟨hx,hy,hz⟩ := h
    have hp : 0<x^2*y^2*z^2 := by positivity
    linarith

/-- Compatibility of the two common-middle axis-sector decompositions.
The unique possible common perpendicular sector condition makes every off-diagonal
sandwich vanish, so the complete two sector resolutions commute. -/
theorem middle_sector_commute {R : Type*} [Ring R] {g h : ℕ}
    (E : Fin g → R) (F : Fin h → R)
    (hE : ∑ i,E i=1) (hF : ∑ j,F j=1)
    (horth : ∀ i k,i≠k → E i*E k=0)
    (hunique : ∀ i k,i≠k → ∀ j l,E i*F j*E k≠0 → E i*F l*E k≠0 → j=l)
    (i : Fin g) (j : Fin h) : E i*F j=F j*E i := by
  classical
  have hoff (p q : Fin g) (hne : p≠q) (r : Fin h) : E p*F r*E q=0 := by
    have hz : (∑ l,E p*F l*E q)=0 := by
      rw [← Finset.sum_mul,← Finset.mul_sum,hF,mul_one,horth p q hne]
    by_contra hneR
    have heq : (∑ l,E p*F l*E q)=E p*F r*E q := by
      apply Finset.sum_eq_single r
      · intro l hl hneL
        by_contra hL
        exact hneL (hunique p q hne l r hL hneR)
      · simp
    rw [hz] at heq
    exact hneR heq.symm
  have hleft : E i*F j=E i*F j*E i := by
    calc
      _ = E i*F j*(∑ k,E k) := by rw [hE,mul_one]
      _ = ∑ k,E i*F j*E k := by rw [Finset.mul_sum]
      _ = _ := by
        apply Finset.sum_eq_single i
        · intro k hk hne
          exact hoff i k (Ne.symm hne) j
        · simp
  have hright : F j*E i=E i*F j*E i := by
    calc
      _ = (∑ k,E k)*F j*E i := by rw [hE,one_mul]
      _ = ∑ k,E k*F j*E i := by rw [Finset.sum_mul,Finset.sum_mul]
      _ = _ := by
        apply Finset.sum_eq_single i
        · intro k hk hne
          exact hoff k i hne j
        · simp
  rw [hleft,hright]

/-- Real symmetric dilation used for the simultaneous imaginary-coordinate SVD. -/
def symmetricDilation (X : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Sum (Fin m) (Fin m)) (Sum (Fin m) (Fin m)) ℝ :=
  Matrix.fromBlocks 0 X (Matrix.transpose X) 0

/-- The two real component symmetries imply commuting symmetric dilations. -/
theorem symmetricDilation_commute (X Y : Matrix (Fin m) (Fin m) ℝ)
    (hleft : X*(Matrix.transpose Y)=Y*(Matrix.transpose X)) (hright : (Matrix.transpose X)*Y=(Matrix.transpose Y)*X) :
    symmetricDilation X*symmetricDilation Y=symmetricDilation Y*symmetricDilation X := by
  unfold symmetricDilation
  simp only [Matrix.fromBlocks_multiply,Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero]
  rw [hleft,hright]

/-- The real component matrix of the actual three-coordinate entries. -/
def realComponent (M : Fin m → Fin m → Fin 3 → ℝ) (d : Fin 3) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j => M i j d

/-- Literal imaginary Gram-component cancellations on both sides give commuting dilations. -/
theorem literal_imaginary_dilations_commute (M : Fin m → Fin m → Fin 3 → ℝ)
    (hI : ∀ i j, ∑ k, imaginaryIStarProduct (M i k) (M j k)=0)
    (hJ : ∀ i j, ∑ k, imaginaryJStarProduct (M i k) (M j k)=0)
    (hK : ∀ i j, ∑ k, imaginaryKStarProduct (M i k) (M j k)=0)
    (hIt : ∀ i j, ∑ k, imaginaryIStarProduct (M k i) (M k j)=0)
    (hJt : ∀ i j, ∑ k, imaginaryJStarProduct (M k i) (M k j)=0)
    (hKt : ∀ i j, ∑ k, imaginaryKStarProduct (M k i) (M k j)=0)
    (d e : Fin 3) : symmetricDilation (realComponent M d)*symmetricDilation (realComponent M e)=
      symmetricDilation (realComponent M e)*symmetricDilation (realComponent M d) := by
  apply symmetricDilation_commute
  · ext i j
    obtain ⟨h01,h12,h20⟩ := imaginary_left_component_sums M hI hJ hK i j
    simp only [Matrix.mul_apply,Matrix.transpose_apply,realComponent]
    fin_cases d <;> fin_cases e <;> first | rfl | exact h01 | exact h01.symm | exact h12 | exact h12.symm | exact h20 | exact h20.symm
  · ext i j
    obtain ⟨h01,h12,h20⟩ := imaginary_left_component_sums (fun i j=>M j i) hIt hJt hKt i j
    simp only [Matrix.mul_apply,Matrix.transpose_apply,realComponent]
    fin_cases d <;> fin_cases e <;> first | rfl | exact h01 | exact h01.symm | exact h12 | exact h12.symm | exact h20 | exact h20.symm

end D5.S3.Quantum.Measurement.HigherUnbiased.RankTwoModalCore
