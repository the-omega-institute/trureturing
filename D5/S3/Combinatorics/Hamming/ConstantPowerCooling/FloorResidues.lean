/- GID: D5/S3/Combinatorics/Hamming/ConstantPowerCooling/FloorResidues
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Hamming/ConstantPowerCooling/FloorResidues
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Floor upper bound and exact first positive-remainder length for cooling codes. -/

import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.GroupDivisibleDesign

/-! # Floor upper bound and the first positive-remainder length for cooling codes -/

open scoped BigOperators
open SimpleGraph Finset

namespace CPECCBridge

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]

open scoped Classical in
private theorem support_shadows_disjoint {P : I → Finset (Finset V)} {w t : ℕ}
    (hP : IsSupportFamily P w t) :
    (Set.univ : Set I).PairwiseDisjoint (fun i => (Shadow (P i)).edgeFinset) := by
  classical
  apply shadows_edge_disjoint_of_distance P hP.1
  intro i j hij A hA B hB
  exact support_distance_of_inter_le_one (hP.1 i A hA) (hP.1 j B hB)
    (hP.2.2 hij A hA B hB)

omit [Fintype V] in
private theorem clique_inter_le_one {G H : SimpleGraph V} {A B : Finset V}
    [Fintype G.edgeSet] [Fintype H.edgeSet]
    (hdisj : Disjoint G.edgeFinset H.edgeFinset)
    (hA : G.IsClique (A : Set V)) (hB : H.IsClique (B : Set V)) :
    (A ∩ B).card ≤ 1 := by
  rw [Finset.card_le_one_iff]
  intro u v hu hv
  by_contra huv
  obtain ⟨huA, huB⟩ := Finset.mem_inter.mp hu
  obtain ⟨hvA, hvB⟩ := Finset.mem_inter.mp hv
  exact (Finset.disjoint_left.mp hdisj)
    (mem_edgeFinset.mpr ((mem_edgeSet G).2 (hA huA hvA huv)))
    (mem_edgeFinset.mpr ((mem_edgeSet H).2 (hB huB hvB huv)))

omit [Fintype V] in
private theorem sum_shadow_edges_le {J : Type*} [Fintype J]
    (H : J → SimpleGraph V) (L : SimpleGraph V)
    [(i : J) → Fintype (H i).edgeSet] [Fintype L.edgeSet]
    (hdisj : (Set.univ : Set J).PairwiseDisjoint (fun i => (H i).edgeFinset))
    (hsub : ∀ i, H i ≤ L) :
    (∑ i, (H i).edgeFinset.card) ≤ L.edgeFinset.card := by
  classical
  rw [← Finset.card_biUnion (s := Finset.univ) (by simpa using hdisj)]
  apply Finset.card_le_card
  intro e he
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp he
  exact edgeFinset_subset_edgeFinset.mpr (hsub i) hi

private theorem nonclique_count_le_floor_deficit {k g d s B m : ℕ}
    (hcoefficient : 0 < k + g - 2) (hs : s < k)
    (hbudget : 2 * B * m ≤ (k + g - 2) * (k * d + s))
    (hthreshold : k * (k + g - 2) ≤ 2 * B) :
    m ≤ d := by
  have hstrict : (k + g - 2) * (k * d + s) < (2 * B) * (d + 1) := by
    calc
      _ < (k + g - 2) * (k * d + k) :=
        Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_left hs _) hcoefficient
      _ = (k * (k + g - 2)) * (d + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hthreshold
  by_contra! h
  exact (not_lt_of_ge (Nat.mul_le_mul_left (2 * B) h)) (hbudget.trans_lt hstrict)

/-- The finite leave bound with arbitrary remainder in the incidence count. -/
theorem finite_cpecc_support_floor_upper_bound
    (P : I → Finset (Finset V)) {n w t g k : ℕ}
    (hn : Fintype.card V = n) (hkdef : k = w + t) (hkN : k ≤ n)
    (ht : 1 ≤ t) (hw : t + 3 < w) (hg : 1 ≤ g)
    (hRdiv : k - 1 ∣ n - g) (hP : IsSupportFamily P w t)
    (hthreshold : k * (k + g - 2) ≤ 2 * AppendixA.B w t) :
    Fintype.card I ≤ n * (n - g) / (k * (k - 1)) := by
  classical
  let H : I → SimpleGraph V := fun i => Shadow (P i)
  have hdisj : (Set.univ : Set I).PairwiseDisjoint (fun i => (H i).edgeFinset) :=
    support_shadows_disjoint hP
  let C := Finset.univ.filter (fun i : I => ∃ W : Finset V, (H i).IsNClique k W)
  have hmem (i : I) : i ∈ C ↔ ∃ W : Finset V, (H i).IsNClique k W := by simp [C]
  let W (i : I) : Finset V := if hi : i ∈ C then Classical.choose ((hmem i).mp hi) else ∅
  have hW (i : I) (hi : i ∈ C) : (H i).IsNClique k (W i) := by
    simpa only [W, dite_eq_left hi] using Classical.choose_spec ((hmem i).mp hi)
  have hWcard : ∀ i ∈ C, (W i).card = k := fun i hi => (hW i hi).card_eq
  have hinter : ∀ ⦃i j : I⦄, i ∈ C → j ∈ C → i ≠ j → (W i ∩ W j).card ≤ 1 := by
    intro i j hi hj hij
    exact clique_inter_le_one (hdisj trivial trivial hij) (hW i hi).isClique (hW j hj).isClique
  let R := (n - g) / (k - 1)
  let J := n * R / k
  let s := n * R % k
  have hk : 0 < k := by omega
  have hgw : g < w := by
    let a := w + (t - 1) / 2
    let b := w + t / 2
    have hsum : (a - 1) + (b - 1) = k + w - 3 := by
      dsimp [a, b]
      omega
    have ha : a ≤ k := by
      dsimp [a]
      omega
    have hb : b ≤ k := by
      dsimp [b]
      omega
    have hdouble (q : ℕ) : 2 * q.choose 2 = q * (q - 1) := by
      rw [Nat.mul_comm, Nat.choose_two_right, Nat.div_mul_cancel (Nat.even_mul_pred_self q).two_dvd]
    have hbound : 2 * AppendixA.B w t ≤ k * (k + w - 3) := by
      change 2 * (a.choose 2 + b.choose 2) ≤ k * (k + w - 3)
      rw [Nat.mul_add, hdouble, hdouble, ← hsum, Nat.mul_add]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ ha) (Nat.mul_le_mul_right _ hb)
    by_contra! h
    have hlt : k + w - 3 < k + g - 2 := by omega
    exact (not_lt_of_ge (hthreshold.trans hbound)) (Nat.mul_lt_mul_of_pos_left hlt hk)
  have hR : (k - 1) * R = n - g := Nat.mul_div_cancel' hRdiv
  have hJ : n * R = k * J + s := by
    simpa [J, s, Nat.add_comm] using (Nat.mod_add_div (n * R) k).symm
  have hs : s < k := Nat.mod_lt _ hk
  let r (v : V) := (C.filter (fun i => v ∈ W i)).card
  let x (v : V) := R - r v
  let L₀ := (packedGraph C W)ᶜ
  let S := Finset.univ.filter (fun v => 0 < x v)
  let L := FinsetInduce S L₀
  have hdegree (v : V) : (packedGraph C W).degree v = (k - 1) * r v :=
    packedGraph_degree C W k hWcard hinter v
  have hr (v : V) : r v ≤ R := by
    have hlt := (packedGraph C W).degree_lt_card_verts v
    rw [hdegree, hn] at hlt
    by_contra! h
    have hmul := Nat.mul_le_mul_left (k - 1) h
    rw [Nat.mul_succ, hR] at hmul
    omega
  have hleave (v : V) : L₀.degree v = (g - 1) + (k - 1) * x v := by
    have hmul := Nat.mul_le_mul_left (k - 1) (hr v)
    change (packedGraph C W)ᶜ.degree v = _
    rw [degree_compl, hdegree, hn]
    simp only [x, Nat.mul_sub_left_distrib, hR]
    omega
  have hinc : ∑ v : V, r v = k * C.card := incidence_sum C W k hWcard
  have hCle : C.card ≤ J := by
    apply (Nat.le_div_iff_mul_le hk).mpr
    rw [Nat.mul_comm C.card k, ← hinc]
    calc
      ∑ v : V, r v ≤ ∑ _ : V, R := Finset.sum_le_sum (fun v _ => hr v)
      _ = n * R := by simp [hn]
  have hdeficit : ∑ v : V, x v = k * (J - C.card) + s := by
    simp only [x]
    rw [Finset.sum_tsub_distrib _ (fun v _ => hr v), Finset.sum_const, Finset.card_univ, hn,
      nsmul_eq_mul, hinc]
    change n * R - k * C.card = _
    rw [hJ, Nat.add_comm (k * J) s, Nat.add_sub_assoc (Nat.mul_le_mul_left k hCle),
      ← Nat.mul_sub_left_distrib, Nat.add_comm]
  have hsub (i : I) (hi : i ∉ C) : H i ≤ L₀ := by
    intro u v huv
    change (packedGraph C W)ᶜ.Adj u v
    rw [compl_adj]
    refine ⟨(H i).ne_of_adj huv, ?_⟩
    intro hp
    obtain ⟨j, hj, hu, hv⟩ := (packedGraph_adj_iff C W u v).mp hp
    have hjadj := (hW j hj).isClique hu (Finset.mem_of_mem_erase hv) ((H i).ne_of_adj huv)
    have hij : i ≠ j := fun h => hi (h ▸ hj)
    exact (Finset.disjoint_left.mp (hdisj trivial trivial hij))
      (mem_edgeFinset.mpr ((mem_edgeSet (H i)).2 huv))
      (mem_edgeFinset.mpr ((mem_edgeSet (H j)).2 hjadj))
  have hsupp (i : I) (hi : i ∉ C) (v : V) (hv : v ∈ (H i).support) : v ∈ S := by
    have hlo : w - 1 ≤ (H i).degree v := shadow_degree_lower_of_mem (hP.1 i) hv
    have hle := (H i).degree_le_of_le (hsub i hi) (v := v)
    rw [hleave] at hle
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra! hx
    rw [show x v = 0 by omega, Nat.mul_zero, Nat.add_zero] at hle
    omega
  let N := {i : I // i ∉ C}
  have hNsub (i : N) : H i.1 ≤ L := by
    intro u v huv
    exact ⟨hsupp i.1 i.2 u ⟨v, huv⟩, hsupp i.1 i.2 v ⟨u, huv.symm⟩, hsub i.1 i.2 huv⟩
  have hNdisj : (Set.univ : Set N).PairwiseDisjoint (fun i => (H i.1).edgeFinset) :=
    fun i _ j _ hij => hdisj trivial trivial (fun he => hij (Subtype.ext he))
  have hNlower (i : N) : AppendixA.B w t ≤ (H i.1).edgeFinset.card := by
    apply nonclique_shadow_edge_lower_of_ambient_deletion ht hw (by omega) (hP.1 i.1) (hP.2.1 i.1)
    intro Q hQ
    exact i.2 ((hmem i.1).mpr ⟨Q, by simpa [hkdef] using hQ⟩)
  have hedge : Fintype.card N * AppendixA.B w t ≤ L.edgeFinset.card := by
    calc
      _ = ∑ _ : N, AppendixA.B w t := by simp
      _ ≤ ∑ i : N, (H i.1).edgeFinset.card := Finset.sum_le_sum (fun i _ => hNlower i)
      _ ≤ _ := sum_shadow_edges_le (fun i : N => H i.1) L hNdisj hNsub
  have hLsub : L ≤ L₀ := fun _ _ h => h.2.2
  have hLdeg (v : V) : L.degree v ≤ (k + g - 2) * x v := by
    by_cases hv : v ∈ S
    · have hx : 0 < x v := by simpa [S] using hv
      have hmul := Nat.mul_le_mul_left (g - 1) hx
      rw [Nat.mul_one] at hmul
      calc
        L.degree v ≤ L₀.degree v := L.degree_le_of_le hLsub
        _ = (g - 1) + (k - 1) * x v := hleave v
        _ ≤ (g - 1) * x v + (k - 1) * x v := Nat.add_le_add_right hmul _
        _ = (k + g - 2) * x v := by rw [← Nat.add_mul]; congr 1; omega
    · have hzero : L.degree v = 0 := by
        apply (L.degree_eq_zero_iff_notMem_support v).mpr
        exact fun ⟨_, hadj⟩ => hv hadj.1
      simp [hzero]
  have hbudget : 2 * L.edgeFinset.card ≤ (k + g - 2) * (k * (J - C.card) + s) := by
    rw [← L.sum_degrees_eq_twice_card_edges, ← hdeficit, Finset.mul_sum]
    exact Finset.sum_le_sum (fun v _ => hLdeg v)
  have hcount : Fintype.card N ≤ J - C.card := by
    apply nonclique_count_le_floor_deficit (by omega) hs _ hthreshold
    calc
      _ = 2 * (Fintype.card N * AppendixA.B w t) := by ac_rfl
      _ ≤ 2 * L.edgeFinset.card := Nat.mul_le_mul_left 2 hedge
      _ ≤ _ := hbudget
  have hcardN : Fintype.card N = Fintype.card I - C.card := by
    simp [N, Fintype.card_subtype_compl, Fintype.card_coe]
  have hCardC : C.card ≤ Fintype.card I := Finset.card_le_univ C
  have hquot : J = n * (n - g) / (k * (k - 1)) := by
    rw [Nat.mul_comm k (k - 1), ← Nat.div_div_eq_div_mul]
    change n * R / k = (n * (n - g) / (k - 1)) / k
    rw [← hR, Nat.mul_left_comm n, Nat.mul_div_cancel_left _ (by omega)]
  rw [← hquot]
  omega

private theorem first_length_upper_bound
    (P : I → Finset (Finset V)) {w t : ℕ}
    (hn : Fintype.card V = 2 * (w + t) - 1)
    (ht : 1 ≤ t) (hw : t + 3 < w) (hP : IsSupportFamily P w t)
    (hstrict : (2 * (w + t) - 1).choose 2 < 3 * AppendixA.B w t) :
    Fintype.card I ≤ 2 := by
  classical
  let H : I → SimpleGraph V := fun i => Shadow (P i)
  have hdisj : (Set.univ : Set I).PairwiseDisjoint (fun i => (H i).edgeFinset) :=
    support_shadows_disjoint hP
  by_cases hex : ∃ (i : I) (W : Finset V), (H i).IsNClique (w + t) W
  · obtain ⟨i, W, hW⟩ := hex
    have hcW := hW.card_eq
    have hout : Wᶜ.card = w + t - 1 := by rw [Finset.card_compl, hn, hcW]; omega
    obtain ⟨u, v, hu, hv, huv⟩ := Finset.one_lt_card_iff.mp (show 1 < Wᶜ.card by omega)
    have hv' : v ∈ Wᶜ.erase u := Finset.mem_erase.mpr ⟨huv.symm, hv⟩
    have havail : t ≤ ((Wᶜ.erase u).erase v).card := by
      rw [Finset.card_erase_of_mem hv', Finset.card_erase_of_mem hu, hout]
      omega
    obtain ⟨D, hDsub, hDcard⟩ := Finset.exists_subset_card_eq havail
    have hDout : D ⊆ Wᶜ := hDsub.trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
    have hkeep : ∀ j, j ≠ i → (H j).Adj u v := by
      intro j hji
      obtain ⟨A, hA, hDA⟩ := hP.2.1 j D hDcard
      have hAclique : (H j).IsClique (A : Set V) := by
        intro a ha b hb hab
        exact ⟨hab, A, hA, ha, hb⟩
      have hAW : (A ∩ W).card ≤ 1 :=
        clique_inter_le_one (hdisj trivial trivial hji) hAclique hW.isClique
      have hAsub : A \ W ⊆ Wᶜ \ D := by
        intro a ha
        obtain ⟨haA, haW⟩ := Finset.mem_sdiff.mp ha
        exact Finset.mem_sdiff.mpr
          ⟨Finset.mem_compl.mpr haW, fun haD => Finset.disjoint_left.mp hDA haD haA⟩
      have hcd : (Wᶜ \ D).card = w - 1 := by
        rw [Finset.card_sdiff_of_subset hDout, hout, hDcard]; omega
      have hca : w - 1 ≤ (A \ W).card := by
        rw [Finset.card_sdiff, Finset.inter_comm W A, hP.1 j A hA]; omega
      have heq : A \ W = Wᶜ \ D := Finset.eq_of_subset_of_card_le hAsub (hcd ▸ hca)
      have huD : u ∉ D := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (hDsub h)).2).1 rfl
      have hvD : v ∉ D := fun h => (Finset.mem_erase.mp (hDsub h)).1 rfl
      have huA : u ∈ A \ W := heq ▸ Finset.mem_sdiff.mpr ⟨hu, huD⟩
      have hvA : v ∈ A \ W := heq ▸ Finset.mem_sdiff.mpr ⟨hv, hvD⟩
      exact ⟨huv, A, hA, (Finset.mem_sdiff.mp huA).1, (Finset.mem_sdiff.mp hvA).1⟩
    have herase : ((Finset.univ : Finset I).erase i).card ≤ 1 := by
      rw [Finset.card_le_one_iff]
      intro j j' hj hj'
      by_contra hjj'
      exact (Finset.disjoint_left.mp (hdisj trivial trivial hjj'))
        (mem_edgeFinset.mpr ((mem_edgeSet (H j)).2 (hkeep j (Finset.mem_erase.mp hj).1)))
        (mem_edgeFinset.mpr ((mem_edgeSet (H j')).2 (hkeep j' (Finset.mem_erase.mp hj').1)))
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ] at herase
    omega
  · have hlower (i : I) : AppendixA.B w t ≤ (H i).edgeFinset.card :=
      nonclique_shadow_edge_lower_of_ambient_deletion ht hw (by omega) (hP.1 i) (hP.2.1 i)
        (fun W hW => hex ⟨i, W, hW⟩)
    have hbound : Fintype.card I * AppendixA.B w t ≤ (2 * (w + t) - 1).choose 2 := by
      calc
        _ = ∑ _ : I, AppendixA.B w t := by simp
        _ ≤ ∑ i, (H i).edgeFinset.card := Finset.sum_le_sum (fun i _ => hlower i)
        _ ≤ (⊤ : SimpleGraph V).edgeFinset.card := sum_shadow_edges_le H ⊤ hdisj (fun _ => le_top)
        _ = _ := by rw [card_edgeFinset_top_eq_card_choose_two, hn]
    by_contra! h
    exact (not_le_of_gt hstrict) ((Nat.mul_le_mul_right (AppendixA.B w t) h).trans hbound)

private theorem first_length_two_classes {w t : ℕ} (hw : 2 ≤ w) :
    ∃ P : Fin 2 → Finset (Finset (Fin (2 * (w + t) - 1))), IsSupportFamily P w t := by
  classical
  let k := w + t
  let V := Fin (2 * k - 1)
  have hk : 2 ≤ k := by dsimp [k]; omega
  have havail : k ≤ (Finset.univ : Finset V).card := by simp [V]; omega
  obtain ⟨A, _, hA⟩ := Finset.exists_subset_card_eq havail
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < A.card by rw [hA]; omega)
  let B := insert a Aᶜ
  have haB : a ∉ Aᶜ := by simpa using ha
  have hB : B.card = k := by
    rw [show B = insert a Aᶜ by rfl, Finset.card_insert_of_notMem haB, Finset.card_compl, hA]
    simp [V]
    omega
  have hinter : A ∩ B ⊆ {a} := by
    intro v hv
    obtain ⟨hvA, hvB⟩ := Finset.mem_inter.mp hv
    simpa [B, hvA] using hvB
  have hne : A ≠ B := by
    intro h
    have hkle := Finset.card_le_card hinter
    rw [← h, Finset.inter_self, hA, Finset.card_singleton] at hkle
    omega
  let blocks : Finset (Finset V) := {A, B}
  have hcard : blocks.card = 2 := Finset.card_pair hne
  have hsize : ∀ Q ∈ blocks, Q.card = k := by
    intro Q hQ
    rcases (show Q = A ∨ Q = B by simpa [blocks] using hQ) with rfl | rfl
    · exact hA
    · exact hB
  have hpairs : ∀ ⦃Q Q' : Finset V⦄, Q ∈ blocks → Q' ∈ blocks → Q ≠ Q' →
      (Q ∩ Q').card ≤ 1 := by
    intro Q Q' hQ hQ' hneq
    have hle : (A ∩ B).card ≤ 1 := (Finset.card_le_card hinter).trans_eq (Finset.card_singleton a)
    have hQ₁ : Q = A ∨ Q = B := by simpa [blocks] using hQ
    have hQ₂ : Q' = A ∨ Q' = B := by simpa [blocks] using hQ'
    rcases hQ₁ with rfl | rfl <;> rcases hQ₂ with rfl | rfl
    · exact (hneq rfl).elim
    · exact hle
    · simpa [Finset.inter_comm] using hle
    · exact (hneq rfl).elim
  let e : {Q // Q ∈ blocks} ≃ Fin 2 := Fintype.equivFinOfCardEq (by simpa using hcard)
  have hP := block_support_family blocks w t k hsize rfl hpairs
  dsimp only at hP
  refine ⟨fun i => (e.symm i).val.powerset.filter (fun Q => Q.card = w), ?_⟩
  refine ⟨fun i Q => hP.1 (e.symm i) Q, fun i D => hP.2.1 (e.symm i) D, ?_⟩
  intro i j hij
  exact hP.2.2 (fun h => hij (e.symm.injective h))

/-- At length \(2(w+t)-1\), the strict three-shadow edge threshold gives optimum two. -/
theorem first_positive_remainder_support_optimum {w t : ℕ}
    (ht : 1 ≤ t) (hw : t + 3 < w)
    (hstrict : (2 * (w + t) - 1).choose 2 < 3 * AppendixA.B w t) :
    (∀ m (P : Fin m → Finset (Finset (Fin (2 * (w + t) - 1)))),
      IsSupportFamily P w t → m ≤ 2) ∧
    (∃ P : Fin 2 → Finset (Finset (Fin (2 * (w + t) - 1))), IsSupportFamily P w t) := by
  refine ⟨fun m P hP => ?_, first_length_two_classes (by omega)⟩
  simpa using first_length_upper_bound P (Fintype.card_fin _) ht hw hP hstrict

private theorem first_length_t2_strict_threshold {w : ℕ} (hw : 6 ≤ w) :
    (2 * (w + 2) - 1).choose 2 < 3 * AppendixA.B w 2 := by
  have hdouble (q : ℕ) : 2 * q.choose 2 = q * (q - 1) := by
    rw [Nat.mul_comm, Nat.choose_two_right, Nat.div_mul_cancel (Nat.even_mul_pred_self q).two_dvd]
  have hB : 2 * AppendixA.B w 2 = 2 * w * w := by
    simp only [AppendixA.B, show (2 - 1) / 2 = 0 by decide, Nat.add_zero,
      show 2 / 2 = 1 by decide, Nat.mul_add, hdouble, Nat.add_sub_cancel]
    have he : w = (w - 1) + 1 := by omega
    nlinarith [congrArg (w * ·) he]
  have hn : 2 * (w + 2) - 1 = 2 * w + 3 := by omega
  have hpred : 2 * w + 3 - 1 = 2 * w + 2 := by omega
  have hpoly : 0 < (w - 6)^2 + 7 * (w - 6) + 3 := by positivity
  have hdecomp : w = w - 6 + 6 := by omega
  have hcmp : 2 * (2 * (w + 2) - 1).choose 2 < 2 * (3 * AppendixA.B w 2) := by
    rw [hn, hdouble, hpred, show 2 * (3 * AppendixA.B w 2) = 3 * (2 * AppendixA.B w 2) by ac_rfl, hB]
    rw [hdecomp]
    nlinarith [hpoly]
  omega

/-- At deletion size two, every weight at least six satisfies the strict edge threshold. -/
theorem first_positive_remainder_support_optimum_t2 {w : ℕ} (hw : 6 ≤ w) :
    (∀ m (P : Fin m → Finset (Finset (Fin (2 * (w + 2) - 1)))),
      IsSupportFamily P w 2 → m ≤ 2) ∧
    (∃ P : Fin 2 → Finset (Finset (Fin (2 * (w + 2) - 1))), IsSupportFamily P w 2) := by
  exact first_positive_remainder_support_optimum (by omega) (by omega)
    (first_length_t2_strict_threshold hw)

end CPECCBridge
