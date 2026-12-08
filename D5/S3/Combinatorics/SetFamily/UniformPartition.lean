/- GID: D5/S3/Combinatorics/SetFamily/UniformPartition
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SetFamily/UniformPartition
   mirror-E: none(waiver:general-structural-theorem)
   anchors: []
   utility: none
   digest: Equal two- and three-part partitions of a nonempty finite ground set in the same hereditary family force uniform partitions for each divisor count k >= 2. -/

import Mathlib.Combinatorics.SimpleGraph.Regularity.Equitabilise

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Uniform partitions in hereditary families

Equal two- and three-part partitions of a nonempty finite ground set in the same
hereditary family force uniform partitions for every divisor at least two.
-/

namespace D5.S3.Combinatorics.SetFamily.UniformPartition

open Finset
open scoped BigOperators

variable {α : Type*} [DecidableEq α]
variable {H : Finset α → Prop} {s A B C D E : Finset α} {k t : ℕ}

/-- A finite partition into exactly `k` admissible parts, each of size `t`. -/
def HasUniformPartition (H : Finset α → Prop) (s : Finset α) (k t : ℕ) : Prop :=
  ∃ P : Finpartition s, P.parts.card = k ∧ ∀ u ∈ P.parts, H u ∧ u.card = t

private def Pieces (H : Finset α → Prop) (s : Finset α) (t : ℕ) : Prop :=
  ∃ P : Finpartition s, ∀ u ∈ P.parts, H u ∧ u.card = t

private theorem card_mul_of_parts {P : Finpartition s}
    (h : ∀ u ∈ P.parts, H u ∧ u.card = t) : P.parts.card * t = s.card := by
  rw [← P.sum_card_parts]
  exact (Finset.sum_const_nat fun u hu => (h u hu).2).symm

private theorem pieces_tally (ht : 0 < t) (hst : s.card = k * t) (h : Pieces H s t) :
    HasUniformPartition H s k t := by
  obtain ⟨P, hP⟩ := h
  exact ⟨P, Nat.eq_of_mul_eq_mul_right ht ((card_mul_of_parts hP).trans hst), hP⟩

private theorem split_uniform
    (hH : ∀ ⦃u v⦄, u ⊆ v → H v → H u) (hs : H s) (hd : t ∣ s.card) :
    Pieces H s t := by
  obtain ⟨q, hq⟩ := hd
  have hc : q * t + 0 * (t + 1) = s.card := by simpa [Nat.mul_comm] using hq.symm
  let P : Finpartition s := ⊥
  refine ⟨P.equitabilise hc, fun u hu => ⟨hH ((P.equitabilise hc).subset hu) hs, ?_⟩⟩
  rcases Finpartition.card_eq_of_mem_parts_equitabilise hu with he | he
  · exact he
  have hzero := P.card_filter_equitabilise_big hc
  exact False.elim (Finset.notMem_empty u (card_eq_zero.mp hzero ▸ mem_filter.mpr ⟨hu, he⟩))

private theorem one_piece (ht : 0 < t) (hs : H s) (hc : s.card = t) : Pieces H s t := by
  have hne : s ≠ ⊥ := (card_pos.mp (hc ▸ ht)).ne_empty
  refine ⟨Finpartition.indiscrete hne, ?_⟩
  simp [Finpartition.indiscrete, hs, hc]

private theorem join_pieces (hAB : Disjoint A B) (hA : Pieces H A t) (hB : Pieces H B t) :
    Pieces H (A ∪ B) t := by
  obtain ⟨P, hP⟩ := hA
  obtain ⟨Q, hQ⟩ := hB
  let S (b : Bool) := if b then A else B
  let R (b : Bool) : Finpartition (S b) :=
    match b with
    | false => Q
    | true => P
  have hS : (univ : Finset Bool).SupIndep S := by
    apply Set.PairwiseDisjoint.supIndep
    intro i hi j hj hij
    cases i <;> cases j <;> simp_all [Function.onFun, S, disjoint_comm]
  have he : (univ : Finset Bool).sup S = A ∪ B := by
    ext x
    simp [S]
  refine ⟨(Finpartition.combine R hS).copy he, ?_⟩
  intro u hu
  change u ∈ (Finpartition.combine R hS).parts at hu
  obtain ⟨b, _, hb⟩ := Finset.mem_biUnion.mp hu
  cases b
  · exact hQ u hb
  · exact hP u hb

private theorem inter_halves (hAB : Disjoint A B) (hcover : A ∪ B = s) (hC : C ⊆ s) :
    (C ∩ A).card + (C ∩ B).card = C.card := by
  have he : (C ∩ A) ∪ (C ∩ B) = C := by
    rw [← inter_union_distrib_left, hcover, inter_eq_left.mpr hC]
  rw [← card_union_of_disjoint (hAB.mono inter_subset_right inter_subset_right), he]

private theorem choose_row_piece (hAB : Disjoint A B) {a b : ℕ}
    (ha : a ≤ (C ∩ A).card) (hb : b ≤ (C ∩ B).card) :
    ∃ U ⊆ C, U.card = a + b ∧ (U ∩ A).card = a ∧ (U ∩ B).card = b := by
  obtain ⟨X, hX, hXcard⟩ := exists_subset_card_eq ha
  obtain ⟨Y, hY, hYcard⟩ := exists_subset_card_eq hb
  have hXA := hX.trans inter_subset_right
  have hYB := hY.trans inter_subset_right
  have hYA : Disjoint Y A := hAB.symm.mono_left hYB
  have hXB : Disjoint X B := hAB.mono_left hXA
  refine ⟨X ∪ Y, union_subset (hX.trans inter_subset_left) (hY.trans inter_subset_left), ?_⟩
  rw [card_union_of_disjoint (hAB.mono hXA hYB), hXcard, hYcard]
  rw [union_inter_distrib_right, inter_eq_left.mpr hXA, disjoint_iff_inter_eq_empty.mp hYA,
    union_empty, union_inter_distrib_right, disjoint_iff_inter_eq_empty.mp hXB,
    empty_union, inter_eq_left.mpr hYB, hXcard, hYcard]
  exact ⟨rfl, rfl, rfl⟩

private theorem finish_cuts
    (hH : ∀ ⦃u v⦄, u ⊆ v → H v → H u) (hA : H A) (hB : H B)
    (hAB : Disjoint A B) (hcover : A ∪ B = s)
    {U : Finset α} (hU : U ⊆ s) (hpieces : Pieces H U t)
    (ha : t ∣ A.card - (U ∩ A).card) (hb : t ∣ B.card - (U ∩ B).card) :
    Pieces H s t := by
  have ha' : (A \ U).card = A.card - (U ∩ A).card := by
    have := card_sdiff_add_card_inter A U
    rw [inter_comm A U] at this
    omega
  have hb' : (B \ U).card = B.card - (U ∩ B).card := by
    have := card_sdiff_add_card_inter B U
    rw [inter_comm B U] at this
    omega
  have he : ((A \ U) ∪ (B \ U)) ∪ U = s := by
    rw [← union_sdiff_distrib, hcover, sdiff_union_of_subset hU]
  have hrem : Disjoint ((A \ U) ∪ (B \ U)) U :=
    disjoint_union_left.mpr ⟨disjoint_sdiff.symm, disjoint_sdiff.symm⟩
  rw [← he]
  exact join_pieces hrem
    (join_pieces (hAB.mono sdiff_subset sdiff_subset)
      (split_uniform hH (hH sdiff_subset hA) (ha' ▸ ha))
      (split_uniform hH (hH sdiff_subset hB) (hb' ▸ hb))) hpieces

private theorem two_deficient_rows
    (hH : ∀ ⦃u v⦄, u ⊆ v → H v → H u) (hA : H A) (hB : H B)
    (hC : H C) (hD : H D)
    (hAB : Disjoint A B) (hCD : Disjoint C D) (hcover : A ∪ B = s)
    (hrows : C ∪ D ∪ E = s) {a c d : ℕ}
    (hAc : A.card = a) (hBc : B.card = a) (hCc : C.card = c) (hDc : D.card = c)
    (hEc : E.card = c) (ht : t = 2 * d) (htpos : 0 < t)
    (hcapacity : t + d ≤ c) (hbound : c + d ≤ a)
    (hsmallC : (C ∩ A).card < d) (hsmallD : (D ∩ A).card < d)
    (hd₁ : t ∣ a - d) (hd₃ : t ∣ a - 3 * d) : Pieces H s t := by
  have hCs : C ⊆ s := by rw [← hrows]; exact subset_union_left.trans subset_union_left
  have hDs : D ⊆ s := by rw [← hrows]; exact subset_union_right.trans subset_union_left
  have hAs : A ⊆ s := hcover ▸ subset_union_left
  have hAsplit : (C ∩ A) ∪ (D ∩ A) ∪ (E ∩ A) = A := by
    rw [← union_inter_distrib_right, ← union_inter_distrib_right, hrows, inter_eq_right.mpr hAs]
  have hsum : d ≤ (C ∩ A).card + (D ∩ A).card := by
    have h₁ := card_union_le ((C ∩ A) ∪ (D ∩ A)) (E ∩ A)
    have h₂ := card_union_le (C ∩ A) (D ∩ A)
    have h₃ := card_le_card (inter_subset_left : E ∩ A ⊆ E)
    rw [hAsplit, hAc] at h₁
    omega
  have hCB := inter_halves hAB hcover hCs
  have hDB := inter_halves hAB hcover hDs
  let x := (C ∩ A).card
  let y := d - x
  have hxy : x + y = d := by dsimp [x, y]; omega
  have hy : y ≤ (D ∩ A).card := by dsimp [x, y]; omega
  have hxB : t - x ≤ (C ∩ B).card := by dsimp [x]; omega
  have hyB : t - y ≤ (D ∩ B).card := by omega
  obtain ⟨U, hUC, hUcard, hUA, hUB⟩ :=
    choose_row_piece hAB (le_rfl : x ≤ (C ∩ A).card) hxB
  obtain ⟨V, hVD, hVcard, hVA, hVB⟩ := choose_row_piece hAB hy hyB
  have hUV := hCD.mono hUC hVD
  have hcountA : ((U ∪ V) ∩ A).card = d := by
    rw [union_inter_distrib_right, card_union_of_disjoint
      (hUV.mono inter_subset_left inter_subset_left), hUA, hVA, hxy]
  have hcountB : ((U ∪ V) ∩ B).card = 3 * d := by
    rw [union_inter_distrib_right, card_union_of_disjoint
      (hUV.mono inter_subset_left inter_subset_left), hUB, hVB]
    omega
  apply finish_cuts hH hA hB hAB hcover (union_subset (hUC.trans hCs) (hVD.trans hDs))
      (join_pieces hUV (one_piece htpos (hH hUC hC) (by omega))
        (one_piece htpos (hH hVD hD) (by omega)))
  · rwa [hAc, hcountA]
  · rwa [hBc, hcountB]

/-- Equal two- and three-part partitions in a hereditary family force equal partitions for
every divisor of the ground-set size that is at least two. -/
theorem all_uniform_partitions_of_two_three
    (hH : ∀ ⦃u v⦄, u ⊆ v → H v → H u) (hs : 0 < s.card)
    (h₂ : HasUniformPartition H s 2 (s.card / 2))
    (h₃ : HasUniformPartition H s 3 (s.card / 3))
    (hk : 2 ≤ k) (hkd : k ∣ s.card) :
    HasUniformPartition H s k (s.card / k) := by
  classical
  let t := s.card / k
  let a := s.card / 2
  let c := s.card / 3
  have hn : s.card = k * t := (Nat.mul_div_cancel' hkd).symm
  have htpos : 0 < t := by
    by_contra! h
    have hz : t = 0 := Nat.eq_zero_of_le_zero h
    rw [hz, Nat.mul_zero] at hn
    exact (Nat.ne_of_gt hs) hn
  obtain ⟨P, hPcard, hP⟩ := h₂
  obtain ⟨Q, hQcard, hQ⟩ := h₃
  have hna : 2 * a = s.card := hPcard ▸ card_mul_of_parts hP
  have hnc : 3 * c = s.card := hQcard ▸ card_mul_of_parts hQ
  obtain ⟨A, B, hneAB, hparts⟩ := card_eq_two.mp hPcard
  have hAm : A ∈ P.parts := by simp [hparts]
  have hBm : B ∈ P.parts := by simp [hparts]
  have hA := hP A hAm
  have hB := hP B hBm
  have hAB : Disjoint A B := P.disjoint hAm hBm hneAB
  have hcover : A ∪ B = s := by simpa [hparts] using P.sup_parts
  by_cases heven : k % 2 = 0
  · have hhalf : a = k / 2 * t := by
      have he : k = 2 * (k / 2) := by omega
      have hh := congrArg (fun x : ℕ => x * t) he
      rw [Nat.mul_assoc] at hh
      omega
    apply pieces_tally htpos hn (join_pieces hAB (split_uniform hH hA.1 ?_)
      (split_uniform hH hB.1 ?_) |> fun h => hcover ▸ h)
    · exact ⟨k / 2, by rw [hA.2, ← Nat.mul_comm, ← hhalf]⟩
    · exact ⟨k / 2, by rw [hB.2, ← Nat.mul_comm, ← hhalf]⟩
  by_cases hk3 : k = 3
  · subst k
    exact ⟨Q, hQcard, hQ⟩
  have hk5 : 5 ≤ k := by omega
  have hkm : k % 2 = 1 := by omega
  have htm : t % 2 = 0 := by
    have hh := congrArg (fun x : ℕ => x % 2) (hn.symm.trans hna.symm)
    change (k * t) % 2 = (2 * a) % 2 at hh
    simpa [Nat.mul_mod, hkm] using hh
  let d := t / 2
  have ht : t = 2 * d := by dsimp [d]; omega
  have hac : a = k * d := by
    have hh := congrArg (k * ·) ht
    rw [← Nat.mul_assoc, Nat.mul_comm k 2, Nat.mul_assoc] at hh
    omega
  have hct : 5 * t ≤ 3 * c := (Nat.mul_le_mul_right t hk5).trans (hn.symm.trans hnc.symm).le
  have hcapacity : t + d ≤ c := by omega
  have hbound : c + d ≤ a := by omega
  have hd₁ : t ∣ a - d := by
    refine ⟨k / 2, ?_⟩
    have hh : k = 2 * (k / 2) + 1 := by omega
    rw [hac, ht]
    conv_lhs => rw [hh, Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel,
      Nat.mul_assoc, Nat.mul_comm (k / 2) d, ← Nat.mul_assoc]
  have hd₃ : t ∣ a - 3 * d := by
    have hh : a - d - t = a - 3 * d := by omega
    rw [← hh]
    exact Nat.dvd_sub hd₁ (dvd_refl t)
  apply pieces_tally htpos hn
  by_cases hmixed : ∃ R ∈ Q.parts, d ≤ (R ∩ A).card ∧ d ≤ (R ∩ B).card
  · obtain ⟨R, hRm, hRA, hRB⟩ := hmixed
    obtain ⟨U, hUR, hu, hua, hub⟩ := choose_row_piece hAB hRA hRB
    refine finish_cuts hH hA.1 hB.1 hAB hcover (hUR.trans (Q.subset hRm))
      (one_piece htpos (hH hUR (hQ R hRm).1) (by omega)) ?_ ?_
    · rwa [hA.2, hua]
    · rwa [hB.2, hub]
  have hdef (R : Finset α) (hR : R ∈ Q.parts) :
      (R ∩ A).card < d ∨ (R ∩ B).card < d := by
    by_contra! hh
    exact hmixed ⟨R, hR, hh⟩
  obtain ⟨C, D, E, hneCD, hneCE, hneDE, hparts'⟩ := card_eq_three.mp hQcard
  have hCm : C ∈ Q.parts := by simp [hparts']
  have hDm : D ∈ Q.parts := by simp [hparts']
  have hEm : E ∈ Q.parts := by simp [hparts']
  have solve (R S T : Finset α) (hR : R ∈ Q.parts) (hS : S ∈ Q.parts)
      (hT : T ∈ Q.parts) (hne : R ≠ S) (hrs : R ∪ S ∪ T = s) :
      ((R ∩ A).card < d ∧ (S ∩ A).card < d) ∨
        ((R ∩ B).card < d ∧ (S ∩ B).card < d) → Pieces H s t := by
    rintro (⟨hRA, hSA⟩ | ⟨hRB, hSB⟩)
    · exact two_deficient_rows hH hA.1 hB.1 (hQ R hR).1 (hQ S hS).1 hAB
        (Q.disjoint hR hS hne) hcover hrs hA.2 hB.2 (hQ R hR).2 (hQ S hS).2
        (hQ T hT).2 ht htpos hcapacity hbound hRA hSA hd₁ hd₃
    · exact two_deficient_rows hH hB.1 hA.1 (hQ R hR).1 (hQ S hS).1 hAB.symm
        (Q.disjoint hR hS hne) (union_comm A B ▸ hcover) hrs hB.2 hA.2 (hQ R hR).2
        (hQ S hS).2 (hQ T hT).2 ht htpos hcapacity hbound hRB hSB hd₁ hd₃
  have hCDE : C ∪ D ∪ E = s := by
    simpa [hparts', union_assoc] using Q.sup_parts
  have hCED : C ∪ E ∪ D = s := by simpa [union_left_comm, union_comm, union_assoc] using hCDE
  have hDEC : D ∪ E ∪ C = s := by simpa [union_left_comm, union_comm, union_assoc] using hCDE
  have hc := hdef C hCm
  have hd := hdef D hDm
  have he := hdef E hEm
  rcases hc with hc | hc <;> rcases hd with hd | hd <;> rcases he with he | he
  all_goals first
    | exact solve C D E hCm hDm hEm hneCD hCDE (Or.inl ⟨hc, hd⟩)
    | exact solve C D E hCm hDm hEm hneCD hCDE (Or.inr ⟨hc, hd⟩)
    | exact solve C E D hCm hEm hDm hneCE hCED (Or.inl ⟨hc, he⟩)
    | exact solve C E D hCm hEm hDm hneCE hCED (Or.inr ⟨hc, he⟩)
    | exact solve D E C hDm hEm hCm hneDE hDEC (Or.inl ⟨hd, he⟩)
    | exact solve D E C hDm hEm hCm hneDE hDEC (Or.inr ⟨hd, he⟩)


end D5.S3.Combinatorics.SetFamily.UniformPartition
