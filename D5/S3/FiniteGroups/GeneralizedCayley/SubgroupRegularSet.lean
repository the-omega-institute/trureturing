/- GID: D5/S3/FiniteGroups/GeneralizedCayley/SubgroupRegularSet
   generality: G
   mirror-B: D5/B/S3/FiniteGroups/GeneralizedCayley/SubgroupRegularSet
   mirror-E: none(waiver:pure-finite-group-theorem)
   anchors: []
   utility: none
   digest: Exact classification of regular subgroups in generalized Cayley graphs. -/

import D5.S3.FiniteGroups.GeneralizedCayley.PairedDoubleCosets

namespace D5.S3.FiniteGroups.GeneralizedCayley

open Set Function D5.S3.FiniteGroups.GeneralizedCayley.Selection

variable {G : Type*} [Fintype G] [Group G] {α : G ≃* G} (ha : Involutive α)
variable {H : Subgroup G} (hH : AlphaInvariant α H)

def block (α : G ≃* G) (H : Subgroup G) (x : G) : Set G :=
  D H x ∪ D H (iota α x)

omit [Fintype G] in
include ha hH in
lemma block_eq_of_mem {x y : G} (hy : y ∈ block α H x) :
    block α H y = block α H x := by
  rcases hy with hy | hy
  · have h := DoubleCoset.doubleCoset_eq_of_mem hy
    have h' := DoubleCoset.doubleCoset_eq_of_mem (iota_in_double ha hH hy)
    change D H y = D H x at h
    change D H (iota α y) = D H (iota α x) at h'
    unfold block
    rw [h, h']
  · have h := DoubleCoset.doubleCoset_eq_of_mem hy
    have h' := DoubleCoset.doubleCoset_eq_of_mem (iota_in_double ha hH hy)
    rw [iota_involutive ha x] at h'
    change D H y = D H (iota α x) at h
    change D H (iota α y) = D H x at h'
    unfold block
    rw [h, h', union_comm]

omit [Fintype G] in
include ha hH in
lemma block_stable (x : G) : Stable (iota α) (block α H x) := by
  have hf (a : G) (ha' : a ∈ block α H x) : iota α a ∈ block α H x := by
    rcases ha' with hd | hd
    · exact Or.inr (iota_in_double ha hH hd)
    · have hi := iota_in_double ha hH hd
      rw [iota_involutive ha x] at hi
      exact Or.inl hi
  exact fun a => ⟨fun h => iota_involutive ha a ▸ hf _ h, hf _⟩

omit [Fintype G] in
include ha hH in
lemma block_outside {x : G} (hx : x ∉ H) : block α H x ⊆ (H : Set G)ᶜ :=
  union_subset (double_outside hx) (double_outside (fun h => hx ((iota_mem_iff ha hH x).1 h)))

omit [Fintype G] in
lemma coset_in_block {x y : G} (hy : y ∈ block α H x) :
    rightCoset H y ⊆ block α H x :=
  hy.elim (fun h => (coset_in_double h).trans subset_union_left)
    (fun h => (coset_in_double h).trans subset_union_right)

include ha hH in
lemma paired_block_selection {x : G} (hd : D H (iota α x) ≠ D H x) (b : ℕ)
    (hb : b ≤ (rightCoset H x \ omega α).ncard) :
    RowSelection H (iota α) (block α H x) (block α H x \ omega α) b := by
  obtain ⟨S, hS, hs, hc⟩ := select_paired_cosets ha hH hd b hb
  have hd' : D H (iota α (iota α x)) ≠ D H (iota α x) := by
    rw [iota_involutive ha x]
    exact Ne.symm hd
  have hW := Set.disjoint_union_left.mpr ⟨no_forbidden_in_paired ha hH hd,
    no_forbidden_in_paired ha hH hd'⟩
  exact ⟨S, fun a ha' => ⟨hS ha', (Set.disjoint_left.mp hW) (hS ha')⟩, hs, hc⟩

include ha hH in
lemma stable_block_selection {x : G} (hd : D H (iota α x) = D H x) (b : ℕ)
    (hb : ∀ y ∈ D H x, b ≤ (rightCoset H y \ omega α).ncard)
    (hp : b % 2 = 0 ∨ Nat.card (Rows H (D H x)) % 2 = 0 ∨
      ∃ y ∈ D H x, y ∈ Omega α) :
    RowSelection H (iota α) (block α H x) (block α H x \ omega α) b := by
  simpa [block, hd] using select_stable_coset ha hH hd b hb hp

lemma selection_card {x : G} {S : Set G} (hS : S ⊆ D H x) (b : ℕ)
    (hb : ∀ y ∈ D H x, (S ∩ rightCoset H y).ncard = b) :
    S.ncard = Nat.card (Rows H (D H x)) * b := by
  classical
  let row (a : S) := rowIndex H (D H x) ⟨a.1, hS a.2⟩
  let label (v : Rows H (D H x)) : {a : S // row a = v} ≃ Fin b := by
    let r := Classical.choose (rowIndex_surj H (D H x) v)
    have hr := Classical.choose_spec (rowIndex_surj H (D H x) v)
    have he (a : S) : row a = v ↔ a.1 ∈ rightCoset H r.1 := by
      rw [← hr]
      exact rowIndex_mem_coset hS a r
    let e : {a : S // row a = v} ≃ ↥(S ∩ rightCoset H r.1) :=
      ⟨fun a => ⟨a.1.1, a.1.2, (he _).1 a.2⟩,
      fun a => ⟨⟨a.1,a.2.1⟩, (he _).2 a.2.2⟩, fun _ => rfl, fun _ => rfl⟩
    exact e.trans (Classical.choice (Finite.card_eq.mp (by
      rw [Nat.card_coe_set_eq, Nat.card_fin, hb r.1 r.2])))
  let e := (Equiv.sigmaFiberEquiv row).symm.trans
    ((Equiv.sigmaCongrRight label).trans (Equiv.sigmaEquivProd _ _))
  rw [← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_prod, Nat.card_fin]

include ha hH in
lemma odd_selection_block_condition {x : G} (hx : x ∉ H)
    (hd : D H (iota α x) = D H x) {b : ℕ} (hb : b % 2 ≠ 0)
    (hS : ExternalSelection α H b) :
    Nat.card (Rows H (D H x)) % 2 = 0 ∨ ∃ y ∈ D H x, y ∈ Omega α := by
  classical
  obtain ⟨S, hS, hs, hcard⟩ := hS
  have hstable : Stable (iota α) (D H x) := by
    simpa [block, hd] using block_stable ha hH (H := H) x
  let U := S ∩ D H x
  have hU : Stable (iota α) U := fun a =>
    and_congr (hs a) (hstable a)
  have hUc : U.ncard = Nat.card (Rows H (D H x)) * b :=
    selection_card inter_subset_right b (fun y hy => by
      change ((S ∩ D H x) ∩ rightCoset H y).ncard = b
      rw [inter_assoc, inter_eq_right.mpr (coset_in_double hy)]
      exact hcard y (double_outside hx hy))
  by_contra! h
  have huf : ∀ y ∈ U, iota α y ≠ y := fun y hy he =>
    h.2 y hy.2 ⟨fixed_iff.mp he, (hS hy.1).2⟩
  have he := even_of_fixed_free (iota_involutive ha) hU huf
  have h1 : Nat.card (Rows H (D H x)) % 2 = 1 := by omega
  have h2 : b % 2 = 1 := by omega
  have hp : (Nat.card (Rows H (D H x)) * b) % 2 = 1 := by
    calc
      _ = (Nat.card (Rows H (D H x)) % 2 * (b % 2)) % 2 := Nat.mul_mod ..
      _ = 1 := by rw [h1, h2]
  rw [hUc, hp] at he
  exact Nat.noConfusion he

omit [Fintype G] in
include ha hH in
/-- Combine local selections indexed by the distinct unions of double cosets. -/
theorem external_of_blocks (b : ℕ)
    (h : ∀ x ∉ H, RowSelection H (iota α) (block α H x) (block α H x \ omega α) b) :
    ExternalSelection α H b := by
  classical
  let B := {T : Set G // ∃ x ∉ H, T = block α H x}
  have hB (T : B) : RowSelection H (iota α) T.1 (T.1 \ omega α) b := by
    obtain ⟨x, hx, he⟩ := T.2
    exact he.symm ▸ h x hx
  let pick (T : B) := Classical.choose (hB T)
  have hPick (T : B) := Classical.choose_spec (hB T)
  let S : Set G := ⋃ T : B, pick T
  have hS : S ⊆ (H : Set G)ᶜ \ omega α := by
    intro a ha'
    obtain ⟨T, ht⟩ := mem_iUnion.mp ha'
    obtain ⟨x, hx, he⟩ := T.2
    have hsub := (hPick T).1 ht
    exact ⟨block_outside ha hH hx (he ▸ hsub.1), hsub.2⟩
  refine ⟨S, hS, ?_, ?_⟩
  · intro a
    change iota α a ∈ (⋃ T : B, pick T) ↔ a ∈ (⋃ T : B, pick T)
    simp only [mem_iUnion]
    exact exists_congr (fun T => (hPick T).2.1 a)
  · intro x hx
    let T : B := ⟨block α H x, x, hx, rfl⟩
    have hxt : x ∈ T.1 := Or.inl (DoubleCoset.mem_doubleCoset_self H H x)
    have he : S ∩ rightCoset H x = pick T ∩ rightCoset H x := by
      ext y
      constructor
      · rintro ⟨hy, hyc⟩
        obtain ⟨V, hv⟩ := mem_iUnion.mp hy
        have hyv := ((hPick V).1 hv).1
        obtain ⟨z, hz, heV⟩ := V.2
        have hyT : y ∈ block α H x := coset_in_block hxt hyc
        have he' : V = T := Subtype.ext (heV.trans
          ((block_eq_of_mem ha hH (heV ▸ hyv)).symm.trans (block_eq_of_mem ha hH hyT)))
        exact ⟨he' ▸ hv, hyc⟩
      · rintro ⟨hy, hyc⟩
        exact ⟨mem_iUnion.mpr ⟨T, hy⟩, hyc⟩
    rw [he, (hPick T).2.2 x hxt]

include ha hH in
theorem external_classification : ExternalClassification α H := by
  classical
  intro b
  constructor
  · intro h
    have hOrig := h
    obtain ⟨S, hS, hSi, hSc⟩ := h
    have hcap (x : G) (hx : x ∉ H) : b ≤ (rightCoset H x \ omega α).ncard := by
      rw [← hSc x hx]
      exact Set.ncard_le_ncard (fun a ha' => ⟨ha'.2, (hS ha'.1).2⟩)
    refine ⟨hcap, or_iff_not_imp_left.mpr (fun hb => ?_)⟩
    have hbpos : 1 ≤ b := by omega
    apply external_of_blocks ha hH
    intro x hx
    by_cases hd : D H (iota α x) = D H x
    · apply stable_block_selection ha hH hd
        (hb := fun y hy => hbpos.trans (hcap y (double_outside hx hy)))
      exact Or.inr (odd_selection_block_condition ha hH hx hd hb hOrig)
    · exact paired_block_selection ha hH hd 1 (hbpos.trans (hcap x hx))
  · rintro ⟨hcap, hp⟩
    apply external_of_blocks ha hH
    intro x hx
    by_cases hd : D H (iota α x) = D H x
    · apply stable_block_selection ha hH hd
        (hb := fun y hy => hcap y (double_outside hx hy))
      rcases hp with hb | hperf
      · exact Or.inl hb
      · exact Or.inr (odd_selection_block_condition ha hH hx hd (by decide) hperf)
    · exact paired_block_selection ha hH hd b (hcap x hx)

/-- The exterior right-coset minimum gives the classification for every involutory
automorphism, with no subgroup hypothesis on the forbidden set. -/
theorem classification_lmin (α : G ≃* G) (ha : Involutive α) (H : Subgroup G)
    (hp : (H : Set G) ≠ univ) (hH : AlphaInvariant α H) (a b : ℕ) :
    SubgroupRegularSet α H a b ↔
      a ≤ ((H : Set G) \ omega α).ncard ∧ b ≤ Lmin α H ∧
      (a % 2 = 0 ∨ Nonempty (Set.inter (H : Set G) (Omega α))) ∧
      (b % 2 = 0 ∨ SubgroupPerfectCode α H) :=
  classification_of_external ha hH hp (external_classification ha hH) a b

/-- The classification with the hypotheses of the second closing Problem. -/
theorem result : claim :=
  claim_of_external (fun _ _ _ _ ha _ _ hH _ => external_classification ha hH)

/-- The classification in the capacity notation of Theorem 4.7. -/
theorem classification_piecewise (α : G ≃* G) (ha : Involutive α) (H : Subgroup G)
    (hp : (H : Set G) ≠ univ) (hH : AlphaInvariant α H) (hW : OmegaIsSubgroup α)
    [Decidable (omega α ⊆ (H : Set G))] (a b : ℕ) :
    SubgroupRegularSet α H a b ↔
      a ≤ ((H : Set G) \ omega α).ncard ∧
      b ≤ (if omega α ⊆ (H : Set G) then (H : Set G).ncard
        else ((H : Set G) \ omega α).ncard) ∧
      (a % 2 = 0 ∨ Nonempty (Set.inter (H : Set G) (Omega α))) ∧
      (b % 2 = 0 ∨ SubgroupPerfectCode α H) := by
  rw [← Lmin_eq_piecewise hp hW]
  exact classification_lmin α ha H hp hH a b

end D5.S3.FiniteGroups.GeneralizedCayley
