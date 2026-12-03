/- GID: D5/S3/FiniteGroups/GeneralizedCayley/PairedDoubleCosets
   generality: G
   mirror-B: D5/B/S3/FiniteGroups/GeneralizedCayley/PairedDoubleCosets
   mirror-E: none(waiver:pure-finite-group-theorem)
   anchors: []
   utility: none
   digest: Uniform selections in paired distinct double cosets. -/

import D5.S3.FiniteGroups.GeneralizedCayley.StableDoubleCoset

namespace D5.S3.FiniteGroups.GeneralizedCayley

open Set Function D5.S3.FiniteGroups.GeneralizedCayley.Selection

variable {G : Type*} [Fintype G] [Group G] {α : G ≃* G} (ha : Involutive α)
variable {H : Subgroup G} (hH : AlphaInvariant α H)

omit [Fintype G] in
def cosetEquiv (H : Subgroup G) (x : G) : H ≃ ↥(rightCoset H x) where
  toFun h := ⟨h.1 * x, h.1, h.2, rfl⟩
  invFun y := ⟨y.1 * x⁻¹, by obtain ⟨h, hh, he⟩ := y.2; rw [← he]; simpa [mul_assoc]⟩
  left_inv h := Subtype.ext (by simp [mul_assoc])
  right_inv y := Subtype.ext (by simp [mul_assoc])

omit [Fintype G] in
noncomputable def rowToH (x : G) (v : Rows H (D H x)) :
    {z : D H x // rowIndex H (D H x) z = v} ≃ H := by
  classical
  let r := Classical.choose (rowIndex_surj H (D H x) v)
  have hr : rowIndex H (D H x) r = v := Classical.choose_spec (rowIndex_surj H (D H x) v)
  have hrow (z : D H x) : rowIndex H (D H x) z = v ↔ z.1 ∈ rightCoset H r.1 := by
    rw [← hr]
    exact rowIndex_mem_coset (fun _ h => h) z r
  let e : {z : D H x // rowIndex H (D H x) z = v} ≃ ↥(rightCoset H r.1) :=
    ⟨fun z => ⟨z.1.1, (hrow _).1 z.2⟩,
      fun z => ⟨⟨z.1, coset_in_double r.2 z.2⟩, (hrow _).2 z.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  exact e.trans (cosetEquiv H r.1).symm

omit [Fintype G] in
lemma card_double (x : G) :
    Nat.card ↥(D H x) = Nat.card ↥(Rows H (D H x)) * Nat.card H := by
  let e := (Equiv.sigmaFiberEquiv (rowIndex H (D H x))).symm.trans
    ((Equiv.sigmaCongrRight (rowToH (H := H) x)).trans (Equiv.sigmaEquivProd _ _))
  exact (Nat.card_congr e).trans (Nat.card_prod _ _)

omit [Fintype G] in
include ha hH in
lemma doubleEquiv (x : G) : Nonempty (↥(D H x) ≃ ↥(D H (iota α x))) := by
  have hEq := iota_doubleCoset ha hH x
  exact ⟨(show Set.BijOn (iota α) (D H x) (D H (iota α x)) from
    ⟨fun _ hz => hEq ▸ mem_image_of_mem _ hz, (iota_involutive ha).injective.injOn,
      fun _ hz => hEq.symm ▸ hz⟩).equiv⟩

include ha hH in
theorem select_paired_cosets {x : G} (hd : D H (iota α x) ≠ D H x) (b : ℕ)
    (hb : b ≤ (rightCoset H x \ omega α).ncard) :
    RowSelection H (iota α) (D H x ∪ D H (iota α x)) (D H x ∪ D H (iota α x)) b := by
  classical
  let D₀ := D H x
  let D₁ := D H (iota α x)
  let R₀ := Rows H D₀
  let R₁ := Rows H D₁
  let n := Nat.card R₀
  let c := (rightCoset H x ∩ leftCoset H x).ncard
  have hx : x ∈ D₀ := DoubleCoset.mem_doubleCoset_self H H x
  have hn : n ≠ 0 := (Finite.card_pos_iff.mpr
    (⟨rowIndex H D₀ ⟨x, hx⟩⟩ : Nonempty R₀)).ne'
  let : NeZero n := ⟨hn⟩
  have hcard : Nat.card R₀ = Nat.card R₁ := by
    obtain ⟨f⟩ := doubleEquiv ha hH (H := H) x
    have he := Nat.card_congr f
    rw [card_double x, card_double (iota α x)] at he
    have hpos : 0 < Nat.card H := Finite.card_pos_iff.mpr ⟨1⟩
    exact Nat.eq_of_mul_eq_mul_right hpos he
  have hzmod : Nat.card (ZMod n) = n := by rw [Nat.card_eq_fintype_card, ZMod.card]
  let e₀ : R₀ ≃ ZMod n := Classical.choice (Finite.card_eq.mp hzmod.symm)
  let e₁ : R₁ ≃ ZMod n := Classical.choice (Finite.card_eq.mp (hcard.symm.trans hzmod.symm))
  let j (a : D₀) : D₁ := ⟨iota α a.1, iota_in_double ha hH a.2⟩
  let l (a : D₀) := e₀ (rowIndex H D₀ a)
  let r (a : D₀) := e₁ (rowIndex H D₁ (j a))
  let rep₀ (v : ZMod n) := Classical.choose (rowIndex_surj H D₀ (e₀.symm v))
  let rep₁ (w : ZMod n) := Classical.choose (rowIndex_surj H D₁ (e₁.symm w))
  have h₀ (a : D₀) (v : ZMod n) : l a = v ↔ a.1 ∈ rightCoset H (rep₀ v).1 := by
    have h := Classical.choose_spec (rowIndex_surj H D₀ (e₀.symm v))
    change e₀ (rowIndex H D₀ a) = v ↔ _
    rw [← e₀.eq_symm_apply, ← h]
    exact rowIndex_mem_coset (fun _ h => h) a (rep₀ v)
  have h₁ (a : D₀) (w : ZMod n) : r a = w ↔ iota α a.1 ∈ rightCoset H (rep₁ w).1 := by
    have h := Classical.choose_spec (rowIndex_surj H D₁ (e₁.symm w))
    change e₁ (rowIndex H D₁ (j a)) = w ↔ _
    rw [← e₁.eq_symm_apply, ← h]
    exact rowIndex_mem_coset (fun _ h => h) (j a) (rep₁ w)
  have hf (a y : G) : a ∈ iota α '' rightCoset H y ↔ iota α a ∈ rightCoset H y := by
    constructor
    · rintro ⟨t, ht, rfl⟩
      rwa [iota_involutive ha t]
    · exact fun h => ⟨iota α a, h, iota_involutive ha a⟩
  let raw (v w : ZMod n) : {a : D₀ // l a = v ∧ r a = w} ≃
      ↥(rightCoset H (rep₀ v).1 ∩ iota α '' rightCoset H (rep₁ w).1) :=
    ⟨fun a => ⟨a.1.1, (h₀ _ _).1 a.2.1, (hf _ _).2 ((h₁ _ _).1 a.2.2)⟩,
      fun a => ⟨⟨a.1, coset_in_double (rep₀ v).2 a.2.1⟩,
        (h₀ _ _).2 a.2.1, (h₁ _ _).2 ((hf _ _).1 a.2.2)⟩,
      fun _ => rfl, fun _ => rfl⟩
  let labels (v w : ZMod n) : {a : D₀ // l a = v ∧ r a = w} ≃ Fin c :=
    (raw v w).trans (Classical.choice (Finite.card_eq.mp (by
      rw [Nat.card_fin, Nat.card_coe_set_eq, iota_rightCoset hH _ ha]
      have h := iota_in_double ha hH (rep₁ w).2
      rw [iota_involutive ha x] at h
      exact (doubleCoset_cells x _ _ (rep₀ v).2 h).2)))
  have hbc : b ≤ n * c := by
    let v := l ⟨x, hx⟩
    let f : {a : D₀ // l a = v} → ZMod n := fun a => r a.1
    let e : {a : D₀ // l a = v} ≃ ZMod n × Fin c :=
      (Equiv.sigmaFiberEquiv f).symm.trans ((Equiv.sigmaCongrRight (fun w =>
        (show {a : {a : D₀ // l a = v} // f a = w} ≃ {a : D₀ // l a = v ∧ r a = w}
          from ⟨fun a => ⟨a.1.1, a.1.2, a.2⟩, fun a => ⟨⟨a.1,a.2.1⟩,a.2.2⟩,
            fun _ => rfl, fun _ => rfl⟩).trans (labels v w))).trans (Equiv.sigmaEquivProd _ _))
    have hrow (a : D₀) : l a = v ↔ a.1 ∈ rightCoset H x := by
      change e₀ _ = e₀ _ ↔ _
      rw [e₀.injective.eq_iff]
      exact rowIndex_mem_coset (fun _ h => h) a ⟨x, hx⟩
    let f' : {a : D₀ // l a = v} ≃ ↥(rightCoset H x) :=
      ⟨fun a => ⟨a.1.1, (hrow _).1 a.2⟩, fun a =>
        ⟨⟨a.1, coset_in_double hx a.2⟩, (hrow _).2 a.2⟩, fun _ => rfl, fun _ => rfl⟩
    have he := Nat.card_congr (f'.symm.trans e)
    rw [Nat.card_coe_set_eq, Nat.card_prod, hzmod, Nat.card_fin] at he
    exact (Set.ncard_le_ncard Set.sdiff_subset).trans_eq he |>.trans' hb
  obtain ⟨T, hleft, hright⟩ := select_paired_block l r c b labels hbc
  let U : Set G := Subtype.val '' T
  have hU : U ⊆ D₀ := by rintro y ⟨a,ha,rfl⟩; exact a.2
  have hUi : iota α '' U ⊆ D₁ := by
    rintro y ⟨a,haU,rfl⟩
    exact iota_in_double ha hH (hU haU)
  have hD : Disjoint D₀ D₁ := by
    by_contra h
    exact hd (DoubleCoset.eq_of_not_disjoint h).symm
  refine ⟨U ∪ iota α '' U, union_subset (hU.trans subset_union_left) (hUi.trans subset_union_right),
    ?_, ?_⟩
  · intro a
    constructor
    · rintro (ha' | ⟨y, hy, he⟩)
      · exact Or.inr ⟨iota α a, ha', iota_involutive ha a⟩
      · exact Or.inl ((iota_involutive ha).injective he ▸ hy)
    · rintro (ha' | ⟨y, hy, rfl⟩)
      · exact Or.inr ⟨a, ha', rfl⟩
      · exact Or.inl (by rwa [iota_involutive ha y])
  · intro y hy
    rcases hy with hy | hy
    · have he : (U ∪ iota α '' U) ∩ rightCoset H y = U ∩ rightCoset H y := by
        ext a
        exact ⟨fun ⟨h, hr⟩ => ⟨h.resolve_right
          (fun hi => Set.disjoint_left.mp hD (coset_in_double hy hr) (hUi hi)), hr⟩,
          fun ⟨h, hr⟩ => ⟨Or.inl h, hr⟩⟩
      have hrow (a : D₀) : l a = l ⟨y,hy⟩ ↔ a.1 ∈ rightCoset H y := by
        change e₀ _ = e₀ _ ↔ _
        rw [e₀.injective.eq_iff]
        exact rowIndex_mem_coset (fun _ h => h) a ⟨y,hy⟩
      have himg : U ∩ rightCoset H y = Subtype.val '' (T ∩ {a | l a = l ⟨y, hy⟩}) := by
        ext a
        constructor
        · rintro ⟨⟨z, hz, rfl⟩, hza⟩
          exact ⟨z, ⟨hz, (hrow _).2 hza⟩, rfl⟩
        · rintro ⟨z, ⟨hz, hza⟩, rfl⟩
          exact ⟨⟨z, hz, rfl⟩, (hrow _).1 hza⟩
      rw [he, himg, Subtype.val_injective.injOn.ncard_image, hleft]
    · have he : (U ∪ iota α '' U) ∩ rightCoset H y = (iota α '' U) ∩ rightCoset H y := by
        ext a
        exact ⟨fun ⟨h, hr⟩ => ⟨h.resolve_left
          (fun hu => Set.disjoint_left.mp hD (hU hu) (coset_in_double hy hr)), hr⟩,
          fun ⟨h, hr⟩ => ⟨Or.inr h, hr⟩⟩
      let f (a : D₀) := iota α a.1
      have hrow (a : D₀) : r a = e₁ (rowIndex H D₁ ⟨y,hy⟩) ↔ f a ∈ rightCoset H y := by
        change e₁ _ = e₁ _ ↔ _
        rw [e₁.injective.eq_iff]
        exact rowIndex_mem_coset (fun _ h => h) (j a) ⟨y,hy⟩
      have himg : (iota α '' U) ∩ rightCoset H y =
          f '' (T ∩ {a | r a = e₁ (rowIndex H D₁ ⟨y,hy⟩)}) := by
        ext a
        constructor
        · rintro ⟨⟨t, ⟨z, hz, rfl⟩, rfl⟩, hza⟩
          exact ⟨z, ⟨hz, (hrow _).2 hza⟩, rfl⟩
        · rintro ⟨z, ⟨hz, hza⟩, rfl⟩
          exact ⟨⟨z.1, ⟨z, hz, rfl⟩, rfl⟩, (hrow _).1 hza⟩
      have hinj : Function.Injective f := (iota_involutive ha).injective.comp Subtype.val_injective
      rw [he, himg, hinj.injOn.ncard_image, hright]

end D5.S3.FiniteGroups.GeneralizedCayley
