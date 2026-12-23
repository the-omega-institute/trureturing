/- GID: D5/S3/Algebra/DeMorganInvolutions
   generality: G
   mirror-B: D5/B/S3/Algebra/DeMorganInvolutions
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Order-reversing involutions of power sets come from point involutions, which count their fixed sets. -/

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Lattice
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.Order

/-!
# De Morgan involutions of a power set

An order-reversing involution of the subsets of `X` complements the preimage under a
unique involution of `X`. Its fixed sets are the sets containing exactly one point of
each orbit pair, so they exist exactly when the point involution moves every point.
-/

set_option autoImplicit false

namespace D5.S3.Algebra.DeMorganInvolutions

variable {X : Type*}

/-- The order-reversing involutions of a power set are exactly the complements of
preimages under an involution of the underlying type, and the formula determines it. -/
theorem antitone_involutive_iff (κ : Set X → Set X) :
    Antitone κ ∧ Function.Involutive κ ↔
      ∃ σ : X → X, Function.Involutive σ ∧ (∀ S, κ S = (σ ⁻¹' S)ᶜ) ∧
        ∀ τ : X → X, (∀ S, κ S = (τ ⁻¹' S)ᶜ) → τ = σ := by
  constructor
  · rintro ⟨hanti, hinv⟩
    have hrev (S T : Set X) : κ S ⊆ κ T ↔ T ⊆ S :=
      ⟨fun h => by simpa only [hinv _] using hanti h, fun h => hanti h⟩
    have hpoint (x : X) : ∃ y, κ {x}ᶜ = {y} := by
      have hne : (κ {x}ᶜ).Nonempty := by
        rw [Set.nonempty_iff_ne_empty]
        intro h
        have h1 : ({x}ᶜ : Set X) ⊆ κ ∅ := by rw [← h, hinv]
        have h2 : Set.univ ⊆ ({x}ᶜ : Set X) := by
          rw [← hrev, h]
          exact Set.empty_subset _
        exact h2 (Set.mem_univ x) rfl
      obtain ⟨y, hy⟩ := hne
      refine ⟨y, (Set.singleton_subset_iff.2 hy).antisymm' ?_⟩
      have h1 : ({x}ᶜ : Set X) ⊆ κ {y} := by
        rw [← hinv {x}ᶜ, hrev]
        exact Set.singleton_subset_iff.2 hy
      rw [← hinv {y}, hrev]
      have h2 : x ∉ κ {y} := by
        intro hx
        have huniv : κ {y} = Set.univ := Set.eq_univ_of_forall fun z => by
          by_cases hz : z = x
          · exact hz ▸ hx
          · exact h1 hz
        have h3 : ({y} : Set X) ⊆ ∅ := by
          rw [← hrev, huniv]
          exact Set.subset_univ _
        exact h3 rfl
      exact fun z hz hzx => h2 (hzx ▸ hz)
    choose σ hσ using hpoint
    have hmem (S : Set X) (x : X) : σ x ∈ S ↔ x ∉ κ S := by
      rw [← Set.singleton_subset_iff, ← hσ, ← Set.subset_compl_singleton_iff]
      conv_lhs => rw [← hinv S]
      exact hrev _ _
    have hform (S : Set X) : κ S = (σ ⁻¹' S)ᶜ := by
      ext x
      rw [Set.mem_compl_iff, Set.mem_preimage, hmem, not_not]
    refine ⟨σ, fun x => ?_, hform, fun τ hτ => funext fun x => ?_⟩
    · have h := hinv {x}
      rw [hform (κ {x}), hform {x}] at h
      have hx : x ∈ ({x} : Set X) := rfl
      rw [← h] at hx
      simpa using hx
    · have h : τ x ∈ ({τ x} : Set X) := rfl
      have h' : x ∉ κ {τ x} := by
        rw [hτ]
        exact not_not.2 h
      exact ((hmem _ _).2 h').symm
  · rintro ⟨σ, hσ, hform, -⟩
    refine ⟨fun S T h => ?_, fun S => ?_⟩
    · rw [hform, hform]
      exact Set.compl_subset_compl.2 (Set.preimage_mono h)
    · rw [hform, hform, Set.preimage_compl, compl_compl, ← Set.preimage_comp,
        hσ.comp_self, Set.preimage_id]

private theorem fixed_iff (σ : X → X) (S : Set X) :
    (σ ⁻¹' S)ᶜ = S ↔ ∀ x, x ∈ S ↔ σ x ∉ S := by
  rw [eq_comm, Set.ext_iff]
  rfl

private theorem exists_fixed_preimage_iff {σ : X → X} (hσ : Function.Involutive σ) :
    (∃ S : Set X, (σ ⁻¹' S)ᶜ = S) ↔ ∀ x, σ x ≠ x := by
  classical
  constructor
  · rintro ⟨S, hS⟩ x hx
    have h := (fixed_iff σ S).1 hS x
    rw [hx] at h
    exact iff_not_self h
  · intro hfree
    let _ : LinearOrder X := IsWellOrder.linearOrder WellOrderingRel
    refine ⟨{x | x < σ x}, (fixed_iff σ _).2 fun x => ?_⟩
    simp only [Set.mem_ofPred_eq, hσ x, not_lt]
    exact ⟨le_of_lt, fun h => lt_of_le_of_ne h (hfree x).symm⟩

private theorem card_fixed_preimage_sq [Finite X] {σ : X → X} (hσ : Function.Involutive σ)
    (hfree : ∀ x, σ x ≠ x) :
    Nat.card {S : Set X // (σ ⁻¹' S)ᶜ = S} ^ 2 = 2 ^ Nat.card X := by
  classical
  obtain ⟨T, hT⟩ := (exists_fixed_preimage_iff hσ).2 hfree
  rw [fixed_iff] at hT
  let e : {S : Set X // (σ ⁻¹' S)ᶜ = S} ≃ Set T :=
    { toFun := fun S => {t | (t : X) ∈ S.1}
      invFun := fun A => ⟨{x | if h : x ∈ T then ⟨x, h⟩ ∈ A
          else ⟨σ x, not_not.1 (mt (hT x).2 h)⟩ ∉ A}, (fixed_iff σ _).2 fun x => by
        by_cases h : x ∈ T
        · have h' : σ x ∉ T := (hT x).1 h
          simp [h, h', hσ x]
        · have h' : σ x ∈ T := not_not.1 (mt (hT x).2 h)
          simp [h, h']⟩
      left_inv := by
        rintro ⟨S, hS⟩
        apply Subtype.ext
        ext x
        by_cases h : x ∈ T
        · simp [h]
        · simp [h, (fixed_iff σ S).1 hS x]
      right_inv := by
        intro A
        ext t
        simp }
  let g : T ≃ (Tᶜ : Set X) :=
    { toFun := fun t => ⟨σ t, (hT t).1 t.2⟩
      invFun := fun t => ⟨σ t, not_not.1 (mt (hT t).2 t.2)⟩
      left_inv := fun t => Subtype.ext (hσ t)
      right_inv := fun t => Subtype.ext (hσ t) }
  have hX : Nat.card X = Nat.card T + Nat.card T := by
    rw [← Nat.card_congr (Equiv.Set.sumCompl T), Nat.card_sum, Nat.card_congr g]
  have hset : Nat.card (Set T) = 2 ^ Nat.card T := by
    have := Fintype.ofFinite T
    rw [Nat.card_eq_fintype_card, Fintype.card_set, Nat.card_eq_fintype_card]
  rw [Nat.card_congr e, hset, hX, pow_add, sq]

private theorem singleton_iff {κ : Set X → Set X} {σ : X → X} (hσ : Function.Involutive σ)
    (hform : ∀ S, κ S = (σ ⁻¹' S)ᶜ) : (∀ x, κ {x} ≠ {x}ᶜ) ↔ ∀ x, σ x ≠ x := by
  refine forall_congr' fun x => not_congr ?_
  rw [hform, compl_inj_iff, Set.ext_iff]
  constructor
  · intro h
    exact (h x).2 rfl
  · intro h y
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact hσ.eq_iff.trans (by rw [h, eq_comm])

/-- An order-reversing involution fixes some set exactly when it sends no singleton to
its complement. -/
theorem exists_fixed_iff {κ : Set X → Set X} (ha : Antitone κ) (hi : Function.Involutive κ) :
    (∃ S, κ S = S) ↔ ∀ x, κ {x} ≠ {x}ᶜ := by
  obtain ⟨σ, hσ, hform, -⟩ := (antitone_involutive_iff κ).1 ⟨ha, hi⟩
  rw [singleton_iff hσ hform, ← exists_fixed_preimage_iff hσ]
  simp only [hform]

/-- On a finite type the number of fixed sets is the square root of the number of all
sets exactly when no singleton is sent to its complement. -/
theorem card_fixed_sq_iff [Finite X] {κ : Set X → Set X} (ha : Antitone κ)
    (hi : Function.Involutive κ) :
    Nat.card {S // κ S = S} ^ 2 = 2 ^ Nat.card X ↔ ∀ x, κ {x} ≠ {x}ᶜ := by
  constructor
  · intro h
    refine (exists_fixed_iff ha hi).1 ?_
    by_contra hn
    have : IsEmpty {S // κ S = S} := ⟨fun S => hn ⟨S.1, S.2⟩⟩
    rw [Nat.card_of_isEmpty] at h
    exact pow_ne_zero _ two_ne_zero (h.symm.trans (zero_pow two_ne_zero))
  · intro h
    obtain ⟨σ, hσ, hform, -⟩ := (antitone_involutive_iff κ).1 ⟨ha, hi⟩
    simp only [hform]
    exact card_fixed_preimage_sq hσ ((singleton_iff hσ hform).1 h)

end D5.S3.Algebra.DeMorganInvolutions
