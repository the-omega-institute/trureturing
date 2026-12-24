/- GID: D5/S3/Combinatorics/Hamming/ConstantPowerCooling/FreeInvolutionExtension
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Hamming/ConstantPowerCooling/FreeInvolutionExtension
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: A free involution extends a packing at a replication-ten point. -/

import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.PencilExtension

/-! Deriving the pencil hypotheses from the free action in Research 23. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CPECCBridge

open Finset

variable {V : Type*} [DecidableEq V]

omit [DecidableEq V] in
private theorem invariant_even (f : V → V) (inv : Function.Involutive f)
    (free : ∀ x, f x ≠ x) (B : Finset V) (closed : ∀ x ∈ B, f x ∈ B) :
    B.card % 2 = 0 := by
  classical
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    by_cases h : B.Nonempty
    · obtain ⟨x, hx⟩ := h
      have fx := mem_erase.mpr ⟨free x, closed x hx⟩
      have sub : (B.erase x).erase (f x) ⊂ B :=
        (erase_subset _ _).trans_ssubset (erase_ssubset hx)
      have e := ih _ sub (by
        intro y hy
        obtain ⟨yf, hy⟩ := mem_erase.mp hy
        obtain ⟨yx, yb⟩ := mem_erase.mp hy
        exact mem_erase.mpr ⟨fun a => yx (inv.injective a),
          mem_erase.mpr ⟨fun a => yf ((inv y).symm.trans (congrArg f a)), closed y yb⟩⟩)
      rw [card_erase_of_mem fx, card_erase_of_mem hx] at e
      have := card_pos.mpr ⟨f x, fx⟩
      rw [card_erase_of_mem hx] at this
      omega
    · simp [not_nonempty_iff_eq_empty.mp h]

theorem free_involution_extension [Fintype V] (hv : Fintype.card V = 112)
    (C : Finset (Finset V)) (hk : ∀ B ∈ C, B.card = 11)
    (hl : ∀ ⦃A B : Finset V⦄, A ∈ C → B ∈ C → A ≠ B → (A ∩ B).card ≤ 1)
    (many : 104 ≤ C.card) (f : V → V) (inv : Function.Involutive f)
    (free : ∀ x, f x ≠ x) (act : ∀ B ∈ C, B.image f ∈ C)
    (z : V) (deg : (C.filter fun B => z ∈ B).card = 10) :
    ∃ B : Finset V, B.card = 11 ∧ (B.image f).card = 11 ∧ Disjoint B (B.image f) ∧
      ∀ A ∈ C, (A ∩ B).card ≤ 1 ∧ (A ∩ B.image f).card ≤ 1 := by
  classical
  have dis (B : Finset V) (hb : B ∈ C) : Disjoint B (B.image f) := by
    have ne : B ≠ B.image f := by
      intro e
      have even := invariant_even f inv free B (fun x hx => e.symm ▸ mem_image_of_mem f hx)
      rw [hk B hb] at even
      contradiction
    apply disjoint_left.mpr
    intro x xb xf
    obtain ⟨y, yb, rfl⟩ := mem_image.mp xf
    exact free y (card_le_one.mp (hl hb (act B hb) ne) (f y)
      (mem_inter.mpr ⟨xb, mem_image_of_mem f yb⟩) y
      (mem_inter.mpr ⟨yb, mem_image.mpr ⟨f y, xb, inv y⟩⟩))
  let P := fun x => C.filter fun B => x ∈ B
  have sym (x : V) : (P x).card ≤ (P (f x)).card := by
    have inj : Function.Injective (fun B : Finset V => B.image f) := by
      apply Function.Involutive.injective
      intro B
      change (B.image f).image f = B
      rw [image_image, show f ∘ f = id from funext inv, image_id]
    rw [← card_image_of_injective (P x) inj]
    apply card_le_card
    intro A ha
    obtain ⟨B, hb, rfl⟩ := mem_image.mp ha
    obtain ⟨bc, xb⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨act B bc, mem_image_of_mem f xb⟩
  have dq : (P (f z)).card = 10 := by
    have h := sym (f z)
    rw [inv] at h
    exact (le_antisymm h (sym z)).trans deg
  let G := packedGraph C (fun B => B)
  let N := fun x => G.neighborFinset x
  have adj (x y : V) : y ∈ N x ↔ G.Adj x y := by
    simp only [N, SimpleGraph.mem_neighborFinset]
  have size (x : V) : (N x).card = 10 * (P x).card := by
    unfold N G
    rw [SimpleGraph.card_neighborFinset_eq_degree, packedGraph_degree C _ 11 hk hl]
  have avoid (x : V) : f x ∉ N x := by
    intro h
    obtain ⟨B, hb, xb, fb⟩ := (packedGraph_adj_iff C (fun B => B) x (f x)).mp
      ((adj x _).mp h)
    exact disjoint_left.mp (dis B hb) (mem_of_mem_erase fb) (mem_image_of_mem f xb)
  have self (x : V) : x ∉ N x := fun h => ((adj x x).mp h).ne rfl
  let T := (N z)ᶜ \ {z, f z}
  have ht : T.card = 10 := by
    have sub : ({z, f z} : Finset V) ⊆ (N z)ᶜ := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | h
      · exact mem_compl.mpr (self _)
      · exact mem_compl.mpr (h.symm ▸ avoid z)
    unfold T
    rw [card_sdiff_of_subset sub, card_compl, hv, size, show (P z).card = 10 from deg,
      card_pair (free z).symm]
  have miss (x : V) (hx : x ∈ T) : ¬ G.Adj x z := fun h =>
    mem_compl.mp (mem_sdiff.mp hx).1 ((adj z x).mpr h.symm)
  have cap (x : V) (hx : x ∈ T) : (P x).card ≤ 10 := by
    have out := (mem_sdiff.mp hx).2
    simp only [mem_insert, mem_singleton, not_or] at out
    have zx : z ≠ f x := fun e => out.2 ((inv x).symm.trans (congrArg f e.symm))
    have bd := card_le_univ (insert z (insert x (insert (f x) (N x))))
    have zn : z ∉ N x := fun h => miss x hx ((adj x z).mp h)
    rw [hv, card_insert_of_notMem (by simp [Ne.symm out.1, zx, zn]),
      card_insert_of_notMem (by simp [(free x).symm, self x]),
      card_insert_of_notMem (avoid x), size] at bd
    omega
  refine pencil_extension hv C (fun B => B) hk hl many
    (fun B hb => ⟨B.image f, act B hb, dis B hb⟩) T ht z (f z)
    (by simp [T]) (by simp [T]) (free z).symm miss ?_ deg dq ?_
    (fun x => 10 - (P x).card) (fun x hx => Nat.add_sub_of_le (cap x hx))
    f inv rfl (fun B hb => ⟨B.image f, act B hb, rfl⟩)
  · intro x xz xf xt
    by_contra h
    apply xt
    exact mem_sdiff.mpr ⟨mem_compl.mpr (fun e => h ((adj z x).mp e).symm),
      by simp [xz, xf]⟩
  · intro B hb fb
    exact ⟨B.image f, act B hb, mem_image.mpr ⟨f z, fb, inv z⟩, dis B hb⟩

end CPECCBridge
