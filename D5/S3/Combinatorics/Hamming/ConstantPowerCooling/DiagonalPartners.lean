/- GID: D5/S3/Combinatorics/Hamming/ConstantPowerCooling/DiagonalPartners
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Hamming/ConstantPowerCooling/DiagonalPartners
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Distinct partners at two full positions force at most one nonfull diagonal. -/

import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.PencilMatching

/-! A single missing cross position cannot prevent both partner contradictions. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CPECCBridge

theorem diagonal_partner_bound {I V : Type*} [DecidableEq V]
    (N F : Finset I) (dis : Disjoint N F) (nf : 2 ≤ F.card)
    (gap : Finset (I × I)) (ng : gap.card ≤ 1)
    (row col light : I → V) (A B : I → Finset V)
    (shared : ∀ k ∈ F, light k ∈ A k ∩ B k ∧ (A k ∩ B k).card ≤ 1)
    (same : ∀ i ∈ N, ∀ j ∈ N, i ≠ j → (i,j) ∉ gap → row i = col j)
    (left : ∀ i ∈ N, ∀ k ∈ F, (i,k) ∉ gap → row i ∈ A k ∧ row i ≠ light k)
    (right : ∀ j ∈ N, ∀ k ∈ F, (k,j) ∉ gap → col j ∈ B k) :
    N.card ≤ 1 := by
  classical
  have unique := Finset.card_le_one.mp ng
  have forbid (i j : I) (hi : i ∈ N) (hj : j ∈ N) (ne : i ≠ j)
      (hit : (i,j) ∉ gap) : False := by
    have spoil (k : I) (hk : k ∈ F) : (i,k) ∈ gap ∨ (k,j) ∈ gap := by
      by_contra! good
      obtain ⟨ra, diff⟩ := left i hi k hk good.1
      have rb : row i ∈ B k := by
        rw [same i hi j hj ne hit]
        exact right j hj k hk good.2
      obtain ⟨lk, cap⟩ := shared k hk
      exact diff (Finset.card_le_one.mp cap _ (Finset.mem_inter.mpr ⟨ra, rb⟩) _ lk)
    obtain ⟨k, hk, l, hl, kl⟩ := Finset.one_lt_card.mp nf
    rcases spoil k hk with p | p <;> rcases spoil l hl with q | q
    · exact kl (congrArg Prod.snd (unique _ p _ q))
    · have eq : i = l := congrArg Prod.fst (unique _ p _ q)
      exact Finset.disjoint_left.mp dis hi (eq.symm ▸ hl)
    · have eq : k = i := congrArg Prod.fst (unique _ p _ q)
      exact Finset.disjoint_left.mp dis hi (eq ▸ hk)
    · exact kl (congrArg Prod.fst (unique _ p _ q))
  apply Finset.card_le_one.mpr
  intro i hi j hj
  by_contra ne
  by_cases h : (i,j) ∈ gap
  · exact forbid j i hj hi (Ne.symm ne) (fun g => ne (congrArg Prod.fst (unique _ h _ g)))
  exact forbid i j hi hj ne h

end CPECCBridge
