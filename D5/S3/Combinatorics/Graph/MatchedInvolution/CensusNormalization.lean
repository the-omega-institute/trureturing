/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/CensusNormalization
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/CensusNormalization
   mirror-E: none(waiver:deficit-six-mathematical-proof)
   anchors: []
   utility: none
   digest: An involution on a finite set is conjugate to an action exchanging adjacent pairs. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.SixEdgeWitnesses

namespace AndresRezan.Census

open SimpleGraph

/-- The permutation exchanging adjacent pairs among the first `2*k` vertices. -/
def act (n k : ℕ) (v : Fin n) : Fin n :=
  let u := if v.val < 2 * k then
      if v.val % 2 = 0 then v.val + 1 else v.val - 1
    else v.val
  if hu : u < n then ⟨u, hu⟩ else v

theorem act_involutive {n k : ℕ} (hk : 2 * k ≤ n) : Function.Involutive (act n k) := by
  intro v
  have hv := v.isLt
  by_cases h : v.val < 2 * k
  · by_cases hm : v.val % 2 = 0
    · have hn : v.val + 1 < 2 * k := by omega
      simp [act, h, hm, hn, hn.trans_le hk,
        show (v.val + 1) % 2 ≠ 0 by omega, hv]
    · have hn : v.val - 1 < 2 * k := by omega
      have he : v.val - 1 + 1 = v.val := by omega
      simp [act, h, hm, hn, hn.trans_le hk,
        show (v.val - 1) % 2 = 0 by omega, he, hv]
  · simp [act, h, hv]

def normalPerm {n k : ℕ} (hk : 2 * k ≤ n) : Equiv.Perm (Fin n) :=
  ⟨act n k, act n k, act_involutive hk, act_involutive hk⟩

theorem act_ne_iff {n k : ℕ} (hk : 2 * k ≤ n) (v : Fin n) :
    act n k v ≠ v ↔ v.val < 2 * k := by
  have hv := v.isLt
  by_cases h : v.val < 2 * k
  · by_cases hm : v.val % 2 = 0
    · have hn : v.val + 1 < n := by omega
      simp [act, h, hm, hn, Fin.ext_iff]
    · have hn : v.val - 1 < n := by omega
      simp [act, h, hm, hn, Fin.ext_iff]
      omega
  · simp [act, h, hv]

private theorem normalPerm_card_support {n k : ℕ} (hk : 2 * k ≤ n) :
    (normalPerm hk).support.card = 2 * k := by
  have heq : (normalPerm hk).support = Finset.univ.map (Fin.castLEEmb hk) := by
    ext v
    rw [Equiv.Perm.mem_support, Finset.mem_map]
    change act n k v ≠ v ↔ _
    rw [act_ne_iff hk]
    exact ⟨fun h ↦ ⟨⟨v.val, h⟩, Finset.mem_univ _, Fin.ext rfl⟩,
      fun ⟨x, _, hx⟩ ↦ hx ▸ x.isLt⟩
  simp [heq]

private theorem cycleType_involutive {n : ℕ} (σ : Equiv.Perm (Fin n))
    (hσ : Function.Involutive σ) :
    σ.cycleType = Multiset.replicate σ.cycleType.card 2 :=
  Equiv.Perm.cycleType_of_pow_prime_eq_one (p := 2) (by
    ext v
    simpa [pow_two] using congrArg Fin.val (hσ v))

theorem exists_normal_conjugacy {n : ℕ} (σ : Equiv.Perm (Fin n))
    (hσ : Function.Involutive σ) :
    ∃ k, 2 * k ≤ n ∧ ∃ p : Equiv.Perm (Fin n), ∀ v, p (σ v) = act n k (p v) := by
  let k := σ.cycleType.card
  have hs := σ.sum_cycleType
  have hb := σ.sum_cycleType_le
  rw [cycleType_involutive σ hσ] at hs hb
  simp only [Multiset.sum_replicate, nsmul_eq_mul, Nat.cast_id, Fintype.card_fin] at hs hb
  have hk : 2 * k ≤ n := by omega
  let τ := normalPerm hk
  have ht : τ.cycleType.card = k := by
    have hsum := τ.sum_cycleType
    rw [cycleType_involutive τ (act_involutive hk)] at hsum
    simp only [Multiset.sum_replicate, nsmul_eq_mul, Nat.cast_id, normalPerm_card_support, τ] at hsum
    change τ.cycleType.card * 2 = 2 * k at hsum
    omega
  have hc : IsConj σ τ := Equiv.Perm.isConj_of_cycleType_eq (by
    conv_lhs => rw [cycleType_involutive σ hσ]
    conv_rhs => rw [cycleType_involutive τ (act_involutive hk), ht])
  obtain ⟨p, hp⟩ := isConj_iff.mp hc
  refine ⟨k, hk, p, fun v ↦ ?_⟩
  have he := congrArg (fun q : Equiv.Perm (Fin n) ↦ q (p v)) hp
  simp only [Equiv.Perm.mul_apply] at he
  change p (σ (p.symm (p v))) = act n k (p v) at he
  simpa only [Equiv.symm_apply_apply] using he

end AndresRezan.Census
