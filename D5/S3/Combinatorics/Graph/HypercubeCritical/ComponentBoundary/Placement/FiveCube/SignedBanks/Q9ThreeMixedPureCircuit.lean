import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9TwoMixedPureCircuit

/-! Injectivity on the mixed overlap propagates the local support bound through
all transverse banks of a colour. -/
set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ThreeMixedPureCircuit

open Finset Module
open BalancedCriticalSpectrum (Q IsBalanced IsSwitching)
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open D5.S3.LinearAlgebra.DiagonalCodeShortening
open Q9ChosenBankTransport (chosenSupport lift transverse)
open Q9IsotropicHuang (parity flipSign)
open Q9MinimumDistanceOperator (minimumDisplacements)
open Q9TransverseSelfDual (code mem_code paritySign paritySign_ne_zero)
open Q9ModThreeTransverseCompression (freeTwist freeTwist_involutive twistBanks)
open Q9ThreeMixedCodeDuality (mixed_restrictions)
open Q9ThreeMixedSplitParity (no_three_mixed_split)
open Q9TransverseEdgeProfile (bank)
open private column_fixed raw_sites raw_sites_card raw_sites_nonempty cross_dist from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ThreeMixedSplitParity
open private sites mem_sites from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9MixedParityPlane
open private bankMod freeAction_apply freeSignAction_apply from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ModThreeTransverseCompression
open private freeSignInt from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ChosenBankTransportMod3
open private bank_ratio from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9RankOneBankCapacity
open private exists_flip_of_nonzero flip_of_distance_four outer_layers_card from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FreeTwistShellBound
open private self_dual finrank_code parity_class_size parity_complement_size small_weight from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9TwoMixedPureCircuit
open private free from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9OppositeMixedParity
open private cubeParity from D5.S3.Combinatorics.Graph.HypercubeSubQuorum

local notation "𝔽₃" => ZMod 3
local notation "flip" => BalancedCriticalSpectrum.flip
local notation "V" => (Q 5 → 𝔽₃)

private def near (U : Finset (Q 5)) : Finset (Q 5) :=
  univ.filter fun u => ∃ i : Fin 5, flip u i ∈ U

private theorem near_le_eleven {U : Finset (Q 5)} {x : Q 5}
    (h : ∀ u ∈ U, hammingDist x u = 4) : (near U).card ≤ 11 := by
  have hs : near U ⊆ univ.filter (fun u => hammingDist x u = 3 ∨ hammingDist x u = 5) := by
    intro u hu
    obtain ⟨i, hi⟩ := (mem_filter.mp hu).2
    exact mem_filter.mpr ⟨mem_univ _, flip_of_distance_four x u i (h _ hi)⟩
  exact (card_le_card hs).trans_eq (outer_layers_card x)

private theorem near_of_singleton {U : Finset (Q 5)} (hu : U.card = 1) :
    (near U).card = 5 := by
  obtain ⟨x, rfl⟩ := card_eq_one.mp hu
  have he : near {x} = (univ : Finset (Fin 5)).image (flip x) := by
    ext u
    simp only [near, mem_filter, mem_image, mem_univ, true_and, mem_singleton]
    exact exists_congr fun i => ⟨fun h => by rw [← h, BalancedCriticalSpectrum.flip_flip],
      fun h => by rw [← h, BalancedCriticalSpectrum.flip_flip]⟩
  rw [he, card_image_of_injective _ (BalancedCubeComponentBoundary.flip_injective x),
    card_univ, Fintype.card_fin]

open Classical in
private theorem transfer_column {f : Q 4 → V} {S : Finset (Q 4)}
    (h : ∀ u, (fun s => f s u) ∈ shorten code S) (u : Q 5) :
    (fun s => freeTwist (f s) u) ∈ shorten code S := by
  let k (i : Fin 5) := (flipSign i u : 𝔽₃) * (freeSignInt (flip u i) : 𝔽₃)
  have he : (fun s => freeTwist (f s) u) =
      ∑ i : Fin 5, k i • (fun s => f s (flip u i)) := by
    funext s
    simp only [freeTwist, Module.End.mul_apply, freeAction_apply, freeSignAction_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, k, mul_assoc]
  rw [he]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ (k i) (h (flip u i))

open Classical in
private theorem supported_from_overlap {C : Finset (Q 9)} {σ : Q 9 → ℝ} {b : Bool}
    (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hs : IsSwitching C σ) (p : Q 4) (M : Finset (Q 4))
    (hM : ∀ m ∈ M, cubeParity m = cubeParity p)
    (hker : shorten code (chosenSupport C b \ M) = ⊥) :
    let f := bankMod C σ b
    let U := M.biUnion (fun s => sites (f s))
    ∀ s, sites (f s) ⊆ if cubeParity s = cubeParity p then U else near U := by
  let S := chosenSupport C b
  let f := bankMod C σ b
  let U := M.biUnion fun s => sites (f s)
  let t (s : Q 4) := if cubeParity s = cubeParity p then f s else freeTwist (f s)
  have hcol (u : Q 5) : (fun s => twistBanks f s u) ∈ shorten code S := by
    have hc := column_fixed (b := b) hr hs u
    exact mem_shorten.mpr ⟨(mem_code _).mpr hc.2, hc.1⟩
  have hrel (u : Q 5) : (fun s => t s u) ∈ shorten code S := by
    have he (s : Q 4) : t s = if cubeParity p then freeTwist (twistBanks f s)
        else twistBanks f s := by
      cases hp : cubeParity p <;> cases hs' : cubeParity s <;>
        simp [t, twistBanks, hp, hs']
      exact (freeTwist_involutive (f s)).symm
    cases hp : cubeParity p
    · simpa only [he, hp, Bool.false_eq_true, ite_false] using hcol u
    · simpa only [he, hp, ite_true] using transfer_column hcol u
  have hin (u : Q 5) (hu : u ∉ U) : ∀ s, t s u = 0 := by
    have hc : (fun s => t s u) ∈ shorten code (S \ M) := by
      have hg := mem_shorten.mp (hrel u)
      refine mem_shorten.mpr ⟨hg.1, fun s hn => ?_⟩
      by_cases hS : s ∈ S
      · have hMs : s ∈ M := by simpa [mem_sdiff, hS] using hn
        have hz : f s u = 0 := by
          by_contra hz
          exact hu (mem_biUnion.mpr ⟨s, hMs, mem_sites.mpr hz⟩)
        simpa [t, hM s hMs] using hz
      · exact hg.2 s hS
    rw [show shorten code (S \ M) = ⊥ from hker, Submodule.mem_bot] at hc
    exact fun s => congrFun hc s
  change ∀ s, sites (f s) ⊆ if cubeParity s = cubeParity p then U else near U
  intro s u hu
  by_cases hp : cubeParity s = cubeParity p
  · rw [ite_eq_left hp]
    by_contra hm
    exact (mem_sites.mp hu) (by simpa [t, hp] using hin u hm s)
  · rw [ite_eq_right hp]
    have htwist : freeTwist (t s) = f s := by
      rw [show t s = freeTwist (f s) by simp [t, hp]]
      exact freeTwist_involutive (f s)
    have hne : freeTwist (t s) u ≠ 0 := by
      rw [htwist]
      exact mem_sites.mp hu
    obtain ⟨i, hi⟩ := exists_flip_of_nonzero hne
    refine mem_filter.mpr ⟨mem_univ _, i, ?_⟩
    by_contra hm
    exact hi (hin _ hm s)

open Classical in
private theorem chosen_bound {C : Finset (Q 9)} {σ : Q 9 → ℝ} {b : Bool}
    (hs : IsSwitching C σ) (p : Q 4) (U : Finset (Q 5))
    (h : ∀ s, sites (bankMod C σ b s) ⊆ if cubeParity s = cubeParity p then U else near U) :
    (C.filter fun x => parity x = b).card ≤
      ((chosenSupport C b).filter fun q => cubeParity q = cubeParity p).card * U.card +
      ((chosenSupport C b).filter fun q => cubeParity q ≠ cubeParity p).card * (near U).card := by
  let S := chosenSupport C b
  let n (s : Q 4) := (bank C transverse b s).card
  have hsum : (∑ q : Q 4, n q) = (C.filter fun x => parity x = b).card :=
    (card_eq_sum_card_fiberwise (f := fun x : Q 9 => x ∘ transverse)
      (s := C.filter fun x => parity x = b) (t := (univ : Finset (Q 4)))
      (fun _ _ => mem_univ _)).symm
  have hrestrict : ∑ s ∈ S, n s = ∑ s : Q 4, n s := by
    apply sum_subset (subset_univ _)
    intro s _ hn
    have hz : ¬ (bank C transverse b s).Nonempty := by
      simpa [S, chosenSupport] using hn
    simp [n, not_nonempty_iff_eq_empty.mp hz]
  rw [← hsum, ← hrestrict, ← sum_filter_add_sum_filter_not S
    (fun q => cubeParity q = cubeParity p) n]
  apply Nat.add_le_add
  · refine sum_le_card_nsmul _ _ _ (fun q hq => ?_)
    change (bank C transverse b q).card ≤ _
    rw [← raw_sites_card hs q]
    exact card_le_card (by simpa only [ite_eq_left (mem_filter.mp hq).2] using h q)
  · refine sum_le_card_nsmul _ _ _ (fun q hq => ?_)
    change (bank C transverse b q).card ≤ _
    rw [← raw_sites_card hs q]
    exact card_le_card (by simpa only [ite_eq_right (mem_filter.mp hq).2] using h q)

private theorem finrank_of_injective_overlap (S M : Finset (Q 4))
    (h : shorten code (S \ M) = ⊥) :
    finrank 𝔽₃ (shorten code S) = finrank 𝔽₃ (shortenedRestriction code S M) := by
  have hr := finrank_puncture_shorten_add_finrank_shorten_sdiff code S M
  rw [h, finrank_bot, add_zero] at hr
  exact hr.symm

private theorem card_le_ten (S : Finset (Q 4)) (hS : finrank 𝔽₃ (shorten code S) ≤ 2) :
    S.card ≤ 10 := by
  have h := finrank_shorten_add_finrank_eq_card_add_finrank_shorten_compl
    paritySign paritySign_ne_zero code self_dual S
  rw [finrank_code] at h
  omega

set_option maxHeartbeats 1000000 in
open Classical in
private theorem occupancy_of_line {R B : Finset (Q 9)} {b : Bool} {p : Q 4}
    (hr : ((hypercube 9).induce (R : Set (Q 9))).IsRegularOfDegree 3)
    (hb : ((hypercube 9).induce (B : Set (Q 9))).IsRegularOfDegree 3)
    (hR : IsBalanced R) (hB : IsBalanced B)
    (hp : p ∈ chosenSupport R b ∩ chosenSupport B b)
    (hpar : ∀ m ∈ chosenSupport R b ∩ chosenSupport B b, cubeParity m = cubeParity p)
    (hline : finrank 𝔽₃ (shorten code (chosenSupport R b)) = 1)
    (hplane : finrank 𝔽₃ (shorten code (chosenSupport B b)) = 2)
    (hkerR : shorten code (chosenSupport R b \ chosenSupport B b) = ⊥)
    (hkerB : shorten code (chosenSupport B b \ chosenSupport R b) = ⊥)
    (hdist : ∀ s u v, lift u s ∈ bank R transverse b s →
      lift v s ∈ bank B transverse b s → hammingDist u v = 4) :
    (R.filter fun x => parity x = b).card + (B.filter fun x => parity x = b).card ≤ 120 := by
  obtain ⟨σ, hσ⟩ := hR
  obtain ⟨τ, hτ⟩ := hB
  let S := chosenSupport R b
  let T := chosenSupport B b
  let M := S ∩ T
  let f := bankMod R σ b
  let g := bankMod B τ b
  let U := M.biUnion (fun s => sites (f s))
  let V' := M.biUnion (fun s => sites (g s))
  let E (X : Finset (Q 4)) := X.filter fun s => cubeParity s = cubeParity p
  let O (X : Finset (Q 4)) := X.filter fun s => cubeParity s ≠ cubeParity p
  have hsupport (m : Q 4) (hm : m ∈ M) : sites (f m) = sites (f p) := by
    obtain ⟨a, ha, he⟩ := bank_ratio hr hσ hline (mem_inter.mp hp).1 (mem_inter.mp hm).1
    change f m = a • (if cubeParity m = cubeParity p then f p else freeTwist (f p)) at he
    rw [ite_eq_left (hpar m hm)] at he
    ext u
    simp [mem_sites, he, Pi.smul_apply, smul_eq_mul, ha]
  have hcross (u : Q 5) (hu : u ∈ U) (v : Q 5) (hv : v ∈ V') : hammingDist u v = 4 := by
    obtain ⟨r, hrM, hur⟩ := mem_biUnion.mp hu
    obtain ⟨s, hsM, hvs⟩ := mem_biUnion.mp hv
    have hus : u ∈ sites (f s) := (hsupport s hsM).symm ▸ ((hsupport r hrM) ▸ hur)
    exact hdist s u v ((raw_sites hσ s u).mp hus) ((raw_sites hτ s v).mp hvs)
  obtain ⟨u, hu₀⟩ := raw_sites_nonempty hσ (mem_inter.mp hp).1
  obtain ⟨v, hv₀⟩ := raw_sites_nonempty hτ (mem_inter.mp hp).2
  have hu : u ∈ U := mem_biUnion.mpr ⟨p, hp, hu₀⟩
  have hv : v ∈ V' := mem_biUnion.mpr ⟨p, hp, hv₀⟩
  have hcap := Q9FiveAxisFibreCapacity.cross_distance_four_card_bound U V' ⟨u, hu⟩ ⟨v, hv⟩ hcross
  have hNu := near_le_eleven fun w hw => (hammingDist_comm v w).trans (hcross w hw v hv)
  have hNv := near_le_eleven fun w hw => hcross u hu w hw
  have hE (X : Finset (Q 4)) : (E X).card ≤ 8 := by
    rw [← parity_class_size (cubeParity p)]
    exact card_le_card (filter_subset_filter _ (subset_univ _))
  have hO : (O S).card + (O T).card ≤ 8 := by
    have hdis : Disjoint (O S) (O T) := by
      refine disjoint_left.mpr fun i hi hj => (mem_filter.mp hi).2 ?_
      exact hpar i (mem_inter.mpr ⟨(mem_filter.mp hi).1, (mem_filter.mp hj).1⟩)
    rw [← card_union_of_disjoint hdis, ← parity_complement_size (cubeParity p)]
    exact card_le_card (union_subset (filter_subset_filter _ (subset_univ _))
      (filter_subset_filter _ (subset_univ _)))
  have htotal (X : Finset (Q 4)) : (E X).card + (O X).card = X.card :=
    card_filter_add_card_filter_not (s := X) _
  have hbound := small_weight (hE S) (hE T) hO
    ((htotal S).trans_le (card_le_ten S (by rw [hline]; decide)))
    ((htotal T).trans_le (card_le_ten T (by rw [hplane])))
    hcap.1 hcap.2.1 hNu hNv hcap.2.2.2.1 hcap.2.2.2.2
    (card_pos.mpr ⟨u, hu⟩) (card_pos.mpr ⟨v, hv⟩) near_of_singleton near_of_singleton
  have hkerR' : shorten code (S \ M) = ⊥ := by
    change shorten code (S \ (S ∩ T)) = ⊥
    rw [Finset.sdiff_inter_self_left]
    exact hkerR
  have hkerB' : shorten code (T \ M) = ⊥ := by
    change shorten code (T \ (S ∩ T)) = ⊥
    rw [inter_comm S T, Finset.sdiff_inter_self_left]
    exact hkerB
  have hR' := supported_from_overlap hr hσ p M hpar hkerR'
  have hB' := supported_from_overlap hb hτ p M hpar hkerB'

  exact (Nat.add_le_add (chosen_bound hσ p U hR') (chosen_bound hτ p V' hB')).trans hbound

private theorem common_or_split : ∀ a b c : Bool,
    (a = b ∧ a = c) ∨ (a = b ∧ a ≠ c) ∨ (a = c ∧ a ≠ b) ∨ (b = c ∧ b ≠ a) := by
  decide +kernel

open Classical in
/-- With three mixed banks and full transverse coverage, a chosen occupancy of
129 requires a nonzero transverse codeword supported on one pure part. -/
theorem pure_circuit_of_three_mixed {R B : Finset (Q 9)} {b : Bool}
    (hr : ((hypercube 9).induce (R : Set (Q 9))).IsRegularOfDegree 3)
    (hb : ((hypercube 9).induce (B : Set (Q 9))).IsRegularOfDegree 3)
    (hR : IsBalanced R) (hB : IsBalanced B)
    (hsep : ∀ x ∈ R, ∀ y ∈ B, 2 ≤ hammingDist x y)
    (hmask : ∀ T ∈ minimumDisplacements R B b 2, ¬ T ⊆ univ.map free)
    (hcover : chosenSupport R b ∪ chosenSupport B b = univ)
    (hthree : (chosenSupport R b ∩ chosenSupport B b).card = 3)
    (hbig : 129 ≤ (R.filter fun x => parity x = b).card + (B.filter fun x => parity x = b).card) :
    shorten code (chosenSupport R b \ chosenSupport B b) ≠ ⊥ ∨
      shorten code (chosenSupport B b \ chosenSupport R b) ≠ ⊥ := by
  by_contra! hk
  let S := chosenSupport R b
  let T := chosenSupport B b
  let M := S ∩ T
  obtain ⟨p, q, r, hpq, hpr, hqr, hM⟩ := card_eq_three.mp hthree
  have hsame : ∀ m ∈ M, cubeParity m = cubeParity p := by
    rcases common_or_split (cubeParity p) (cubeParity q) (cubeParity r) with
      ⟨heq, heq'⟩ | ⟨heq, hne⟩ | ⟨heq, hne⟩ | ⟨heq, hne⟩
    · intro m hm
      simp only [show M = {p, q, r} from hM, mem_insert, mem_singleton] at hm
      rcases hm with rfl | rfl | rfl
      · rfl
      · exact heq.symm
      · exact heq'.symm
    · exact (no_three_mixed_split hr hb hR hB hsep hmask hcover
        hM hpq hpr hqr heq hne).elim
    · have hh : M = {p, r, q} := by
        ext w
        simp [show M = {p, q, r} from hM, or_comm]
      exact (no_three_mixed_split hr hb hR hB hsep hmask hcover
        hh hpr hpq hqr.symm heq hne).elim
    · have hh : M = {q, r, p} := by
        ext w
        simp [show M = {p, q, r} from hM, or_comm, or_left_comm]
      exact (no_three_mixed_split hr hb hR hB hsep hmask hcover
        hh hqr hpq.symm hpr.symm heq hne).elim
  have hp : p ∈ M := by simp [M, S, T, hM]
  have hdimR := finrank_of_injective_overlap S M
    (by simpa [M, Finset.sdiff_inter_self_left] using hk.1)
  have hdimB := finrank_of_injective_overlap T M
    (by simpa [M, inter_comm S T, Finset.sdiff_inter_self_left] using hk.2)
  have hdist (s : Q 4) (u v : Q 5) (hu : lift u s ∈ bank R transverse b s)
      (hv : lift v s ∈ bank B transverse b s) : hammingDist u v = 4 :=
    cross_dist hsep hmask hu hv
  rcases (mixed_restrictions b hr hb hR hB hcover hthree).2 with ⟨hA, hB'⟩ | ⟨hA, hB'⟩
  · have hh := occupancy_of_line hr hb hR hB hp hsame (hdimR.trans hA) (hdimB.trans hB')
      hk.1 hk.2 hdist
    omega
  · have hp' : p ∈ T ∩ S := mem_inter.mpr ⟨(mem_inter.mp hp).2, (mem_inter.mp hp).1⟩
    have hsame' (m : Q 4) (hm : m ∈ T ∩ S) : cubeParity m = cubeParity p :=
      hsame m (mem_inter.mpr ⟨(mem_inter.mp hm).2, (mem_inter.mp hm).1⟩)
    have hh := occupancy_of_line hb hr hB hR hp' hsame'
      (hdimB.trans hB') (hdimR.trans hA) hk.2 hk.1
      (fun s u v hu hv => (hammingDist_comm u v).trans (hdist s v u hv hu))
    omega

#print axioms pure_circuit_of_three_mixed

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ThreeMixedPureCircuit
