/- GID: D5/S3/Combinatorics/Parking/StirlingPrefixSaturation
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Parking/StirlingPrefixSaturation
   mirror-E: none(waiver:exact-displacement-fibre)
   anchors: []
   utility: none
   digest: Exact literal parking prefix saturation and forced chronological suffix. -/
import D5.S3.Combinatorics.Parking.StirlingOrbitSeed
import Mathlib.Data.Finset.Card

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Parking.StirlingPrefixSaturation

open D5.S3.Combinatorics.StirlingLuckyDisplacementSpectrum
open D5.S3.Combinatorics.Parking.StirlingOrbitSeed

/-- Every fresh parking result avoids its initial occupied set. -/
private theorem parkAux_avoids (w occ : List ℕ) :
    ∀ s ∈ parkAux w occ, s ∉ occ := by
  induction w generalizing occ with
  | nil => simp [parkAux]
  | cons p ps ih =>
    intro s hs
    simp only [parkAux, List.mem_cons] at hs
    rcases hs with rfl | hs
    · exact (firstFree_least occ p).2.1
    · have h := ih (firstFree occ p :: occ) s hs
      intro ho
      exact h (by simp [ho])

private theorem parkAux_nodup (w occ : List ℕ) :
    (parkAux w occ).Nodup := by
  induction w generalizing occ with
  | nil => simp [parkAux]
  | cons p ps ih =>
    simp only [parkAux, List.nodup_cons]
    refine ⟨?_, ih _⟩
    intro hs
    exact parkAux_avoids ps (firstFree occ p :: occ) _ hs (by simp)

private theorem parkAux_length (w occ : List ℕ) :
    (parkAux w occ).length = w.length := by
  induction w generalizing occ with
  | nil => rfl
  | cons p ps ih => simp [parkAux, ih]

private theorem parkAux_le_of_small_dis (n : ℕ) (w occ : List ℕ)
    (hb : ∀ p ∈ w, 1 ≤ p ∧ p ≤ n)
    (hd : ∀ d ∈ disAux w occ, d ≤ 1) :
    ∀ s ∈ parkAux w occ, 1 ≤ s ∧ s ≤ n+1 := by
  induction w generalizing occ with
  | nil => simp [parkAux]
  | cons p ps ih =>
    intro s hs
    have hp := hb p (by simp)
    obtain ⟨hle, _, _⟩ := firstFree_least occ p
    simp only [parkAux,List.mem_cons] at hs
    rcases hs with rfl | hs
    · have hdelta := hd (firstFree occ p-p) (by simp [disAux])
      omega
    · apply ih (firstFree occ p :: occ)
      · intro q hq
        exact hb q (by simp [hq])
      · intro d h
        exact hd d (by simp [disAux,h])
      · exact hs

/-- A prefix of n+1 cars with preferences in 1..n and displacement at most one
occupies exactly the entire interval 1..n+1. -/
theorem saturated_prefix (n : ℕ) (w : List ℕ)
    (hLen : w.length = n+1)
    (hb : ∀ p ∈ w, 1 ≤ p ∧ p ≤ n)
    (hd : ∀ d ∈ dis w, d ≤ 1) (s : ℕ) :
    s ∈ spots w ↔ 1 ≤ s ∧ s ≤ n+1 := by
  have hd' : ∀ d ∈ disAux w [], d ≤ 1 := by
    simpa [disAux_empty] using hd
  have hr := parkAux_le_of_small_dis n w [] hb hd'
  let R : Finset ℕ := (Finset.range (n+1)).image Nat.succ
  have hR (x : ℕ) : x ∈ R ↔ 1 ≤ x ∧ x ≤ n+1 := by
    change x ∈ (Finset.range (n+1)).image Nat.succ ↔ _
    simp only [Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨k,hk,rfl⟩
      omega
    · intro hx
      refine ⟨x-1, ?_, ?_⟩ <;> omega
  have hRcard : R.card = n+1 := by
    dsimp [R]
    rw [Finset.card_image_of_injective _ Nat.succ_injective, Finset.card_range]
  have hsub : (spots w).toFinset ⊆ R := by
    intro x hx
    apply (hR x).mpr
    exact hr x (by simpa [spots] using hx)
  have hcard : (spots w).toFinset.card = n+1 := by
    change (parkAux w []).toFinset.card = n+1
    rw [List.toFinset_card_of_nodup (parkAux_nodup w []), parkAux_length]
    exact hLen
  have heq : (spots w).toFinset = R :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  rw [← hR s, ← heq]
  simp

/-- Occupancy immediately before a suffix, obtained from actual parking. -/
def after (w occ : List ℕ) : List ℕ :=
  match w with
  | [] => occ
  | p :: ps => after ps (firstFree occ p :: occ)

private theorem after_mem (w occ : List ℕ) (s : ℕ) :
    s ∈ after w occ ↔ s ∈ occ ∨ s ∈ parkAux w occ := by
  induction w generalizing occ with
  | nil => simp [after,parkAux]
  | cons p ps ih =>
    simp only [after,parkAux,ih,List.mem_cons]
    tauto

private theorem parkAux_append (u v occ : List ℕ) :
    parkAux (u ++ v) occ = parkAux u occ ++ parkAux v (after u occ) := by
  induction u generalizing occ with
  | nil => rfl
  | cons p ps ih => simp [parkAux,after,ih]

/-- Once the entire initial interval is filled, every following bounded preference
takes the next consecutive vacant spot. -/
theorem parkAux_filled (w occ : List ℕ) (m : ℕ)
    (ho : ∀ s, s ∈ occ ↔ 1 ≤ s ∧ s ≤ m)
    (hb : ∀ p ∈ w, 1 ≤ p ∧ p ≤ m+1) :
    parkAux w occ = List.range' (m+1) w.length := by
  induction w generalizing occ m with
  | nil => rfl
  | cons p ps ih =>
    have hp := hb p (by simp)
    obtain ⟨hlo,hfree,hskip⟩ := firstFree_least occ p
    have hfirst : firstFree occ p = m+1 := by
      apply le_antisymm
      · by_contra! h
        have hm := hskip (m+1) hp.2 h
        have := (ho _).mp hm
        omega
      · by_contra! h
        apply hfree
        exact (ho _).mpr (by omega)
    have hnew : ∀ s, s ∈ (m+1)::occ ↔ 1 ≤ s ∧ s ≤ m+1 := by
      intro s
      rw [List.mem_cons, ho]
      omega
    have htail : ∀ q ∈ ps, 1 ≤ q ∧ q ≤ (m+1)+1 := by
      intro q hq
      have := hb q (by simp [hq])
      omega
    simp only [parkAux, hfirst,List.length_cons]
    rw [ih _ _ hnew htail]
    rfl

/-- Actual suffix landing vector when the first n+1 displacements are at most one.
This is the all-order mathematical inverse mechanism, not a detached scalar identity. -/
theorem saturated_suffix (n : ℕ) (u v : List ℕ)
    (hLen : u.length = n+1)
    (hu : ∀ p ∈ u, 1 ≤ p ∧ p ≤ n)
    (hv : ∀ p ∈ v, 1 ≤ p ∧ p ≤ n)
    (hd : ∀ d ∈ dis u, d ≤ 1) :
    spots (u++v) = spots u ++ List.range' (n+2) v.length := by
  have hocc : ∀ s, s ∈ after u [] ↔ 1 ≤ s ∧ s ≤ n+1 := by
    intro s
    rw [after_mem]
    simpa [spots] using saturated_prefix n u hLen hu hd s
  have hb : ∀ p ∈ v, 1 ≤ p ∧ p ≤ (n+1)+1 := by
    intro p hp
    have := hv p hp
    omega
  change parkAux (u++v) [] = _
  rw [parkAux_append,parkAux_filled v (after u []) (n+1) hocc hb]
  rfl

private theorem disAux_append (u v occ : List ℕ) :
    disAux (u++v) occ = disAux u occ ++ disAux v (after u occ) := by
  induction u generalizing occ with
  | nil => rfl
  | cons p ps ih => simp [disAux,after,ih]

private theorem disAux_length (w occ : List ℕ) :
    (disAux w occ).length = w.length := by
  induction w generalizing occ with
  | nil => rfl
  | cons p ps ih => simp [disAux,ih]

private theorem recover_preferences (w occ : List ℕ) :
    List.zipWith (fun s d => s-d) (parkAux w occ) (disAux w occ) = w := by
  induction w generalizing occ with
  | nil => rfl
  | cons p ps ih =>
    have h := (firstFree_least occ p).1
    simp [parkAux,disAux,ih,Nat.sub_sub_self h]

private theorem drop_append_length (a b : List ℕ) : (a++b).drop a.length = b := by
  induction a with
  | nil => rfl
  | cons p ps ih => simp

/-- Saturation makes the unread suffix uniquely recoverable from the literal
displacement vector, because every remaining parking spot is forced. -/
theorem saturated_suffix_inverse (n : ℕ) (u v : List ℕ)
    (hLen : u.length = n+1)
    (hu : ∀ p ∈ u, 1 ≤ p ∧ p ≤ n)
    (hv : ∀ p ∈ v, 1 ≤ p ∧ p ≤ n)
    (hd : ∀ d ∈ dis u, d ≤ 1) :
    v = List.zipWith (fun s d => s-d) (List.range' (n+2) v.length)
      ((dis (u++v)).drop u.length) := by
  have hocc : ∀ s, s ∈ after u [] ↔ 1 ≤ s ∧ s ≤ n+1 := by
    intro s
    rw [after_mem]
    simpa [spots] using saturated_prefix n u hLen hu hd s
  have hb : ∀ p ∈ v, 1 ≤ p ∧ p ≤ (n+1)+1 := by
    intro p hp
    have := hv p hp
    omega
  have hdrop : (dis (u++v)).drop u.length = disAux v (after u []) := by
    rw [← disAux_empty,disAux_append,← disAux_length u []]
    exact drop_append_length _ _
  rw [hdrop]
  rw [← parkAux_filled v (after u []) (n+1) hocc hb]
  exact (recover_preferences v _).symm

private theorem take_append_length (a b : List ℕ) : (a++b).take a.length = a := by
  induction a with
  | nil => rfl
  | cons p ps ih => simp [ih]

/-- The literal displacement of a prefix is the corresponding readout prefix. -/
theorem dis_prefix (u v : List ℕ) : dis u = (dis (u++v)).take u.length := by
  rw [← disAux_empty,← disAux_empty,disAux_append,← disAux_length u []]
  exact (take_append_length _ _).symm

/-- Equal literal displacement vectors with a saturated beginning force the entire
remaining preference suffix to be equal. -/
theorem saturated_equal_suffix (n : ℕ) (u v u' v' : List ℕ)
    (hLen : u.length = n+1) (hLen' : u'.length = n+1) (hTail : v.length = v'.length)
    (hu : ∀ p ∈ u, 1 ≤ p ∧ p ≤ n)
    (hv : ∀ p ∈ v, 1 ≤ p ∧ p ≤ n)
    (hu' : ∀ p ∈ u', 1 ≤ p ∧ p ≤ n)
    (hv' : ∀ p ∈ v', 1 ≤ p ∧ p ≤ n)
    (hd : ∀ d ∈ dis u, d ≤ 1)
    (he : dis (u++v) = dis (u'++v')) : v = v' := by
  have he' : dis u = dis u' := by rw [dis_prefix u v,dis_prefix u' v',he,hLen,hLen']
  have hd' : ∀ d ∈ dis u', d ≤ 1 := by rw [← he']; exact hd
  rw [saturated_suffix_inverse n u v hLen hu hv hd,
    saturated_suffix_inverse n u' v' hLen' hu' hv' hd', hTail, he, hLen, hLen']

end D5.S3.Combinatorics.Parking.StirlingPrefixSaturation
