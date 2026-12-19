/- GID: D5/S3/Combinatorics/SpectralGraph/Blattner/BlattnerCubicColumnPairing
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/Blattner/BlattnerCubicColumnPairing
   mirror-E: none(waiver:consumed-proof)
   anchors: []
   utility: none
   digest: Cubic Column Pairing for dyadic signed-path continuants. -/

import D5.S3.Combinatorics.SpectralGraph.Blattner.BlattnerCubicMask
import D5.S3.Combinatorics.SpectralGraph.Blattner.BlattnerOrderedFold
import D5.S3.Combinatorics.SpectralGraph.Blattner.BlattnerCubicCoordinateRows

section

open Polynomial BlattnerContinuants

namespace BlattnerAffine.Cubic

def cubicColumnValue (L : ℕ) (a b : Bool) (i u : ℕ) : F :=
  maskBit (columnAMask a b i) u +
    (if i < u then maskBit (columnBMask a b i) (u - i - 1) else 0) +
    ind (L - u ≤ i) +
    (if u % 2 = 0 then ind (i < u / 2) + ind (L - u / 2 ≤ i) else 0)

theorem cubic_column_coeff (hmasks : CubicMaskReadout) (K e u : ℕ) (a b : Bool)
    (hK : 7 ≤ K) (he : e < halfSize K - 2) (hu : u < halfSize K)
    (hL : halfSize K % 4 = 0) :
    let L := halfSize K
    PowerSeries.coeff u (subst (flipColumn (L - 1) (labelMismatch (L - 1) a b true) e)) =
      cubicColumnValue L a b (e + 1) u := by
  dsimp only
  have hi : 1 ≤ e + 1 := by omega
  have hiL : e + 1 < halfSize K - 1 := by omega
  have h := column_coeff_series (halfSize K) (e + 1) u a b true hi hiL hu hL K
    (dyadicSize K (by omega))
  simpa only [Nat.add_sub_cancel, cubicColumnValue,
    (hmasks (halfSize K) (e + 1) u a b hi hiL hL).1,
    (hmasks (halfSize K) (e + 1) (u - (e + 1) - 1) a b hi hiL hL).2] using h

def pairingRows (K : ℕ) (a b : Bool) : List ℕ :=
  let L := halfSize K
  let H := L / 2
  let G := L / 4
  if b then
    (List.range (K - 4)).map (fun j => 2 ^ (j + 3)) ++
      [L - 4, H - 2, H + 2, G - 1, G + 1] ++
      (if a then [3 * G - 1, 3 * G + 1] else [])
  else
    (if a then [3, 5] else [1, 7]).flatMap fun d =>
      (List.range (K - 3)).map fun j => d * 2 ^ j

private theorem halfSize_eq_eight_mul (K : ℕ) (hK : 7 ≤ K) :
    halfSize K = 8 * 2 ^ (K - 4) := by
  rw [halfSize, show K - 1 = 3 + (K - 4) by omega, pow_add, show 2 ^ 3 = 8 by rfl]

theorem pairingRows_bounds (K : ℕ) (a b : Bool) (hK : 7 ≤ K) {u : ℕ}
    (hu : u ∈ pairingRows K a b) : 0 < u ∧ u < halfSize K - 2 := by
  let L := halfSize K
  have hL : L = 8 * 2 ^ (K - 4) := halfSize_eq_eight_mul K hK
  have hmin : 8 ≤ 2 ^ (K - 4) :=
    Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega : 3 ≤ K - 4)
  change 0 < u ∧ u < L - 2
  cases b
  · simp only [pairingRows, Bool.false_eq_true, ite_false, List.mem_flatMap] at hu
    obtain ⟨d, hd, hdu⟩ := hu
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hdu
    have hpow : 2 ^ j ≤ 2 ^ (K - 4) :=
      Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by
        have := List.mem_range.mp hj
        omega)
    have hpos := Nat.two_pow_pos j
    have hd' : d = 1 ∨ d = 3 ∨ d = 5 ∨ d = 7 := by
      cases a <;> simp at hd <;> omega
    rcases hd' with rfl | rfl | rfl | rfl <;> omega
  · simp only [pairingRows, ite_true, List.mem_append] at hu
    rcases hu with (hu | hu) | hu
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hu
      have hpow : 2 ^ j ≤ 2 ^ (K - 5) :=
        Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by
          have := List.mem_range.mp hj
          omega)
      have hscale : 2 ^ (K - 4) = 2 * 2 ^ (K - 5) := by
        rw [show K - 4 = 1 + (K - 5) by omega, pow_add, pow_one]
      have hpow' : 2 ^ (j + 3) = 8 * 2 ^ j := by
        rw [Nat.add_comm j 3, pow_add, show 2 ^ 3 = 8 by rfl]
      have hpos := Nat.two_pow_pos j
      omega
    · change u ∈ [L - 4, L / 2 - 2, L / 2 + 2, L / 4 - 1, L / 4 + 1] at hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl <;> omega
    · change u ∈ (if a then [3 * (L / 4) - 1, 3 * (L / 4) + 1] else []) at hu
      cases a
      · simp at hu
      · simp only [ite_true, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl <;> omega

/-- Vanishing after the dyadic sums telescope to the finite threshold test. -/
def CubicColumnPairing : Prop :=
  ∀ (K : ℕ) (a b : Bool), 7 ≤ K → ∀ i, 1 ≤ i → i < halfSize K - 1 →
    ((pairingRows K a b).map (cubicColumnValue (halfSize K) a b i)).sum = 0

/-- The boundary pair (J_v(i)) in equations (7)–(9). -/
def boundaryPair (L i v : ℕ) : F := ind (i < v) + ind (L - v ≤ i)

private theorem boundaryPair_reflect {L i v : ℕ} (hv : v ≤ L) :
    boundaryPair L i (L - v) = boundaryPair L i v := by
  have h : L - (L - v) = v := by omega
  unfold boundaryPair ind
  rw [h]
  by_cases h₁ : i < v <;> by_cases h₂ : i < L - v <;>
    simp [h₁, h₂, show L - v ≤ i ↔ ¬ i < L - v by omega,
      show v ≤ i ↔ ¬ i < v by omega, add_comm, add_self_binary]

private theorem boundaryPair_half {L i : ℕ} (hL : L % 2 = 0) :
    boundaryPair L i (L / 2) = 1 := by
  unfold boundaryPair ind
  rw [show L - L / 2 = L / 2 by omega]
  by_cases h : i < L / 2
  · simp [h, show ¬ L / 2 ≤ i by omega]
  · simp [h, show L / 2 ≤ i by omega]

private theorem maskBit_congr (mask : ℕ) {u v : ℕ} (h : u % 8 = v % 8) :
    maskBit mask u = maskBit mask v := by
  simp only [maskBit, h]

private theorem mask_index_congr {i i' : ℕ} (h : i % 8 = i' % 8) (a b : Bool) :
    columnAMask a b i = columnAMask a b i' ∧ columnBMask a b i = columnBMask a b i' := by
  simp only [columnAMask, columnBMask, h, and_self]

private theorem multiple_of_eight_masks :
    ∀ (a b : Bool) (j : Fin 8),
      maskBit (columnAMask a b j) 0 = 0 ∧
        maskBit (columnBMask a b j) (7 - j) = 1 := by
  decide +kernel

/-- Equation (7). The shifted mask is used only past its lower cutoff. -/
theorem cubicColumnValue_multiple_of_eight (L i u : ℕ) (a b : Bool) (hu : u % 8 = 0) :
    cubicColumnValue L a b i u = boundaryPair L i u + boundaryPair L i (u / 2) := by
  let j : Fin 8 := ⟨i % 8, Nat.mod_lt _ (by decide)⟩
  have hj : i % 8 = (j : ℕ) % 8 := by simp [j]
  obtain ⟨hA, hB⟩ := mask_index_congr hj a b
  obtain ⟨hzero, hone⟩ := multiple_of_eight_masks a b j
  have hA' := maskBit_congr (columnAMask a b i) (v := 0) hu
  have heven : u % 2 = 0 := by omega
  unfold cubicColumnValue boundaryPair
  rw [hA', hA, hzero]
  simp only [heven, ite_true, zero_add, ind]
  by_cases hi : i < u
  · have hshift : (u - i - 1) % 8 = (7 - (j : ℕ)) % 8 := by
      dsimp [j]
      omega
    rw [ite_eq_left hi, maskBit_congr _ hshift, hB, hone, ite_eq_left hi]
  · rw [ite_eq_right hi, ite_eq_right hi]

/-- A chain of degrees (8d,16d,ldots, d,2^{n+2}) retains its two endpoints. -/
theorem cubicColumnValue_dyadic_sum (L i d n : ℕ) (a b : Bool) :
    ((List.range n).map (fun j => cubicColumnValue L a b i (d * 2 ^ (j + 3)))).sum =
      boundaryPair L i (d * 2 ^ (n + 2)) + boundaryPair L i (4 * d) := by
  induction n with
  | zero =>
    simpa [mul_comm d 4] using (add_self_binary (boundaryPair L i (4 * d))).symm
  | succ n ih =>
    have hpow : 2 ^ (n + 3) = 2 ^ (n + 2) * 2 := by rw [pow_succ]
    have hmod : (d * 2 ^ (n + 3)) % 8 = 0 := by
      rw [pow_add, ← mul_assoc]
      exact Nat.mul_mod_left _ _
    have hhalf : d * 2 ^ (n + 3) / 2 = d * 2 ^ (n + 2) := by
      rw [hpow, ← mul_assoc, Nat.mul_div_cancel _ (by decide : 0 < 2)]
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    simp only [List.map_singleton, List.sum_singleton]
    rw [cubicColumnValue_multiple_of_eight L i _ a b hmod, hhalf]
    change (_ + _) + (_ + _) =
      boundaryPair L i (d * 2 ^ (n + 3)) + boundaryPair L i (4 * d)
    rw [show ∀ x y z : F, (x + y) + (z + x) = (x + x) + (z + y) by
      intro x y z
      ac_rfl, add_self_binary, zero_add]

private def extraRows (L : ℕ) (a : Bool) : List ℕ :=
  [L - 4, L / 2 - 2, L / 2 + 2, L / 4 - 1, L / 4 + 1] ++
    (if a then [3 * (L / 4) - 1, 3 * (L / 4) + 1] else [])

private def oddStencil (L i : ℕ) (a : Bool) (d : ℕ) : F :=
  boundaryPair L i (4 * d) + cubicColumnValue L a false i d +
    cubicColumnValue L a false i (2 * d) + cubicColumnValue L a false i (4 * d)

/-- The fixed sums in equations (8) and (9). -/
def cubicColumnStencil (L : ℕ) (a b : Bool) (i : ℕ) : F :=
  if b then
    1 + boundaryPair L i 4 + ((extraRows L a).map (cubicColumnValue L a true i)).sum
  else
    if a then oddStencil L i a 3 + oddStencil L i a 5
    else oddStencil L i a 1 + oddStencil L i a 7

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem cubicColumnStencil_certificate :
    ∀ (a b : Bool) (j : Fin 62), cubicColumnStencil 64 a b ((j : ℕ) + 1) = 0 := by
  decide +kernel

private theorem small_chain (K L i : ℕ) (a : Bool) (d : ℕ) (hK : 7 ≤ K) :
    ((List.range (K - 3)).map (fun j => cubicColumnValue L a false i (d * 2 ^ j))).sum =
      boundaryPair L i (d * 2 ^ (K - 4)) + oddStencil L i a d := by
  rw [show K - 3 = 3 + (K - 6) by omega, List.range_add, List.map_append, List.sum_append,
    List.map_map]
  have htail := cubicColumnValue_dyadic_sum L i d (K - 6) a false
  rw [show K - 6 + 2 = K - 4 by omega] at htail
  have hmap : (fun j => cubicColumnValue L a false i (d * 2 ^ j)) ∘ (3 + ·) =
      (fun j => cubicColumnValue L a false i (d * 2 ^ (j + 3))) := by
    funext j
    simp only [Function.comp_apply, Nat.add_comm 3 j]
  rw [hmap, htail]
  change (cubicColumnValue L a false i (d * 1) +
      (cubicColumnValue L a false i (d * 2) + (cubicColumnValue L a false i (d * 4) + 0))) +
      (_ + _) = _
  simp only [mul_one, add_zero, oddStencil, Nat.mul_comm d 2, Nat.mul_comm d 4]
  ac_rfl

theorem cubicColumnPairing_eq_stencil (K : ℕ) (a b : Bool) (i : ℕ) (hK : 7 ≤ K) :
    ((pairingRows K a b).map (cubicColumnValue (halfSize K) a b i)).sum =
      cubicColumnStencil (halfSize K) a b i := by
  let L := halfSize K
  let N := 2 ^ (K - 4)
  have hL : L = 8 * N := halfSize_eq_eight_mul K hK
  cases b
  · have cancel {d e : ℕ} (hde : d + e = 8) :
        boundaryPair L i (d * N) + boundaryPair L i (e * N) = 0 := by
      have h := congrArg (· * N) hde
      rw [add_mul, ← hL] at h
      have he : e * N = L - d * N := by omega
      have hd : d * N ≤ L := by omega
      rw [he, boundaryPair_reflect hd, add_self_binary]
    have combine (d e : ℕ) (hde : d + e = 8) :
        (boundaryPair L i (d * N) + oddStencil L i a d) +
          (boundaryPair L i (e * N) + oddStencil L i a e) =
        oddStencil L i a d + oddStencil L i a e := by
      rw [add_add_add_comm, cancel hde, zero_add]
    cases a <;>
      simp only [pairingRows, cubicColumnStencil, Bool.false_eq_true,
        ite_false, ite_true, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.map_append, List.sum_append, List.map_map, Function.comp_def] <;>
      rw [small_chain K L i _ _ hK, small_chain K L i _ _ hK] <;>
      exact combine _ _ (by decide)
  · simp only [pairingRows, ite_true, List.append_assoc]
    change (((List.range (K - 4)).map (fun j => 2 ^ (j + 3)) ++ extraRows L a).map
        (cubicColumnValue L a true i)).sum = 1 + boundaryPair L i 4 +
          ((extraRows L a).map (cubicColumnValue L a true i)).sum
    rw [List.map_append, List.sum_append, List.map_map]
    have htail := cubicColumnValue_dyadic_sum L i 1 (K - 4) a true
    simp only [one_mul, mul_one] at htail
    -- Keep the endpoint as (L/2) when evaluating its boundary pair.
    have hhalf : 2 ^ (K - 4 + 2) = L / 2 := by
      rw [pow_add]
      change N * 4 = L / 2
      omega
    rw [hhalf] at htail
    have hj := boundaryPair_half (L := L) (i := i) (by omega)
    simp only [Function.comp_def, htail, hj]

private structure SameThresholds (L i L' i' u u' : ℕ) : Prop where
  lower : i < u ↔ i' < u'
  upper : L - u ≤ i ↔ L' - u' ≤ i'

private theorem SameThresholds.boundaryPair_eq {L i L' i' v v' : ℕ}
    (h : SameThresholds L i L' i' v v') :
    boundaryPair L i v = boundaryPair L' i' v' := by
  simp only [boundaryPair, ind, h.lower, h.upper]

private theorem columnValue_congr (a b : Bool) {L i L' i' u u' : ℕ}
    (hi : i % 8 = i' % 8) (hu : u % 8 = u' % 8)
    (h : SameThresholds L i L' i' u u')
    (hHalf : u % 2 = 0 → SameThresholds L i L' i' (u / 2) (u' / 2)) :
    cubicColumnValue L a b i u = cubicColumnValue L' a b i' u' := by
  obtain ⟨hA, hB⟩ := mask_index_congr hi a b
  have hshift :
      (if i < u then maskBit (columnBMask a b i) (u - i - 1) else 0) =
        (if i' < u' then maskBit (columnBMask a b i') (u' - i' - 1) else 0) := by
    by_cases h₁ : i < u
    · have h₂ := h.lower.mp h₁
      rw [ite_eq_left h₁, ite_eq_left h₂, hB]
      exact maskBit_congr _ (by omega)
    · simp [h₁, h.lower.not.mp h₁]
  have heven : u % 2 = u' % 2 := by omega
  unfold cubicColumnValue
  rw [maskBit_congr _ hu, hA, hshift]
  simp only [ind, h.upper]
  by_cases he : u % 2 = 0
  · have hh := hHalf he
    simp only [he, ← heven, ite_true, hh.lower, hh.upper]
  · simp only [he, ← heven, ite_false]

private def endRepresentative (L i : ℕ) : ℕ :=
  if i < 28 then i else if L - 28 ≤ i then 64 - (L - i) else 28 + (i - 28) % 8

private theorem endRepresentative_spec {L i : ℕ} (hL : 64 ≤ L) (hmod : L % 8 = 0)
    (hi : 1 ≤ i) (hiL : i < L - 1) :
    let i' := endRepresentative L i
    1 ≤ i' ∧ i' < 63 ∧ i % 8 = i' % 8 ∧
      ∀ v ≤ 28, SameThresholds L i 64 i' v v := by
  unfold endRepresentative
  split
  · rename_i hlo
    exact ⟨by omega, by omega, rfl, fun v hv => ⟨Iff.rfl, by omega⟩⟩
  · rename_i hlo
    split
    · rename_i hhi
      exact ⟨by omega, by omega, by omega, fun v hv => ⟨by omega, by omega⟩⟩
    · rename_i hhi
      exact ⟨by omega, by omega, by omega, fun v hv => ⟨by omega, by omega⟩⟩

private theorem oddStencil_endRepresentative {L i i' : ℕ} (a : Bool) (d : ℕ)
    (hd : d ≤ 7) (hi : i % 8 = i' % 8)
    (hcut : ∀ v ≤ 28, SameThresholds L i 64 i' v v) :
    oddStencil L i a d = oddStencil 64 i' a d := by
  have hg (u : ℕ) (hu : u ≤ 28) :
      cubicColumnValue L a false i u = cubicColumnValue 64 a false i' u :=
    columnValue_congr a false hi rfl (hcut u hu) fun _ => hcut (u / 2) (by omega)
  simp only [oddStencil, (hcut (4 * d) (by omega)).boundaryPair_eq,
    hg d (by omega), hg (2 * d) (by omega), hg (4 * d) (by omega)]

private def cellRepresentative (G r : ℕ) : ℕ :=
  if r < 4 then r else if G - 4 ≤ r then 16 - (G - r) else 4 + (r - 4) % 8

private theorem cellRepresentative_spec {G r : ℕ} (hG : 16 ≤ G) (hmod : G % 8 = 0)
    (hr : r < G) :
    let r' := cellRepresentative G r
    r' < 16 ∧ r % 8 = r' % 8 ∧
      ∀ c : ℤ, -4 ≤ c → c ≤ 4 →
        ((r : ℤ) < c ↔ (r' : ℤ) < c) ∧ ((r : ℤ) < G + c ↔ (r' : ℤ) < 16 + c) := by
  unfold cellRepresentative
  split
  · exact ⟨by omega, rfl, fun c hc₁ hc₂ => ⟨Iff.rfl, by omega⟩⟩
  · split <;> exact ⟨by omega, by omega, fun c hc₁ hc₂ => ⟨by omega, by omega⟩⟩

/-- One representative preserves comparisons against every grid point with an offset of at most 4. -/
private theorem gridRepresentative_spec {G i : ℕ} (hG : 16 ≤ G) (hmod : G % 8 = 0)
    (hi : 1 ≤ i) (hiL : i < 4 * G - 1) :
    ∃ i', 1 ≤ i' ∧ i' < 63 ∧ i % 8 = i' % 8 ∧
      ∀ (d : ℕ) (c : ℤ), -4 ≤ c → c ≤ 4 →
        ((i : ℤ) < d * (G : ℤ) + c ↔ (i' : ℤ) < d * 16 + c) := by
  let q := i / G
  let r := i % G
  let r' := cellRepresentative G r
  let i' := 16 * q + r'
  have hq : q < 4 := by
    unfold q
    exact (Nat.div_lt_iff_lt_mul (by omega)).2 (by omega)
  have hr : r < G := Nat.mod_lt _ (by omega)
  have hsplit : i = q * G + r := by
    simpa [q, r, Nat.mul_comm] using (Nat.div_add_mod i G).symm
  have hsplitz : (i : ℤ) = (q : ℤ) * G + r := by exact_mod_cast hsplit
  have hsplitz' : (i' : ℤ) = (q : ℤ) * 16 + r' := by
    dsimp only [i']
    push_cast
    ring
  obtain ⟨hr', hrmod, hcell⟩ := cellRepresentative_spec hG hmod hr
  change r' < 16 at hr'
  change r % 8 = r' % 8 at hrmod
  refine ⟨i', ?_, ?_, ?_, ?_⟩
  · by_cases hq₀ : q = 0
    · have h₁ := (hcell 1 (by decide) (by decide)).1
      rw [hq₀, zero_mul, zero_add] at hsplit
      change 1 ≤ 16 * q + r'
      omega
    · change 1 ≤ 16 * q + r'
      omega
  · by_cases hq₃ : q = 3
    · have h₁ := (hcell (-1) (by decide) (by decide)).2
      rw [hq₃] at hsplit
      change 16 * q + r' < 63
      omega
    · change 16 * q + r' < 63
      omega
  · calc
      i % 8 = (q * G + r) % 8 := congrArg (· % 8) hsplit
      _ = r % 8 := by rw [Nat.add_mod, Nat.mul_mod, hmod]; simp
      _ = r' % 8 := hrmod
      _ = i' % 8 := by dsimp only [i']; omega
  · intro d c hc₁ hc₂
    obtain ⟨hleft, hright⟩ := hcell c hc₁ hc₂
    change ((r : ℤ) < c ↔ (r' : ℤ) < c) at hleft
    change ((r : ℤ) < G + c ↔ (r' : ℤ) < 16 + c) at hright
    rw [hsplitz, hsplitz']
    rcases lt_trichotomy d q with hd | hd | hd
    · have hsep : ((d : ℤ) + 1) * G ≤ (q : ℤ) * G :=
        mul_le_mul_of_nonneg_right (by omega) (by positivity)
      rw [add_mul, one_mul] at hsep
      omega
    · subst d
      omega
    · by_cases hnext : d = q + 1
      · subst d
        push_cast
        rw [add_mul, one_mul, add_mul, one_mul]
        omega
      · have hsep : ((q : ℤ) + 2) * G ≤ (d : ℤ) * G :=
          mul_le_mul_of_nonneg_right (by omega) (by positivity)
        rw [add_mul] at hsep
        omega

private theorem gridThresholds {G i i' : ℕ}
    (hcut : ∀ (d : ℕ) (c : ℤ), -4 ≤ c → c ≤ 4 →
      ((i : ℤ) < d * (G : ℤ) + c ↔ (i' : ℤ) < d * 16 + c))
    (d : ℕ) (hd : d ≤ 4) (c : ℤ) (hc₁ : -4 ≤ c) (hc₂ : c ≤ 4)
    {u u' : ℕ} (hu : (u : ℤ) = d * (G : ℤ) + c) (hu' : (u' : ℤ) = d * 16 + c) :
    SameThresholds (4 * G) i 64 i' u u' := by
  have hleft := hcut d c hc₁ hc₂
  rw [← hu, ← hu'] at hleft
  have hright := hcut (4 - d) (-c) (by omega) (by omega)
  have h₁ : ((4 - d : ℕ) : ℤ) * G + -c = 4 * G - (u : ℤ) := by
    rw [Nat.cast_sub hd, hu]
    push_cast
    ring
  have h₂ : ((4 - d : ℕ) : ℤ) * 16 + -c = 64 - (u' : ℤ) := by
    rw [Nat.cast_sub hd, hu']
    push_cast
    ring
  rw [h₁, h₂] at hright
  exact ⟨by omega, by omega⟩

private theorem gridStencil_eq {G i i' : ℕ} (a : Bool) (hG : 16 ≤ G) (hmod : G % 8 = 0)
    (hi : i % 8 = i' % 8)
    (hcut : ∀ (d : ℕ) (c : ℤ), -4 ≤ c → c ≤ 4 →
      ((i : ℤ) < d * (G : ℤ) + c ↔ (i' : ℤ) < d * 16 + c)) :
    cubicColumnStencil (4 * G) a true i = cubicColumnStencil 64 a true i' := by
  have grid := gridThresholds hcut
  have hb : SameThresholds (4 * G) i 64 i' 4 4 := grid 0 (by decide) 4 (by decide)
    (by decide) (by norm_num) (by norm_num)
  have g (u u' d : ℕ) (c : ℤ) (hd : d ≤ 4) (hc₁ : -4 ≤ c) (hc₂ : c ≤ 4)
      (hu : (u : ℤ) = d * (G : ℤ) + c) (hu' : (u' : ℤ) = d * 16 + c)
      (hm : u % 8 = u' % 8)
      (hh : u % 2 = 0 → SameThresholds (4 * G) i 64 i' (u / 2) (u' / 2)) :
      cubicColumnValue (4 * G) a true i u = cubicColumnValue 64 a true i' u' :=
    columnValue_congr a true hi hm (grid d hd c hc₁ hc₂ hu hu') hh
  have hL : (4 * G) / 2 = 2 * G := by omega
  have hQ : (4 * G) / 4 = G := by omega
  have g₁ := g (4 * G - 4) 60 4 (-4) (by decide) (by decide) (by decide)
    (by omega) (by norm_num) (by omega)
    (fun _ => grid 2 (by decide) (-2) (by decide) (by decide) (by omega) (by norm_num))
  have g₂ := g (2 * G - 2) 30 2 (-2) (by decide) (by decide) (by decide)
    (by omega) (by norm_num) (by omega)
    (fun _ => grid 1 (by decide) (-1) (by decide) (by decide) (by omega) (by norm_num))
  have g₃ := g (2 * G + 2) 34 2 2 (by decide) (by decide) (by decide)
    (by omega) (by norm_num) (by omega)
    (fun _ => grid 1 (by decide) 1 (by decide) (by decide) (by omega) (by norm_num))
  have g₄ := g (G - 1) 15 1 (-1) (by decide) (by decide) (by decide)
    (by omega) (by norm_num) (by omega) (by omega)
  have g₅ := g (G + 1) 17 1 1 (by decide) (by decide) (by decide)
    (by omega) (by norm_num) (by omega) (by omega)
  have g₆ := g (3 * G - 1) 47 3 (-1) (by decide) (by decide) (by decide)
    (by omega) (by norm_num) (by omega) (by omega)
  have g₇ := g (3 * G + 1) 49 3 1 (by decide) (by decide) (by decide)
    (by omega) (by norm_num) (by omega) (by omega)
  simp only [cubicColumnStencil, ite_true, extraRows, hL, hQ,
    show 64 - 4 = 60 by rfl, show 64 / 2 - 2 = 30 by rfl, show 64 / 2 + 2 = 34 by rfl,
    show 64 / 4 - 1 = 15 by rfl, show 64 / 4 + 1 = 17 by rfl,
    show 3 * (64 / 4) - 1 = 47 by rfl, show 3 * (64 / 4) + 1 = 49 by rfl,
    List.cons_append, List.nil_append, List.map_cons, List.sum_cons, hb.boundaryPair_eq,
    g₁, g₂, g₃, g₄, g₅]
  cases a <;> simp [g₆, g₇]

theorem cubicColumnStencil_eq_zero {L i : ℕ} (a b : Bool) (hL : 64 ≤ L)
    (hmod : L % 32 = 0) (hi : 1 ≤ i) (hiL : i < L - 1) :
    cubicColumnStencil L a b i = 0 := by
  have cert (i' : ℕ) (hi' : 1 ≤ i') (hiL' : i' < 63) :
      cubicColumnStencil 64 a b i' = 0 := by
    let j : Fin 62 := ⟨i' - 1, by omega⟩
    simpa only [j, show i' - 1 + 1 = i' by omega] using cubicColumnStencil_certificate a b j
  cases b
  · obtain ⟨hi', hiL', himod, hcut⟩ := endRepresentative_spec hL (by omega) hi hiL
    let i' := endRepresentative L i
    have hodd (d : ℕ) (hd : d ≤ 7) :
        oddStencil L i a d = oddStencil 64 i' a d :=
      oddStencil_endRepresentative a d hd himod hcut
    have hc := cert i' hi' hiL'
    cases a <;> simpa only [cubicColumnStencil, Bool.false_eq_true, ite_false, ite_true,
      hodd 1 (by decide), hodd 7 (by decide), hodd 3 (by decide), hodd 5 (by decide)] using hc
  · let G := L / 4
    have hLG : L = 4 * G := by dsimp [G]; omega
    have hG : 16 ≤ G := by omega
    have hm : G % 8 = 0 := by dsimp only [G]; omega
    obtain ⟨i', hi', hiL', himod, hcut⟩ := gridRepresentative_spec hG hm hi (by omega)
    rw [hLG, gridStencil_eq a hG hm himod hcut]
    exact cert i' hi' hiL'

/-- Every allowable column pairs to zero with the transformed cubic rows. -/
theorem cubic_column_pairing : CubicColumnPairing := by
  intro K a b hK i hi hiL
  rw [cubicColumnPairing_eq_stencil K a b i hK]
  have hL : halfSize K = 64 * 2 ^ (K - 7) := by
    rw [halfSize, show K - 1 = 6 + (K - 7) by omega, pow_add]
    rfl
  have hpos := Nat.two_pow_pos (K - 7)
  exact cubicColumnStencil_eq_zero a b (by omega) (by omega) hi hiL

/-- The pairing on the coefficients of the substituted flip column. -/
theorem transformed_flipColumn_pairing (K e : ℕ) (a b : Bool)
    (hK : 7 ≤ K) (he : e < halfSize K - 2) :
    let L := halfSize K
    ((pairingRows K a b).map (fun u =>
      PowerSeries.coeff u (subst (flipColumn (L - 1) (labelMismatch (L - 1) a b true) e)))).sum =
        0 := by
  dsimp only
  refine (congrArg List.sum (List.map_congr_left fun u hu => ?_)).trans
    (cubic_column_pairing K a b hK (e + 1) (by omega) (by omega))
  have hL : halfSize K % 4 = 0 := by rw [halfSize_eq_eight_mul K hK]; omega
  have hu' := (pairingRows_bounds K a b hK hu).2
  exact cubic_column_coeff cubic_mask_readout K e u a b hK he (by omega) hL

end BlattnerAffine.Cubic

end

section

open Polynomial BlattnerContinuants

namespace BlattnerAffine.Cubic

private theorem central_choose_cast (n : ℕ) (hn : 0 < n) :
    ((2*n).choose n : F) = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [show 2*(r+1)= (r+(r+1))+1 by omega, Nat.choose_succ_succ, Nat.cast_add,
    Nat.choose_symm_add, add_self_binary]

private theorem P_coeff (n d : ℕ) :
    PowerSeries.coeff d (P^n) = (n.choose d : F) := by
  have h : (↑((1+X : F[X])^n) : Series) = P^n := by simp [P]
  rw [← h, Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow]

/-- Inverse coefficient readout for x = t/(1+t)^2 in characteristic two. -/
theorem coeff_eq_scaled_subst_coeff (A : F[X]) (d : ℕ) :
    A.coeff d = PowerSeries.coeff d (P^(2*d) * subst A) := by
  induction A using Polynomial.induction_on' with
  | add Q R hQ hR =>
    simp only [coeff_add, map_add, mul_add, ← hQ, ← hR]
  | monomial j a =>
    simp only [← C_mul_X_pow_eq_monomial, coeff_C_mul, coeff_X_pow, map_mul, map_pow,
      subst_C, subst_X, mul_pow, ← pow_mul]
    rw [show P^(2*d)*(PowerSeries.C a*(T^j*V^(2*j))) =
      PowerSeries.C a * (T^j * (P^(2*d)*V^(2*j))) by ring,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    by_cases hd : j ≤ d
    · have hunit : P^(2*j) * V^(2*j) = 1 := by rw [← mul_pow, P_V, one_pow]
      have hex : 2*d = 2*(d-j) + 2*j := by omega
      rw [ite_eq_left hd, hex, pow_add, mul_assoc, hunit, mul_one, P_coeff]
      by_cases he : d = j
      · simp [he]
      · rw [central_choose_cast _ (by omega), ite_eq_right (by omega), mul_zero]
    · simp [hd, show d ≠ j by omega]

end BlattnerAffine.Cubic

end

section

namespace BlattnerAffine

/-- Row sets of the four cubic labels for K ≥ 6. -/
def cubicRows (K : ℕ) (a b : Bool) : Finset ℕ :=
  let L := halfSize K
  if b then
    ((List.range (K-3)).map (fun j => 2^(j+2)) ++
      [L/2+2, (if a then 3*(L/4) else L/4)+1] ++
      (List.range (K-4)).map (fun j => L-2^(j+3)+4)).toFinset
  else
    ((List.range (K-3)).map (fun j => 5*2^j) ++
      if a then [] else (List.range (K-3)).map (fun j => 7*2^j)).toFinset

theorem halfSize_at_least_thirty_two (K : ℕ) (hK : 6 ≤ K) : 32 ≤ halfSize K :=
  Nat.pow_le_pow_right (show 0 < (2 : ℕ) by decide) (show 5 ≤ K-1 by omega)

theorem cubicRows_bounds (K : ℕ) (hK : 6 ≤ K) (a b : Bool) (d : ℕ)
    (hd : d ∈ cubicRows K a b) : 4 ≤ d ∧ d ≤ halfSize K - 1 := by
  let L := halfSize K
  have hL : 32 ≤ L := halfSize_at_least_thirty_two K hK
  have hsplit : L = 8 * 2^(K-4) := by
    change 2^(K-1)=8*2^(K-4)
    rw [show K-1=3+(K-4) by omega, pow_add]
    rfl
  have hbound (j : ℕ) (hj : j+2 ≤ K-2) : 2^(j+2) ≤ L/2 := by
    have hp : 2^(j+2) ≤ 2^(K-2) := Nat.pow_le_pow_right (show 0 < (2 : ℕ) by decide) hj
    have h : L = 2^(K-2)*2 := by
      change 2^(K-1)=_
      rw [show K-1=(K-2)+1 by omega, pow_succ]
    omega
  cases b
  · simp only [cubicRows, Bool.false_eq_true, ite_false, List.mem_toFinset, List.mem_append] at hd
    rcases hd with hd | hd
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hd
      have hp : 2^j ≤ 2^(K-4) := Nat.pow_le_pow_right (show 0 < (2 : ℕ) by decide) (by
        have := List.mem_range.mp hj
        omega)
      have hpos : 0 < 2^j := Nat.two_pow_pos _
      change 4 ≤ 5*2^j ∧ 5*2^j ≤ L-1
      omega
    · cases a
      · simp only [Bool.false_eq_true, ite_false] at hd
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hd
        have hp : 2^j ≤ 2^(K-4) := Nat.pow_le_pow_right (show 0 < (2 : ℕ) by decide) (by
          have := List.mem_range.mp hj
          omega)
        have hpos : 0 < 2^j := Nat.two_pow_pos _
        change 4 ≤ 7*2^j ∧ 7*2^j ≤ L-1
        omega
      · simp at hd
  · simp only [cubicRows, ite_true, List.mem_toFinset, List.mem_append] at hd
    rcases hd with (hd | hd) | hd
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hd
      have hp := hbound j (by have := List.mem_range.mp hj; omega)
      have hlo : 4 ≤ 2^(j+2) := by
        change 2^2 ≤ 2^(j+2)
        exact Nat.pow_le_pow_right (by decide) (by omega)
      change 4 ≤ 2^(j+2) ∧ 2^(j+2) ≤ L-1
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      change 4 ≤ d ∧ d ≤ L-1
      change d=L/2+2 ∨ d=(if a then 3*(L/4) else L/4)+1 at hd
      rcases hd with rfl | rfl
      · omega
      · cases a <;> simp <;> omega
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hd
      have hp : 2^(j+3) ≤ L/2 := hbound (j+1) (by
        have := List.mem_range.mp hj
        omega)
      have hlo : 8 ≤ 2^(j+3) := by
        change 2^3 ≤ 2^(j+3)
        exact Nat.pow_le_pow_right (by decide) (by omega)
      change 4 ≤ L-2^(j+3)+4 ∧ L-2^(j+3)+4 ≤ L-1
      omega

end BlattnerAffine

end
