/- GID: D5/S3/Combinatorics/Graph/Cactus/CycleGraft
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Cactus/CycleGraft
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: [mathlib/module/Mathlib.Data.Nat.Choose.Cast]
   utility: none
   digest: A closest-child cycle gap supplies strict slack for a smaller-chain graft. -/

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Set.Finite.Powerset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Strict cycle-block grafting

The gap estimate compares the connected-set coefficients before and after
requiring a second child site on the central cycle. In the block-chain recurrence,
the bridge terms are the only terms that can contribute different excesses at the
two ends. The marked-site expansion combines the gap estimate with this bound.

The graph application is the deepest-branching-cycle reduction in the
prescribed-length question of Dossou-Olory, Alghafri and Gnonlonfoun,
arXiv:2612.02504v1, §5.3(3). The statements here use the gap enumeration and
attachment counts as inputs to the strict comparison.

admission_basis: escape-witness. The parent-split short gaps and the bridge
contributions in the reversed chain determine the strict graft estimate.
-/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.Cactus.CycleGraft

private theorem two_mul_choose (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  rw [Nat.choose_two_right]
  have h : n * (n - 1) % 2 = 0 := by
    rw [Nat.mul_mod]
    by_cases hn : n % 2 = 0
    · simp [hn]
    · have hn' : (n - 1) % 2 = 0 := by omega
      simp [hn']
  omega

private theorem choose_int (n : ℕ) : 2 * (n.choose 2 : ℤ) = n * ((n : ℤ) - 1) := by
  cases n with
  | zero => simp
  | succ n =>
    have h := congrArg (fun a : ℕ => (a : ℤ)) (two_mul_choose (n + 1))
    push_cast at h
    simpa using h

private theorem gap_deficit_lt (k r s δ : ℕ) (gaps : List ℕ)
    (hk : k = r + s + gaps.sum)
    (hother : (∃ j, gaps = [j]) ∨
      (r ≤ δ ∧ ∃ j ∈ gaps, δ ≤ j)) :
    k * (2 * (r * s)) < (k + 1) *
      (1 + (r + s).choose 2 + (gaps.map (fun j => j.choose 2)).sum) := by
  let U : ℤ := ((gaps.map (fun j => j.choose 2)).sum : ℕ)
  let T : ℤ := 1 + ((r + s).choose 2 : ℤ) + U
  let D : ℤ := 2 * (r : ℤ) * s - T
  have hU0 : 0 ≤ U := Int.natCast_nonneg _
  have hT : 0 < T := by dsimp [T]; positivity
  have hchoose := choose_int (r + s)
  push_cast at hchoose
  have hD : 2 * D = 2 * r - 2 - ((s : ℤ) - r) * ((s : ℤ) - r - 1) - 2 * U := by
    dsimp [D, T]
    nlinarith
  have hdiscrete : 0 ≤ ((s : ℤ) - r) * ((s : ℤ) - r - 1) := by
    rcases le_or_gt ((s : ℤ) - r) 0 with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
    · exact mul_nonneg (by omega) (by omega)
  have hregular (hrδ : r ≤ δ) (hU : (δ : ℤ) - 1 ≤ U) : (k : ℤ) * D < T := by
    have hnonpos : D ≤ 0 := by omega
    exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (by positivity) hnonpos) hT
  have hstrict : (k : ℤ) * D < T := by
    rcases hother with ⟨j, rfl⟩ | ⟨hrδ, j, hj, hδj⟩
    · have hU : U = (j.choose 2 : ℤ) := by simp [U]
      have hk' : (k : ℤ) = r + (s : ℤ) + j := by simp at hk; omega
      have hbound : 2 * D ≤ (r : ℤ) + s - 2 - 2 * U := by
        dsimp [D, T]
        nlinarith [sq_nonneg ((r : ℤ) - s)]
      have hmul := mul_le_mul_of_nonneg_left hbound (show (0 : ℤ) ≤ k by positivity)
      have hsep :
          2 * T - (k : ℤ) * ((r : ℤ) + s - 2 - 2 * U) =
            2 + 2 * j + 2 * ((j : ℤ) + 1) * U + ((r : ℤ) + s) * ((j : ℤ) - 1)^2 := by
        rw [hk']
        have hchooseJ := choose_int j
        have hprod := congrArg (fun x : ℤ => ((r : ℤ) + s) * x) hchooseJ
        dsimp [T]
        nlinarith
      have hpos : 0 < 2 + 2 * (j : ℤ) + 2 * ((j : ℤ) + 1) * U +
          ((r : ℤ) + s) * ((j : ℤ) - 1)^2 := by
        rw [hU]
        positivity
      linarith
    · apply hregular hrδ
      have hle : j.choose 2 ≤ (gaps.map (fun j => j.choose 2)).sum :=
        List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hj)
      have hj' := choose_int j
      have hlow : (δ : ℤ) - 1 ≤ (j.choose 2 : ℤ) := by
        by_cases hsmall : j ≤ 1
        · omega
        · nlinarith [mul_nonneg (show 0 ≤ (j : ℤ) - 1 by omega)
            (show 0 ≤ (j : ℤ) - 2 by omega)]
      dsimp [U]
      omega
  have hint : (k : ℤ) * (2 * ((r : ℤ) * s)) < ((k : ℤ) + 1) * T := by
    dsimp [D] at hstrict
    linarith only [hstrict, show (k : ℤ) * (2 * (r : ℤ) * s - T) =
      (k : ℤ) * (2 * ((r : ℤ) * s)) - k * T by ring,
      show ((k : ℤ) + 1) * T = k * T + T by ring]
  dsimp [T, U] at hint
  exact_mod_cast hint

private theorem quarter_bound (k : ℕ) : k^2 ≤ 4 * (k^2 / 4) + 1 := by
  obtain ⟨a, ha | ha⟩ : ∃ a, k = 2 * a ∨ k = 2 * a + 1 := ⟨k/2, by omega⟩
  · have hx : k^2 = 4 * (a*a) := by rw [ha]; ring
    omega
  · have hx : k^2 = 4 * (a*a + a) + 1 := by rw [ha]; ring
    omega

private theorem ratio_bound (k : ℕ) (hk : 0 < k) :
    (k + 1) * k.choose 2 ≤ 2 * k * (k^2 / 4) := by
  have hq := two_mul_choose k
  have hfloor := quarter_bound k
  have hmul := Nat.mul_le_mul_left k hfloor
  have hl : 2 * ((k + 1) * k.choose 2) + k = k * k^2 := by
    calc
      _ = (k + 1) * (2 * k.choose 2) + k := by ring
      _ = (k + 1) * (k * (k - 1)) + k := by rw [hq]
      _ = k * k^2 := by
        obtain ⟨a, rfl⟩ : ∃ a, k = a + 1 := ⟨k - 1, by omega⟩
        simp only [Nat.add_sub_cancel]
        ring
  have hr : k * (4 * (k^2 / 4) + 1) = 2 * (2 * k * (k^2 / 4)) + k := by ring
  omega

private theorem gap_single_or_long (k r s δ : ℕ) (gaps : List ℕ)
    (hk2 : 2 ≤ k) (hk : k = r + s + gaps.sum)
    (hother : (∃ j, gaps = [j]) ∨ (r ≤ δ ∧ ∃ j ∈ gaps, δ ≤ j)) :
    k.choose 2 * (r * s) <
      (k^2 / 4) * (1 + (r + s).choose 2 + (gaps.map (fun j => j.choose 2)).sum) := by
  let T := 1 + (r + s).choose 2 + (gaps.map (fun j => j.choose 2)).sum
  have hkpos : 0 < k := by omega
  have hqpos : 0 < k.choose 2 := Nat.choose_pos (by omega)
  have hD : k * (2 * (r * s)) < (k + 1) * T :=
    gap_deficit_lt k r s δ gaps hk hother
  have hstrict := Nat.mul_lt_mul_of_pos_left hD hqpos
  have hratio := Nat.mul_le_mul_right T (ratio_bound k hkpos)
  have hleft : k.choose 2 * (k * (2 * (r * s))) = (2*k) * (k.choose 2 * (r*s)) := by ring
  have hmid : k.choose 2 * ((k + 1) * T) = ((k + 1) * k.choose 2) * T := by ring
  have hright : 2 * k * (k^2 / 4) * T = (2*k) * ((k^2/4) * T) := by ring
  rw [hleft, hmid] at hstrict
  rw [hright] at hratio
  exact lt_of_not_ge fun h => (not_lt_of_ge (Nat.mul_le_mul_left (2*k) h)) (hstrict.trans_le hratio)


private theorem quarter_parity (n : ℕ) : n^2 = 4 * (n^2 / 4) + n % 2 := by
  obtain ⟨a, ha | ha⟩ : ∃ a, n = 2 * a ∨ n = 2 * a + 1 := ⟨n/2, by omega⟩
  · have hx : n^2 = 4 * (a*a) := by rw [ha]; ring
    omega
  · have hx : n^2 = 4 * (a*a+a) + 1 := by rw [ha]; ring
    omega

private theorem gap_two_pieces (k r s p w : ℕ) (hk2 : 2 ≤ k)
    (hk : k = r + s + p + w) :
    k.choose 2 * (r*s) <
      (k^2/4) * (1 + (r+s).choose 2 + ([p,w].map (fun j => j.choose 2)).sum) := by
  let L : ℤ := (r : ℤ) + s
  let J : ℤ := (p : ℤ) + w
  let T : ℤ := 1 + ((r+s).choose 2 : ℤ) + (p.choose 2 : ℤ) + (w.choose 2 : ℤ)
  let C : ℤ := 2*T
  let U : ℤ := (p.choose 2 : ℤ) + (w.choose 2 : ℤ)
  have hK : (k : ℤ) = L + J := by dsimp [L,J]; exact_mod_cast hk.trans (by ring)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hC : C = L^2-L+2+2*U := by
    have hh := choose_int (r+s)
    push_cast at hh
    dsimp [C,T,L,U]
    linarith only [hh, show ((r : ℤ)+s)^2 = ((r : ℤ)+s)*((r : ℤ)+s) by ring]
  have hp : (p : ℤ) ≤ 2*(p.choose 2 : ℤ)+1 := by
    have hh := choose_int p
    nlinarith [sq_nonneg ((p : ℤ)-1)]
  have hw : (w : ℤ) ≤ 2*(w.choose 2 : ℤ)+1 := by
    have hh := choose_int w
    nlinarith [sq_nonneg ((w : ℤ)-1)]
  have hJU : J ≤ 2*U+2 := by dsimp [J,U]; linarith
  have hsq : 4*((r : ℤ)*s) ≤ L^2 := by
    dsimp [L]
    nlinarith [sq_nonneg ((r : ℤ)-s)]
  have hq := choose_int k
  have ht : (k : ℤ)^2 = 4 * (↑(k^2/4 : ℕ) : ℤ) + (↑(k%2) : ℤ) := by
    exact_mod_cast quarter_parity k
  have h2 : (2 : ℤ) ≤ k := by exact_mod_cast hk2
  have hgoal : (k.choose 2 : ℤ)*((r : ℤ)*s) < (↑(k^2/4 : ℕ) : ℤ)*T := by
    by_cases heven : k%2 = 0
    · have hm : (k : ℤ)*C - ((k : ℤ)-1)*L^2 > 0 := by
        have hidentity : (k : ℤ)*C - ((k : ℤ)-1)*L^2 =
            J^2 + (k : ℤ)*(2+2*U-J) := by rw [hC,hK]; ring
        rw [hidentity]
        by_cases hz : J = 0
        · rw [hz]
          exact add_pos_of_nonneg_of_pos (by norm_num) (mul_pos (by omega) (by omega))
        · have hpos : 0 < J^2 := by nlinarith [mul_pos (show 0 < J by omega) (show 0 < J by omega)]
          have hnon := mul_nonneg (show (0 : ℤ) ≤ k by omega)
            (show 0 ≤ 2+2*U-J by omega)
          linarith
      have hb := mul_le_mul_of_nonneg_left hsq (show 0 ≤ (k : ℤ)-1 by omega)
      have hmargin : ((k : ℤ)-1)*(4*((r : ℤ)*s)) < (k : ℤ)*C := by linarith
      have hmul := mul_lt_mul_of_pos_left hmargin (show (0 : ℤ) < k by omega)
      rw [heven] at ht
      norm_num at ht
      have hleft := congrArg (fun a : ℤ => a * (4*((r : ℤ)*s))) hq
      have hright := congrArg (fun a : ℤ => a*C) ht
      dsimp [C] at *
      nlinarith only [hmul,hleft,hright]
    · have hodd : k%2 = 1 := by omega
      rw [hodd] at ht
      norm_num at ht
      have hm : (k : ℤ)* (4*((r : ℤ)*s)) < ((k : ℤ)+1)*C := by
        by_cases hLodd : (r+s)%2 = 1
        · have hne : r ≠ s := by omega
          have hsharp : 4*((r : ℤ)*s) ≤ L^2-1 := by
            have hdelta : (r : ℤ)-s ≥ 1 ∨ (r : ℤ)-s ≤ -1 := by omega
            have hdeltaSq : 1 ≤ ((r : ℤ)-s)^2 := by
              rcases hdelta with hd | hd
              · nlinarith [mul_nonneg (show 0 ≤ (r : ℤ)-s-1 by omega)
                  (show 0 ≤ (r : ℤ)-s+1 by omega)]
              · nlinarith [mul_nonneg (show 0 ≤ (s : ℤ)-r-1 by omega)
                  (show 0 ≤ (s : ℤ)-r+1 by omega)]
            dsimp [L]
            nlinarith
          have hb := mul_le_mul_of_nonneg_left hsharp (show (0 : ℤ) ≤ k by omega)
          have hid : ((k : ℤ)+1)*C-(k : ℤ)*(L^2-1) =
              J^2+2*J+((k : ℤ)+1)*(2+2*U-J) := by rw [hC,hK]; ring
          have hpos : 0 < ((k : ℤ)+1)*C-(k : ℤ)*(L^2-1) := by
            rw [hid]
            by_cases hz : J = 0
            · rw [hz]
              have hn := mul_pos (show 0 < (k : ℤ)+1 by omega) (show 0 < 2+2*U-0 by omega)
              linarith
            · have hn := mul_nonneg (show 0 ≤ (k : ℤ)+1 by omega)
                (show 0 ≤ 2+2*U-J by omega)
              nlinarith
          linarith
        · have hJodd : (p+w)%2 = 1 := by omega
          have hstrong : J+1 ≤ 2+2*U := by dsimp [J] at *; omega
          have hid : ((k : ℤ)+1)*C-(k : ℤ)*L^2 =
              (J+1)^2+((k : ℤ)+1)*(2+2*U-J-1) := by rw [hC,hK]; ring
          have hpos : 0 < ((k : ℤ)+1)*C-(k : ℤ)*L^2 := by
            rw [hid]
            have hn := mul_nonneg (show 0 ≤ (k : ℤ)+1 by omega)
              (show 0 ≤ 2+2*U-J-1 by omega)
            nlinarith [sq_nonneg J]
          have hb := mul_le_mul_of_nonneg_left hsq (show (0 : ℤ) ≤ k by omega)
          linarith
      have hmul := mul_lt_mul_of_pos_left hm (show 0 < (k : ℤ)-1 by omega)
      have hleft := congrArg (fun a : ℤ => a * (4*((r : ℤ)*s))) hq
      have hright := congrArg (fun a : ℤ => a*C) ht
      dsimp [C] at *
      nlinarith only [hmul,hleft,hright]
  dsimp [T] at hgoal
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  have hn : k.choose 2 * (r*s) < (k^2/4) * (1 + (r+s).choose 2 + p.choose 2 + w.choose 2) := by
    exact_mod_cast hgoal
  simpa only [Nat.add_assoc] using hn

 /-- The strict gap estimate for complementary arcs, including degenerate arithmetic inputs. -/
theorem strict_cycle_gap (k r s δ : ℕ) (gaps : List ℕ)
    (hk2 : 2 ≤ k) (hk : k = r + s + gaps.sum)
    (hother : (∃ j, gaps = [j]) ∨
      (min r s ≤ δ ∧ ∃ j ∈ gaps, δ ≤ j) ∨
      (∃ p w, gaps = [p, w])) :
    k.choose 2 * (r*s) <
      (k^2/4) * (1 + (r+s).choose 2 + (gaps.map (fun j => j.choose 2)).sum) := by
  rcases hother with h | ⟨hd,h⟩ | ⟨p,w,rfl⟩
  · exact gap_single_or_long k r s δ gaps hk2 hk (Or.inl h)
  · by_cases horder : r ≤ s
    · exact gap_single_or_long k r s δ gaps hk2 hk (Or.inr ⟨by simpa [min_eq_left horder] using hd,h⟩)
    · have hle : s ≤ r := by omega
      simpa only [Nat.mul_comm s r, Nat.add_comm s r] using
        gap_single_or_long k s r δ gaps hk2 (by omega)
          (Or.inr ⟨by simpa [min_eq_right hle] using hd,h⟩)
  · exact gap_two_pieces k r s p w hk2 (by simp at hk; omega)

/-- Rooted excess of a two-terminal chain word. A cycle is `true` and a bridge is `false`.
Here `q` is the one-terminal cycle excess and `c + 1` is the two-terminal cycle count. -/
def chainExcess (q c : ℕ) : List Bool → ℕ
  | [] => 0
  | false :: rest => 1 + chainExcess q c rest
  | true :: rest => q + (c + 1) * chainExcess q c rest

private theorem chain_bridge_contribution (q c : ℕ) (A : List Bool) :
    ∃ E, A.count false ≤ E ∧ E ≤ (c + 1) ^ A.count true * A.count false ∧
      c * chainExcess q c A + q = q * (c + 1) ^ A.count true + c * E := by
  induction A with
  | nil => exact ⟨0, by simp [chainExcess]⟩
  | cons b rest ih =>
    obtain ⟨E, hlow, hupp, heq⟩ := ih
    let β := (c + 1) ^ rest.count true
    have hβ : 1 ≤ β := Nat.succ_le_of_lt (by dsimp [β]; positivity)
    change E ≤ β * rest.count false at hupp
    cases b
    · refine ⟨1 + E, ?_, ?_, ?_⟩
      · simp
        omega
      · simp
        change 1 + E ≤ β * (rest.count false + 1)
        rw [Nat.mul_add, Nat.mul_one]
        omega
      · simp [chainExcess]
        calc
          _ = (c * chainExcess q c rest + q) + c := by ring
          _ = _ := by rw [heq]; ring
    · refine ⟨(c + 1) * E, ?_, ?_, ?_⟩
      · simpa using hlow.trans (Nat.le_mul_of_pos_left E (by omega : 0 < c + 1))
      · simp [pow_succ]
        calc
          _ ≤ (c + 1) * (β * rest.count false) := Nat.mul_le_mul_left _ hupp
          _ = _ := by dsimp [β]; ring
      · simp [chainExcess, pow_succ]
        calc
          _ = (c + 1) * (c * chainExcess q c rest + q) := by ring
          _ = _ := by rw [heq]; ring

private theorem graft_count_lt {q c v x y z : ℕ} (A : List Bool)
    (hc : 0 < c) (hu : 0 < chainExcess q c A) (huv : chainExcess q c A ≤ v)
    (hcore : c * x < q * z) :
    (chainExcess q c A.reverse + (c + 1) ^ A.count true * v) * min x y <
      chainExcess q c A * x + v * y + chainExcess q c A * v * z := by
  let β := (c + 1) ^ A.count true
  let u := chainExcess q c A
  let R := chainExcess q c A.reverse
  let m := min x y
  change 0 < u at hu
  change u ≤ v at huv
  change (R + β * v) * m < u * x + v * y + u * v * z
  obtain ⟨EL, hELlow, _, hEL⟩ := chain_bridge_contribution q c A
  obtain ⟨ER, _, hERupp, hER⟩ := chain_bridge_contribution q c A.reverse
  simp only [List.count_reverse] at hERupp hER
  change c * u + q = q * β + c * EL at hEL
  change c * R + q = q * β + c * ER at hER
  have hmX : m ≤ x := min_le_left _ _
  have hmY : m ≤ y := min_le_right _ _
  have hv : 0 < v := lt_of_lt_of_le hu huv
  have hchain : q * β ≤ q + c * v := by
    have hmul := Nat.mul_le_mul_left c huv
    omega
  have hE : ER ≤ β * EL := hERupp.trans (Nat.mul_le_mul_left β hELlow)
  have hcost : q * ER ≤ (q + c * v) * EL := by
    calc
      _ ≤ q * (β * EL) := Nat.mul_le_mul_left _ hE
      _ = (q * β) * EL := by ring
      _ ≤ _ := Nat.mul_le_mul_right EL hchain
  have hR : R + EL = u + ER := by
    apply Nat.eq_of_mul_eq_mul_left hc
    simp only [Nat.mul_add]
    omega
  have hbalance : q * (R + β * v) ≤ q * (u + v) + c * u * v := by
    have hsum : q * (R + β * v) + (q + c * v) * EL =
        q * (u + v) + c * u * v + q * ER := by
      calc
        _ = q * (R + EL) + v * (q * β + c * EL) := by ring
        _ = q * (u + ER) + v * (c * u + q) := by rw [hR, ← hEL]
        _ = _ := by ring
    omega
  have hweighted : c * m < q * z := (Nat.mul_le_mul_left c hmX).trans_lt hcore
  have htotal : q * ((R + β * v) * m) < q * (u * x + v * y + u * v * z) := by
    calc
      _ = (q * (R + β * v)) * m := by ring
      _ ≤ (q * (u + v) + c * u * v) * m := Nat.mul_le_mul_right _ hbalance
      _ = (q * u) * m + (q * v) * m + (c * m) * (u * v) := by ring
      _ < (q * u) * x + (q * v) * y + (q * z) * (u * v) :=
        Nat.add_lt_add_of_le_of_lt
          (Nat.add_le_add (Nat.mul_le_mul_left _ hmX) (Nat.mul_le_mul_left _ hmY))
          (Nat.mul_lt_mul_of_pos_right hweighted (Nat.mul_pos hu hv))
      _ = _ := by ring
  exact lt_of_not_ge fun h => (not_lt_of_ge (Nat.mul_le_mul_left q h)) htotal

private theorem gap_remaining_positive (r s : ℕ) (gaps : List ℕ) :
    0 < 1 + (r+s).choose 2 + (gaps.map (fun j => j.choose 2)).sum - r*s := by
  have h := choose_int (r+s)
  have hr := choose_int r
  have hs := choose_int s
  push_cast at h
  have he : ((r+s).choose 2 : ℤ) = (r.choose 2 : ℤ) + s.choose 2 + (r : ℤ)*s := by
    nlinarith only [h, hr, hs]
  have hen : (r+s).choose 2 = r.choose 2 + s.choose 2 + r*s := by exact_mod_cast he
  omega

private theorem chain_zero (q : ℕ) (A : List Bool) :
    chainExcess q 0 A = q * A.count true + A.count false := by
  induction A with
  | nil => simp [chainExcess]
  | cons b A ih =>
    cases b <;> simp [chainExcess, ih, Nat.mul_add] <;> omega

private theorem graft_on_marks {ι : Type*} (marks : Finset ι) (weight : ι → ℕ)
    (k δ : ℕ) (r s : ι → ℕ) (gaps : ι → List ℕ)
    (A : List Bool) (v y : ℕ)
    (hweight : ∃ i ∈ marks, 0 < weight i)
    (hk : ∀ i ∈ marks, k = r i + s i + (gaps i).sum)
    (hother : ∀ i ∈ marks,
      (∃ j, gaps i = [j]) ∨
      (min (r i) (s i) ≤ δ ∧ ∃ j ∈ gaps i, δ ≤ j) ∨
      (∃ p w, gaps i = [p, w]))
    (hu : 0 < chainExcess (k.choose 2) (k.choose 2 - k^2/4) A)
    (huv : chainExcess (k.choose 2) (k.choose 2 - k^2/4) A ≤ v) :
    let q := k.choose 2
    let c := q - k^2/4
    let T i := 1 + (r i + s i).choose 2 + ((gaps i).map (fun j => j.choose 2)).sum
    let x := q + ∑ i ∈ marks, weight i * T i
    let z := q - δ * (k - δ) + ∑ i ∈ marks, weight i * (T i - r i * s i)
    let u := chainExcess q c A
    (chainExcess q c A.reverse + (c + 1) ^ A.count true * v) * min x y <
      u * x + v * y + u * v * z := by
  dsimp only
  let q := k.choose 2
  let t := k^2 / 4
  let c := q - t
  let T i := 1 + (r i + s i).choose 2 + ((gaps i).map (fun j => j.choose 2)).sum
  obtain ⟨i, hi, hpos⟩ := hweight
  by_cases hk3 : 3 ≤ k
  swap
  · have hsmall : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    have hc : c = 0 := by
      rcases hsmall with h | h | h <;> rw [show c = k.choose 2 - k^2/4 from rfl, h] <;> decide
    have hrev : chainExcess q c A.reverse = chainExcess q c A := by
      rw [hc, chain_zero, chain_zero]
      simp
    let x := q + ∑ i ∈ marks, weight i * T i
    let z := q - δ * (k - δ) + ∑ i ∈ marks, weight i * (T i - r i * s i)
    let u := chainExcess q c A
    have hz : 0 < z := by
      have hterm : 0 < weight i * (T i - r i * s i) :=
        Nat.mul_pos hpos (gap_remaining_positive (r i) (s i) (gaps i))
      have hle : weight i * (T i - r i * s i) ≤
          ∑ j ∈ marks, weight j * (T j - r j * s j) :=
        Finset.single_le_sum (f := fun j => weight j * (T j - r j * s j))
          (fun _ _ => Nat.zero_le _) hi
      dsimp [z]
      omega
    change (chainExcess q c A.reverse + (c+1)^A.count true * v) * min x y <
      u*x + v*y + u*v*z
    rw [hrev, show (c+1)^A.count true = 1 by simp [hc], Nat.one_mul, Nat.add_mul]
    apply Nat.lt_of_le_of_lt
      (Nat.add_le_add (Nat.mul_le_mul_left u (min_le_left x y))
        (Nat.mul_le_mul_left v (min_le_right x y)))
    exact Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.mul_pos hu (lt_of_lt_of_le hu huv)) hz)
  have hqt : t < q := by
    have hq2 := two_mul_choose k
    have hk' : k * (k - 1) = k^2 - k := by
      rw [Nat.mul_sub, Nat.mul_one, pow_two]
    have hlarge : 2 * k < k^2 :=
      (Nat.mul_lt_mul_of_pos_right (show 2 < k by omega) (show 0 < k by omega)).trans_eq (by ring)
    dsimp [t, q] at *
    omega
  have hconstant : c ≤ q - δ * (k - δ) := by
    have : δ * (k - δ) ≤ t := by
      by_cases hδ : δ ≤ k
      · have hz : (↑(k - δ) : ℤ) = (k : ℤ) - δ := by omega
        have hzz : (4 : ℤ) * ((δ : ℤ) * ↑(k - δ)) ≤ (k : ℤ)^2 := by
          rw [hz]
          nlinarith [sq_nonneg ((k : ℤ) - 2 * δ)]
        have hprod : 4 * (δ * (k - δ)) ≤ k^2 := by exact_mod_cast hzz
        dsimp [t]
        omega
      · simp [show k - δ = 0 by omega]
    exact Nat.sub_le_sub_left this q
  have hgap i (hi : i ∈ marks) : c * T i < q * (T i - r i * s i) := by
    have hstrict : q * (r i * s i) < t * T i :=
      strict_cycle_gap k (r i) (s i) δ (gaps i) (by omega) (hk i hi) (hother i hi)
    have heq : q * T i = c * T i + t * T i := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hqt.le]
    rw [Nat.mul_sub]
    omega
  have hsum : (∑ i ∈ marks, c * (weight i * T i)) <
      ∑ i ∈ marks, q * (weight i * (T i - r i * s i)) := by
    apply Finset.sum_lt_sum
    · intro i hi
      simpa only [Nat.mul_left_comm] using
        Nat.mul_le_mul_left (weight i) (hgap i hi).le
    · exact ⟨i, hi, by simpa only [Nat.mul_left_comm] using
        Nat.mul_lt_mul_of_pos_left (hgap i hi) hpos⟩
  have hcore : c * (q + ∑ i ∈ marks, weight i * T i) <
      q * (q - δ * (k - δ) + ∑ i ∈ marks, weight i * (T i - r i * s i)) := by
    have hbase : c * q ≤ q * (q - δ * (k - δ)) := by
      rw [Nat.mul_comm c q]
      exact Nat.mul_le_mul_left _ hconstant
    simpa only [Nat.mul_add, Finset.mul_sum] using Nat.add_lt_add_of_le_of_lt hbase hsum
  exact graft_count_lt A (Nat.sub_pos_of_lt hqt) hu huv hcore

/-- Positive-weight marks supply strict slack for the smaller-chain graft. -/
theorem strict_graft_of_marked_gaps {ι : Type*} (marks : Finset ι) (weight : ι → ℕ)
    (k δ : ℕ) (r s : ι → ℕ) (gaps : ι → List ℕ)
    (A : List Bool) (v y : ℕ)
    (hweight : ∃ i ∈ marks, 0 < weight i)
    (hk : ∀ i ∈ marks, 0 < weight i → k = r i + s i + (gaps i).sum)
    (hother : ∀ i ∈ marks, 0 < weight i →
      (∃ j, gaps i = [j]) ∨
      (min (r i) (s i) ≤ δ ∧ ∃ j ∈ gaps i, δ ≤ j) ∨
      (∃ p w, gaps i = [p, w]))
    (hu : 0 < chainExcess (k.choose 2) (k.choose 2 - k^2/4) A)
    (huv : chainExcess (k.choose 2) (k.choose 2 - k^2/4) A ≤ v) :
    let q := k.choose 2
    let c := q - k^2/4
    let T i := 1 + (r i + s i).choose 2 + ((gaps i).map (fun j => j.choose 2)).sum
    let x := q + ∑ i ∈ marks, weight i * T i
    let z := q - δ * (k - δ) + ∑ i ∈ marks, weight i * (T i - r i * s i)
    let u := chainExcess q c A
    (chainExcess q c A.reverse + (c + 1) ^ A.count true * v) * min x y <
      u * x + v * y + u * v * z := by
  classical
  let support := marks.filter (fun i => 0 < weight i)
  have hw : ∃ i ∈ support, 0 < weight i := by
    obtain ⟨i, hi, hp⟩ := hweight
    exact ⟨i, Finset.mem_filter.mpr ⟨hi,hp⟩, hp⟩
  have he (f : ι → ℕ) :
      (∑ i ∈ support, weight i * f i) = ∑ i ∈ marks, weight i * f i := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hi hn
    rw [show weight i = 0 by
      by_contra! hp
      exact hn (Finset.mem_filter.mpr ⟨hi,Nat.pos_of_ne_zero hp⟩), Nat.zero_mul]
  have hh := graft_on_marks support weight k δ r s gaps A v y hw
    (fun _ hi => hk _ (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2)
    (fun _ hi => hother _ (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2) hu huv
  dsimp only at hh ⊢
  rw [he, he] at hh
  exact hh

/-- Connected vertex sets containing `a` and lying in `U`. -/
abbrev RootedSets {V : Type*} (G : SimpleGraph V) (a : V) (U : Set V) :=
  {S : Set V // S ⊆ U ∧ a ∈ S ∧ (G.induce S).Connected}

private theorem connected_inter_at_cut {V : Type*} {G : SimpleGraph V} {a : V}
    {S L R : Set V} (hS : S ⊆ L ∪ R) (ha : a ∈ S) (haL : a ∈ L)
    (hcut : ∀ ⦃u v⦄, u ∈ L → v ∈ R → G.Adj u v → u = a ∨ v ∈ L)
    (hc : (G.induce S).Connected) : (G.induce (S ∩ L)).Connected := by
  classical
  let f (v : S) : ↥(S ∩ L) :=
    if hv : (v : V) ∈ L then ⟨v, v.property, hv⟩ else ⟨a, ha, haL⟩
  have hstep {u v : S} (h : (G.induce S).Adj u v) :
      (G.induce (S ∩ L)).Reachable (f u) (f v) := by
    by_cases hu : (u : V) ∈ L <;> by_cases hv : (v : V) ∈ L
    · have hh : (G.induce (S ∩ L)).Adj (f u) (f v) := by
        simpa [f, hu, hv] using h
      exact hh.reachable
    · have hu' : (u : V) = a :=
        (hcut hu ((hS v.property).resolve_left hv) h).resolve_right hv
      have he : f u = f v := by
        apply Subtype.ext
        simp [f, haL, hv, hu']
      exact he ▸ SimpleGraph.Reachable.rfl
    · have hv' : (v : V) = a :=
        (hcut hv ((hS u.property).resolve_left hu) (SimpleGraph.Adj.symm h)).resolve_right hu
      have he : f u = f v := by
        apply Subtype.ext
        simp [f, hu, haL, hv']
      exact he ▸ SimpleGraph.Reachable.rfl
    · simp [f, hu, hv]
  have hwalk {u v : S} (p : (G.induce S).Walk u v) :
      (G.induce (S ∩ L)).Reachable (f u) (f v) := by
    induction p with
    | nil => exact SimpleGraph.Reachable.rfl
    | cons h _ ih => exact (hstep h).trans ih
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).2
  refine ⟨⟨a, ha, haL⟩, fun w => ?_⟩
  obtain ⟨p⟩ := hc ⟨a, ha⟩ ⟨w, w.property.1⟩
  simpa [f, haL, w.property.2] using hwalk p

private theorem connected_union_at_root {V : Type*} {G : SimpleGraph V} {a : V}
    {S T : Set V} (haS : a ∈ S) (haT : a ∈ T)
    (hS : (G.induce S).Connected) (hT : (G.induce T).Connected) :
    (G.induce (S ∪ T)).Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).2
  refine ⟨⟨a, Or.inl haS⟩, fun w => ?_⟩
  rcases w.property with h | h
  · exact (hS ⟨a, haS⟩ ⟨w, h⟩).map
      (G.induceHomOfLE Set.subset_union_left).toHom
  · exact (hT ⟨a, haT⟩ ⟨w, h⟩).map
      (G.induceHomOfLE Set.subset_union_right).toHom

/-- A one-vertex separation gives a product count for the connected sets through
the common vertex. The bijection is restriction to the two sides, with inverse union. -/
theorem rooted_count_at_cut {V : Type*} (G : SimpleGraph V) (a : V) (L R : Set V)
    (haL : a ∈ L) (haR : a ∈ R)
    (hinter : ∀ ⦃u⦄, u ∈ L → u ∈ R → u = a)
    (hcut : ∀ ⦃u v⦄, u ∈ L → v ∈ R → G.Adj u v → u = a ∨ v = a) :
    Nat.card (RootedSets G a (L ∪ R)) = Nat.card (RootedSets G a L) * Nat.card (RootedSets G a R) := by
  have hleft {u v : V} (hu : u ∈ L) (hv : v ∈ R) (h : G.Adj u v) : u = a ∨ v ∈ L :=
    (hcut hu hv h).imp_right (fun he : v = a => he.symm ▸ haL)
  have hright {u v : V} (hu : u ∈ R) (hv : v ∈ L) (h : G.Adj u v) : u = a ∨ v ∈ R :=
    (hcut hv hu (SimpleGraph.Adj.symm h)).symm.imp_right (fun he : v = a => he.symm ▸ haR)
  rw [← Nat.card_prod]
  apply Nat.card_congr
  refine {
    toFun := fun S =>
      (⟨S.val ∩ L, Set.inter_subset_right, ⟨S.property.2.1, haL⟩,
        connected_inter_at_cut S.property.1 S.property.2.1 haL (fun _ _ hu hv h => hleft hu hv h) S.property.2.2⟩,
       ⟨S.val ∩ R, Set.inter_subset_right, ⟨S.property.2.1, haR⟩,
        connected_inter_at_cut
          (fun _ hx => (S.property.1 hx).symm) S.property.2.1 haR
          (fun _ _ hu hv h => hright hu hv h) S.property.2.2⟩)
    invFun := fun ST =>
      ⟨ST.1.val ∪ ST.2.val,
        fun _ h => h.imp (fun hs => ST.1.property.1 hs) (fun ht => ST.2.property.1 ht), Or.inl ST.1.property.2.1,
        connected_union_at_root ST.1.property.2.1 ST.2.property.2.1
          ST.1.property.2.2 ST.2.property.2.2⟩
    left_inv := ?_
    right_inv := ?_ }
  · intro S
    apply Subtype.ext
    exact Set.ext fun x => ⟨fun h => h.elim And.left And.left,
      fun h => (S.property.1 h).imp (And.intro h) (And.intro h)⟩
  · rintro ⟨S, T⟩
    apply Prod.ext <;> apply Subtype.ext
    · exact Set.ext fun x => ⟨fun ⟨h, hx⟩ => h.elim id fun ht =>
          (hinter hx (T.property.1 ht)).symm ▸ S.property.2.1,
        fun h => ⟨Or.inl h, S.property.1 h⟩⟩
    · exact Set.ext fun x => ⟨fun ⟨h, hx⟩ => h.elim (fun hs =>
          (hinter (S.property.1 hs) hx).symm ▸ T.property.2.1) id,
        fun h => ⟨Or.inr h, T.property.1 h⟩⟩


/-- Nonempty connected induced vertex sets lying in `U`. -/
abbrev ConnectedSets {V : Type*} (G : SimpleGraph V) (U : Set V) :=
  {S : Set V // S ⊆ U ∧ (G.induce S).Connected}

private theorem connected_sets_finite {V : Type*} {G : SimpleGraph V} {U : Set V}
    (hU : U.Finite) : Finite (ConnectedSets G U) :=
  (hU.finite_subsets.subset fun _ h => h.1).to_subtype

private theorem count_through_or_avoiding {V : Type*} (G : SimpleGraph V) (a : V) (U : Set V)
    (hU : U.Finite) :
    Nat.card (ConnectedSets G U) =
      Nat.card (RootedSets G a U) + Nat.card (ConnectedSets G (U \ {a})) := by
  classical
  let : Finite (RootedSets G a U) := (hU.finite_subsets.subset fun _ h => h.1).to_subtype
  let : Finite (ConnectedSets G (U \ {a})) := connected_sets_finite hU.sdiff
  rw [← Nat.card_sum]
  apply Nat.card_congr
  refine {
    toFun := fun S => if ha : a ∈ S.val then
      .inl ⟨S.val, S.property.1, ha, S.property.2⟩
      else .inr ⟨S.val, fun x hx => ⟨S.property.1 hx, fun h => ha (h ▸ hx)⟩, S.property.2⟩
    invFun := fun ST => ST.elim
      (fun S => ⟨S.val, S.property.1, S.property.2.2⟩)
      (fun T => ⟨T.val, fun _ h => (T.property.1 h).1, T.property.2⟩)
    left_inv := ?_
    right_inv := ?_ }
  · intro S
    dsimp
    split <;> rfl
  · intro ST
    cases ST with
    | inl S => simp [Sum.elim, S.property.2.1]
    | inr T =>
      have ha : a ∉ T.val := fun h => (T.property.1 h).2 rfl
      simp [Sum.elim, ha]

private theorem count_disjoint_sides {V : Type*} (G : SimpleGraph V) (L R : Set V)
    (hfinite : (L ∪ R).Finite) (hdisj : Disjoint L R) (hcut : ∀ ⦃u v⦄, u ∈ L → v ∈ R → ¬G.Adj u v) :
    Nat.card (ConnectedSets G (L ∪ R)) =
      Nat.card (ConnectedSets G L) + Nat.card (ConnectedSets G R) := by
  classical
  have hside (S : ConnectedSets G (L ∪ R)) : S.val ⊆ L ∨ S.val ⊆ R := by
    have hp {u v : S.val} (w : (G.induce S.val).Walk u v) :
        (u : V) ∈ L ↔ (v : V) ∈ L := by
      induction w with
      | nil => rfl
      | @cons u v w h _ ih =>
        refine Iff.trans ⟨?_, ?_⟩ ih
        · intro hu
          exact (S.property.1 v.property).resolve_right (fun hv => hcut hu hv h)
        · intro hv
          exact (S.property.1 u.property).resolve_right (fun hu =>
            hcut hv hu (SimpleGraph.Adj.symm h))
    obtain ⟨a⟩ := S.property.2.nonempty
    rcases S.property.1 a.property with ha | ha
    · exact Or.inl fun x hx => (S.property.2 a ⟨x, hx⟩).elim fun w => (hp w).mp ha
    · exact Or.inr fun x hx => (S.property.1 hx).resolve_left fun h =>
        (S.property.2 ⟨x, hx⟩ a).elim fun w => Set.disjoint_left.mp hdisj ((hp w).mp h) ha
  let : Finite (ConnectedSets G L) := connected_sets_finite (hfinite.subset Set.subset_union_left)
  let : Finite (ConnectedSets G R) := connected_sets_finite (hfinite.subset Set.subset_union_right)
  rw [← Nat.card_sum]
  apply Nat.card_congr
  refine {
    toFun := fun S => if h : S.val ⊆ L then .inl ⟨S.val, h, S.property.2⟩
      else .inr ⟨S.val, (hside S).resolve_left h, S.property.2⟩
    invFun := fun ST => ST.elim
      (fun S => ⟨S.val, fun _ h => Or.inl (S.property.1 h), S.property.2⟩)
      (fun T => ⟨T.val, fun _ h => Or.inr (T.property.1 h), T.property.2⟩)
    left_inv := ?_
    right_inv := ?_ }
  · intro S
    dsimp
    split <;> rfl
  · intro ST
    cases ST with
    | inl S => simp [Sum.elim, S.property.1]
    | inr T =>
      have hT : ¬ T.val ⊆ L := by
        intro h
        obtain ⟨a⟩ := T.property.2.nonempty
        exact Set.disjoint_left.mp hdisj (h a.property) (T.property.1 a.property)
      simp [Sum.elim, hT]

/-- The attachment formula counts nonempty connected induced vertex sets in a finite
union of two sides. Its three terms count sets on the root-avoiding sides and pairs
of sets through the root. -/
theorem connected_count_at_cut {V : Type*}
    (G : SimpleGraph V) (a : V) (L R : Set V) (hfinite : (L ∪ R).Finite)
    (haL : a ∈ L) (haR : a ∈ R)
    (hinter : ∀ ⦃u⦄, u ∈ L → u ∈ R → u = a)
    (hcut : ∀ ⦃u v⦄, u ∈ L → v ∈ R → G.Adj u v → u = a ∨ v = a) :
    Nat.card (ConnectedSets G (L ∪ R)) =
      Nat.card (RootedSets G a L) * Nat.card (RootedSets G a R) +
      (Nat.card (ConnectedSets G (L \ {a})) + Nat.card (ConnectedSets G (R \ {a}))) := by
  rw [count_through_or_avoiding G a (L ∪ R) hfinite, rooted_count_at_cut G a L R haL haR
    (fun _ hL hR => hinter hL hR) (fun _ _ hL hR h => hcut hL hR h)]
  rw [Set.union_sdiff_distrib]
  congr 1
  apply count_disjoint_sides
  · rw [← Set.union_sdiff_distrib]
    exact hfinite.sdiff
  · exact Set.disjoint_left.mpr fun _ hL hR => hL.2 (hinter hL.1 hR.1)
  · intro u v hu hv huv
    exact (hcut hu.1 hv.1 huv).elim hu.2 hv.2

end D5.S3.Combinatorics.Graph.Cactus.CycleGraft
