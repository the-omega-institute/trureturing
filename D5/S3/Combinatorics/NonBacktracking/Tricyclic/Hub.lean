/- GID: D5/S3/Combinatorics/NonBacktracking/Tricyclic/Hub
   generality: S
   mirror-B: D5/B/S3/Combinatorics/NonBacktracking/Tricyclic/Hub
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The hub is optimized by unit bridges and balanced integer cycle lengths. -/

import D5.S3.Combinatorics.NonBacktracking.Tricyclic.Nonhub

/-! The hub comparison transfers bridge length to its attached cycle and measures the
remaining loss by an integer quadratic with roots at adjacent lengths. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.NonBacktracking.Tricyclic

open scoped BigOperators

/-- The three cycles and their matched bridges, in the edge order of core 12. -/
def hubLengths (a b c p q r : ℕ) : Edge hub → ℕ := ![a, p, q, r, b, c]

def hubPolynomial (a b c p q r : ℚ) : ℚ :=
  5 * (a ^ 2 + b ^ 2 + c ^ 2) + 40 / 3 * (a*b + a*c + b*c) +
    2 * (p ^ 2 + q ^ 2 + r ^ 2) + 16 / 3 * (p*q + p*r + q*r) +
    8 * (a*p + b*q + c*r) + 28 / 3 * (a*q + a*r + b*p + b*r + c*p + c*q)

private def hubEntry (i j : Fin 6) : ℚ :=
  let cycle (e : Fin 6) := e.val = 0 ∨ 4 ≤ e.val
  let branch : Fin 6 → ℕ := ![0, 0, 1, 2, 1, 2]
  if i = j then if cycle i then 10 else 4
  else if cycle i ∧ cycle j then 40 / 3
  else if ¬ cycle i ∧ ¬ cycle j then 16 / 3
  else if branch i = branch j then 8 else 28 / 3

private theorem hub_entry (i j : Fin 6) : coefficient hub i j = hubEntry i j := by
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem hub_polynomial (a b c p q r : ℕ) :
    lengthValue hub (hubLengths a b c p q r) = hubPolynomial a b c p q r := by
  let v : Fin 6 → ℚ := ![a, p, q, r, b, c]
  have hv (i : Fin 6) : ((hubLengths a b c p q r i : ℕ) : ℚ) = v i := by
    fin_cases i <;> rfl
  change (∑ i : Fin 6, ∑ j : Fin 6, coefficient hub i j *
    ((hubLengths a b c p q r i : ℕ) : ℚ) *
    ((hubLengths a b c p q r j : ℕ) : ℚ)) / 2 = _
  simp_rw [hub_entry, hv]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [hubPolynomial, hubEntry, v, Fin.succ, Matrix.cons_val_zero,
    Matrix.cons_val_succ]
  ring

/-- Transferring length from any one bridge to its attached cycle preserves the edge count. -/
theorem hub_bridge_transfer (a b c p q r δ : ℚ) :
    hubPolynomial (a + δ) b c (p - δ) q r - hubPolynomial a b c p q r =
      δ * (2 * a + 4 * p - δ + 4 * (b + q + c + r)) := by
  unfold hubPolynomial
  ring

private theorem hub_shorten (a b c p q r : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r) :
    hubPolynomial a b c p q r ≤
      hubPolynomial (a + (p - 1) : ℕ) (b + (q - 1) : ℕ) (c + (r - 1) : ℕ) 1 1 1 ∧
    (hubPolynomial a b c p q r =
      hubPolynomial (a + (p - 1) : ℕ) (b + (q - 1) : ℕ) (c + (r - 1) : ℕ) 1 1 1 ↔
        p = 1 ∧ q = 1 ∧ r = 1) := by
  let u : ℚ := 2*a + 3*p + 1 + 4*(b+q+c+r)
  let v : ℚ := 2*b + 3*q + 1 + 4*(a+p+c+r)
  let w : ℚ := 2*c + 3*r + 1 + 4*(a+p+b+q)
  have hu : 0 < u := by dsimp [u]; positivity
  have hv : 0 < v := by dsimp [v]; positivity
  have hw : 0 < w := by dsimp [w]; positivity
  have hp' : 0 ≤ (p : ℚ) - 1 := sub_nonneg.mpr (by exact_mod_cast hp)
  have hq' : 0 ≤ (q : ℚ) - 1 := sub_nonneg.mpr (by exact_mod_cast hq)
  have hr' : 0 ≤ (r : ℚ) - 1 := sub_nonneg.mpr (by exact_mod_cast hr)
  have h₁ := mul_nonneg hp' hu.le
  have h₂ := mul_nonneg hq' hv.le
  have h₃ := mul_nonneg hr' hw.le
  have h :
      hubPolynomial (a + (p - 1) : ℕ) (b + (q - 1) : ℕ) (c + (r - 1) : ℕ) 1 1 1 -
          hubPolynomial a b c p q r =
        ((p : ℚ) - 1) * u + ((q : ℚ) - 1) * v + ((r : ℚ) - 1) * w := by
    push_cast [Nat.cast_sub hp, Nat.cast_sub hq, Nat.cast_sub hr]
    dsimp [hubPolynomial, u, v, w]
    ring
  refine ⟨by linarith, ?_⟩
  constructor
  · intro he
    have zero_of_zero {x y : ℚ} (hy : 0 < y) (hxy : x * y = 0) : x = 0 :=
      (mul_eq_zero.mp hxy).resolve_right hy.ne'
    have pz := zero_of_zero (x := (p : ℚ) - 1) hu (by linarith)
    have qz := zero_of_zero (x := (q : ℚ) - 1) hv (by linarith)
    have rz := zero_of_zero (x := (r : ℚ) - 1) hw (by linarith)
    exact ⟨by exact_mod_cast sub_eq_zero.mp pz, by exact_mod_cast sub_eq_zero.mp qz,
      by exact_mod_cast sub_eq_zero.mp rz⟩
  · rintro ⟨rfl, rfl, rfl⟩
    simp

/-- Every two of the three cycle lengths differ by at most one. -/
def Balanced (a b c : ℕ) : Prop :=
  a ≤ b + 1 ∧ b ≤ a + 1 ∧ a ≤ c + 1 ∧ c ≤ a + 1 ∧ b ≤ c + 1 ∧ c ≤ b + 1

private theorem balanced_iff (a b c : ℕ) :
    let d := (a + b + c) / 3
    Balanced a b c ↔ d ≤ a ∧ a ≤ d + 1 ∧ d ≤ b ∧ b ≤ d + 1 ∧ d ≤ c ∧ c ≤ d + 1 := by
  unfold Balanced
  dsimp
  omega

private theorem integer_slack (a d : ℕ) :
    let z : ℚ := (a : ℚ) - d
    0 ≤ z * (z - 1) ∧ (z * (z - 1) = 0 ↔ d ≤ a ∧ a ≤ d + 1) := by
  dsimp
  constructor
  · rcases le_or_gt a d with h | h
    · have h' : (a : ℚ) ≤ d := by exact_mod_cast h
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have h' : (d : ℚ) + 1 ≤ a := by exact_mod_cast h
      exact mul_nonneg (by linarith) (by linarith)
  · rw [mul_eq_zero]
    constructor
    · rintro (hz | hz)
      · have he : a = d := by exact_mod_cast sub_eq_zero.mp hz
        omega
      · have he : a = d + 1 := by exact_mod_cast (show (a : ℚ) = d + 1 by linarith)
        omega
    · intro h
      have he : a = d ∨ a = d + 1 := by omega
      rcases he with rfl | he
      · simp
      · right
        rw [he]
        push_cast
        ring

/-- Sharp numerator for total edge length `m` in the large-order range. -/
def hubMaximum (m : ℕ) : ℚ :=
  55 / 9 * (m : ℚ) ^ 2 - 10 * (m : ℚ) - 3 -
    (if (m - 3) % 3 = 0 then 0 else 10 / 9)

private theorem unit_hub_optimum (a b c : ℕ) :
    hubPolynomial a b c 1 1 1 ≤ hubMaximum (a+b+c+3) ∧
      (hubPolynomial a b c 1 1 1 = hubMaximum (a+b+c+3) ↔ Balanced a b c) := by
  set s : ℕ := a+b+c with hs
  set d : ℕ := s / 3 with hd
  set e : ℕ := s % 3 with he
  have hsd : s = 3*d+e := by omega
  have hrem : e < 3 := Nat.mod_lt _ (by decide)
  have hsum : (a : ℚ) + b + c = (s : ℚ) := by exact_mod_cast hs.symm
  have hsQ : (s : ℚ) = 3 * (d : ℚ) + e := by exact_mod_cast hsd
  let slack (t : ℕ) : ℚ := ((t : ℚ) - d) * ((t : ℚ) - d - 1)
  have hpoly :
      hubPolynomial a b c 1 1 1 =
        20 / 3 * ((a : ℚ) + b + c) ^ 2 -
          5 / 3 * ((a : ℚ) ^ 2 + (b : ℚ) ^ 2 + (c : ℚ) ^ 2) +
          80 / 3 * ((a : ℚ) + b + c) + 22 := by
    unfold hubPolynomial
    ring
  have hsquares :
      (a : ℚ) ^ 2 + (b : ℚ) ^ 2 + (c : ℚ) ^ 2 =
        slack a + slack b + slack c + (2 * (d : ℚ) + 1) * (s : ℚ) -
          3 * (d : ℚ) * ((d : ℚ) + 1) := by
    rw [← hsum]
    dsimp [slack]
    ring
  have hidentity :
      hubMaximum (a+b+c+3) - hubPolynomial a b c 1 1 1 =
        (5 / 3 : ℚ) * (slack a + slack b + slack c) := by
    rw [← hs, hubMaximum, Nat.add_sub_cancel, ← he, hpoly, hsquares, hsum]
    push_cast
    rw [hsQ]
    have hr : e = 0 ∨ e = 1 ∨ e = 2 := by omega
    rcases hr with h | h | h <;> rw [h] <;> norm_num <;> ring
  have h₁ := integer_slack a d
  have h₂ := integer_slack b d
  have h₃ := integer_slack c d
  change (0 ≤ slack a ∧ (slack a = 0 ↔ _)) at h₁
  change (0 ≤ slack b ∧ (slack b = 0 ↔ _)) at h₂
  change (0 ≤ slack c ∧ (slack c = 0 ↔ _)) at h₃
  have hnonneg : 0 ≤ slack a + slack b + slack c := by linarith [h₁.1, h₂.1, h₃.1]
  refine ⟨by linarith, ?_⟩
  have hbalanced := balanced_iff a b c
  change Balanced a b c ↔ d ≤ a ∧ a ≤ d+1 ∧ d ≤ b ∧ b ≤ d+1 ∧ d ≤ c ∧ c ≤ d+1
    at hbalanced
  rw [hbalanced]
  constructor
  · intro h
    exact ⟨(h₁.2.mp (by linarith [h₂.1, h₃.1])).1,
      (h₁.2.mp (by linarith [h₂.1, h₃.1])).2,
      (h₂.2.mp (by linarith [h₁.1, h₃.1])).1,
      (h₂.2.mp (by linarith [h₁.1, h₃.1])).2,
      (h₃.2.mp (by linarith [h₁.1, h₂.1])).1,
      (h₃.2.mp (by linarith [h₁.1, h₂.1])).2⟩
  · rintro ⟨ha, ha', hb, hb', hc, hc'⟩
    linarith [h₁.2.mpr ⟨ha, ha'⟩, h₂.2.mpr ⟨hb, hb'⟩, h₃.2.mpr ⟨hc, hc'⟩]

/-- Exact upper bound and equality criterion for the hub core. -/
theorem hub_optimum (a b c p q r : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r) :
    let m := a+b+c+p+q+r
    lengthValue hub (hubLengths a b c p q r) ≤ hubMaximum m ∧
      (lengthValue hub (hubLengths a b c p q r) = hubMaximum m ↔
        p = 1 ∧ q = 1 ∧ r = 1 ∧ Balanced a b c) := by
  dsimp only
  rw [hub_polynomial]
  have hsum : a+(p-1)+(b+(q-1))+(c+(r-1))+3 = a+b+c+p+q+r := by omega
  have ht := hub_shorten a b c p q r hp hq hr
  have hb := unit_hub_optimum (a+(p-1)) (b+(q-1)) (c+(r-1))
  rw [hsum] at hb
  refine ⟨ht.1.trans hb.1, ?_⟩
  constructor
  · intro he
    have hbridge := ht.2.mp (le_antisymm ht.1 (he ▸ hb.1))
    obtain ⟨rfl, rfl, rfl⟩ := hbridge
    simp only [Nat.sub_self, Nat.add_zero, true_and] at hb ⊢
    exact hb.2.mp he
  · rintro ⟨rfl, rfl, rfl, hbal⟩
    simpa using hb.2.mpr (by simpa using hbal)

/-- The total of the six hub edge lengths. -/
theorem hub_total (a b c p q r : ℕ) :
    total hub (hubLengths a b c p q r) = a+b+c+p+q+r := by
  change (∑ e : Fin 6, (![a, p, q, r, b, c] : Fin 6 → ℕ) e) = _
  simp [Fin.sum_univ_succ]
  omega

private theorem hubFloor_le_maximum (m : ℕ) : hubFloor m ≤ hubMaximum m := by
  unfold hubFloor hubMaximum
  split <;> linarith

/-- The large-order optimum over the fifteen rows with normalized integral lengths. -/
theorem large_optimum (c : Core) (x : Edge c → ℕ)
    (hx : ∀ e, base c e ≤ x e) (hm : 12 ≤ total c x) :
    lengthValue c x ≤ hubMaximum (total c x) ∧
      (lengthValue c x = hubMaximum (total c x) ↔
        c = hub ∧ ∃ a b d : ℕ, List.ofFn x = [a, 1, 1, 1, b, d] ∧ Balanced a b d) := by
  by_cases hc : c = hub
  · subst c
    let a := x (0 : Fin 6)
    let b := x (4 : Fin 6)
    let d := x (5 : Fin 6)
    let p := x (1 : Fin 6)
    let q := x (2 : Fin 6)
    let r := x (3 : Fin 6)
    have hp : 1 ≤ p := hx (1 : Fin 6)
    have hq : 1 ≤ q := hx (2 : Fin 6)
    have hr : 1 ≤ r := hx (3 : Fin 6)
    have hrepr : x = hubLengths a b d p q r := by
      funext e
      change Fin 6 at e
      fin_cases e <;> rfl
    have hm' : total hub x = a+b+d+p+q+r := by
      rw [hrepr, hub_total]
    obtain ⟨hle, heq⟩ := hub_optimum a b d p q r hp hq hr
    rw [← hrepr, ← hm'] at hle heq
    refine ⟨hle, ?_⟩
    rw [heq]
    simp only [true_and, eq_self]
    constructor
    · rintro ⟨hp', hq', hr', hbal⟩
      exact ⟨a, b, d, by rw [hrepr, hp', hq', hr']; rfl, hbal⟩
    · rintro ⟨a', b', d', hl, hbal⟩
      have hx' : x = hubLengths a' b' d' 1 1 1 :=
        List.ofFn_injective (by exact hl)
      have ha : a = a' := congrFun hx' (0 : Fin 6)
      have hb : b = b' := congrFun hx' (4 : Fin 6)
      have hd : d = d' := congrFun hx' (5 : Fin 6)
      exact ⟨congrFun hx' (1 : Fin 6), congrFun hx' (2 : Fin 6), congrFun hx' (3 : Fin 6), by rwa [ha, hb, hd]⟩
  · obtain ⟨hpos, hgap⟩ := nonhub_gap c hc x hx hm
    have hlt : lengthValue c x < hubFloor (total c x : ℚ) := by linarith
    have hlt' := hlt.trans_le (hubFloor_le_maximum (total c x))
    exact ⟨hlt'.le, by simp [hc, hlt'.ne]⟩

/-- The balanced triple with the larger lengths first. -/
def largeWitness (m : ℕ) : Edge hub → ℕ :=
  let s := m - 3
  let d := s / 3
  let e := s % 3
  hubLengths (d + if 0 < e then 1 else 0) (d + if 1 < e then 1 else 0) d 1 1 1

theorem largeWitness_spec (m : ℕ) (hm : 12 ≤ m) :
    (∀ e, base hub e ≤ largeWitness m e) ∧ total hub (largeWitness m) = m ∧
      lengthValue hub (largeWitness m) = hubMaximum m := by
  let s := m - 3
  let d := s / 3
  let e := s % 3
  let a := d + if 0 < e then 1 else 0
  let b := d + if 1 < e then 1 else 0
  have hd : 3 ≤ d := by dsimp [d, s]; omega
  have ha : d ≤ a ∧ a ≤ d + 1 := by dsimp [a]; split <;> omega
  have hb : d ≤ b ∧ b ≤ d + 1 := by dsimp [b]; split <;> omega
  have hbalance : Balanced a b d := by unfold Balanced; omega
  have hs : a+b+d+1+1+1 = m := by
    have he : e = 0 ∨ e = 1 ∨ e = 2 := by dsimp [e]; omega
    have hsum : m = 3*d+e+3 := by dsimp [d, e, s]; omega
    dsimp [a, b]
    rcases he with he | he | he <;> rw [he] <;> norm_num <;> omega
  have hw : largeWitness m = hubLengths a b d 1 1 1 := rfl
  rw [hw, hub_total, hs]
  refine ⟨?_, rfl, ?_⟩
  · intro i
    change Fin 6 at i
    fin_cases i
    · exact hd.trans ha.1
    · exact (show 1 ≤ 1 from le_rfl)
    · exact (show 1 ≤ 1 from le_rfl)
    · exact (show 1 ≤ 1 from le_rfl)
    · exact hd.trans hb.1
    · exact hd
  · have ht := hub_optimum a b d 1 1 1 (by decide) (by decide) (by decide)
    dsimp only at ht
    rw [hs] at ht
    exact ht.2.mpr ⟨rfl, rfl, rfl, hbalance⟩

end D5.S3.Combinatorics.NonBacktracking.Tricyclic
