/- GID: D5/S3/Combinatorics/Polycubes/BareChair
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Polycubes/BareChair
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The bare chair has an exact doubled-scale subdivision and a periodic lattice tiling. -/

module

public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Ring.Int.Defs

/-! The corner-deleted box subdivides by half-box ownership. The unit chair is a
complete set of representatives for a subgroup of the integer lattice. -/

public section

namespace BareChair

/-- Unit cell anchors in the side-`2s` box with the upper side-`s` corner removed. -/
@[expose] def cell (s : ℤ) (p : ℤ × ℤ × ℤ) : Prop :=
  (0 ≤ p.1 ∧ p.1 < 2 * s) ∧ (0 ≤ p.2.1 ∧ p.2.1 < 2 * s) ∧
  (0 ≤ p.2.2 ∧ p.2.2 < 2 * s) ∧
  ¬ (s ≤ p.1 ∧ s ≤ p.2.1 ∧ s ≤ p.2.2)

private def bits (r : ℤ) : ℤ × ℤ × ℤ := (r % 2, (r / 2) % 2, r / 4)

/-- Integer weight with coefficients 1, 2, and 4 in axis order. -/
@[expose] def weight (p : ℤ × ℤ × ℤ) : ℤ := p.1 + 2 * p.2.1 + 4 * p.2.2

private theorem weight_bits (r : ℤ) : weight (bits r) = r := by
  simp only [weight, bits]
  omega

private theorem bits_binary (r : ℤ) :
    (bits r).1 = 0 ∨ (bits r).1 = 1 := by
  change r % 2 = 0 ∨ r % 2 = 1
  omega

private theorem bits_binary_middle (r : ℤ) :
    (bits r).2.1 = 0 ∨ (bits r).2.1 = 1 := by
  change (r / 2) % 2 = 0 ∨ (r / 2) % 2 = 1
  omega

private theorem bits_binary_last {r : ℤ} (hr : 0 ≤ r ∧ r < 8) :
    (bits r).2.2 = 0 ∨ (bits r).2.2 = 1 := by
  change r / 4 = 0 ∨ r / 4 = 1
  omega

private theorem binary_weight_injective {p q : ℤ × ℤ × ℤ}
    (hp : (p.1 = 0 ∨ p.1 = 1) ∧ (p.2.1 = 0 ∨ p.2.1 = 1) ∧ (p.2.2 = 0 ∨ p.2.2 = 1))
    (hq : (q.1 = 0 ∨ q.1 = 1) ∧ (q.2.1 = 0 ∨ q.2.1 = 1) ∧ (q.2.2 = 0 ∨ q.2.2 = 1))
    (h : weight p = weight q) : p = q := by
  rcases hp with ⟨hx, hy, hz⟩
  rcases hq with ⟨hx', hy', hz'⟩
  unfold weight at h
  have hzEq : p.2.2 = q.2.2 := by omega
  have hyEq : p.2.1 = q.2.1 := by omega
  exact Prod.ext (by omega) (Prod.ext hyEq hzEq)

private def reflectAxis (s b u : ℤ) : ℤ :=
  if b = 0 then u else 4 * s - 1 - u

/-- Child 7 is translated to the center. Each other child uses its three index bits
to select axis reflections. -/
@[expose] def place (s : ℤ) (i : Fin 8) (u : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  if i.val = 7 then (s + u.1, s + u.2.1, s + u.2.2)
  else
    let k : ℤ := i.val
    let reflect := fun b x : ℤ => if b = 0 then x else 4 * s - 1 - x
    (reflect (k % 2) u.1, reflect ((k / 2) % 2) u.2.1, reflect (k / 4) u.2.2)

private theorem place_outer_formula {s : ℤ} {i : Fin 8} (hi : i.val ≠ 7)
    (u : ℤ × ℤ × ℤ) :
    place s i u =
      let b := bits (i.val : ℤ)
      (reflectAxis s b.1 u.1, reflectAxis s b.2.1 u.2.1, reflectAxis s b.2.2 u.2.2) := by
  simp only [place, ite_eq_right hi]
  rfl

private def half (s x : ℤ) : ℤ := if x < 2 * s then 0 else 1

private def mid (s x : ℤ) : Prop := s ≤ x ∧ x < 3 * s

private theorem half_bit (s x : ℤ) : half s x = 0 ∨ half s x = 1 := by
  unfold half
  split <;> simp

private theorem half_high (s x : ℤ) : half s x = 1 ↔ 2 * s ≤ x := by
  unfold half
  split <;> omega

private theorem reflect_back (s b u : ℤ) :
    reflectAxis s b (reflectAxis s b u) = u := by
  unfold reflectAxis
  split <;> omega

private theorem outer_axis {s b u : ℤ} (hb : b = 0 ∨ b = 1)
    (hu : 0 ≤ u ∧ u < 2 * s) :
    let x := reflectAxis s b u
    (0 ≤ x ∧ x < 4 * s) ∧ half s x = b ∧ (mid s x ↔ s ≤ u) := by
  rcases hb with rfl | rfl
  · change (0 ≤ reflectAxis s 0 u ∧ reflectAxis s 0 u < 4 * s) ∧
      half s (reflectAxis s 0 u) = 0 ∧ (mid s (reflectAxis s 0 u) ↔ s ≤ u)
    rw [show reflectAxis s 0 u = u from rfl]
    simp only [half, ite_eq_left hu.2, mid]
    exact ⟨by omega, trivial, by omega⟩
  · have hn : ¬ 4 * s - 1 - u < 2 * s := by omega
    change (0 ≤ reflectAxis s 1 u ∧ reflectAxis s 1 u < 4 * s) ∧
      half s (reflectAxis s 1 u) = 1 ∧ (mid s (reflectAxis s 1 u) ↔ s ≤ u)
    rw [show reflectAxis s 1 u = 4 * s - 1 - u from rfl]
    simp only [half, ite_eq_right hn, mid]
    exact ⟨by omega, trivial, by omega⟩

private theorem folded_axis {s x : ℤ} (hx : 0 ≤ x ∧ x < 4 * s) :
    (0 ≤ reflectAxis s (half s x) x ∧ reflectAxis s (half s x) x < 2 * s) ∧
    (s ≤ reflectAxis s (half s x) x ↔ mid s x) := by
  by_cases h : x < 2 * s
  · simp only [half, ite_eq_left h, mid]
    simp only [show reflectAxis s 0 x = x from rfl]
    omega
  · simp only [half, ite_eq_right h, mid]
    simp only [show reflectAxis s 1 x = 4 * s - 1 - x from rfl]
    omega

private def halves (s : ℤ) (p : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (half s p.1, half s p.2.1, half s p.2.2)

private def central (s : ℤ) (p : ℤ × ℤ × ℤ) : Prop :=
  mid s p.1 ∧ mid s p.2.1 ∧ mid s p.2.2

private instance (s : ℤ) (p : ℤ × ℤ × ℤ) : Decidable (central s p) := by
  unfold central mid
  infer_instance

private def unplace (s : ℤ) (p : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  if central s p then
    (p.1 - s, p.2.1 - s, p.2.2 - s)
  else
    (reflectAxis s (half s p.1) p.1, reflectAxis s (half s p.2.1) p.2.1,
      reflectAxis s (half s p.2.2) p.2.2)

private theorem placed_center {s : ℤ} {u : ℤ × ℤ × ℤ} (hu : cell s u) :
    let p := (s + u.1, s + u.2.1, s + u.2.2)
    cell (2 * s) p ∧ central s p ∧ unplace s p = u := by
  rcases hu with ⟨hx, hy, hz, hcut⟩
  let p := (s + u.1, s + u.2.1, s + u.2.2)
  change cell (2 * s) p ∧ central s p ∧ unplace s p = u
  have hm : central s p := by
    simp only [central, mid, p]
    omega
  refine ⟨?_, hm, ?_⟩
  · simp only [cell, p]
    omega
  · unfold unplace
    rw [ite_eq_left hm]
    exact Prod.ext (by change s + u.1 - s = u.1; omega)
      (Prod.ext (by change s + u.2.1 - s = u.2.1; omega)
        (by change s + u.2.2 - s = u.2.2; omega))

private theorem placed_outer {s : ℤ} {i : Fin 8} {u : ℤ × ℤ × ℤ}
    (hi : i.val ≠ 7) (hu : cell s u) :
    let p := place s i u
    cell (2 * s) p ∧ ¬ central s p ∧ weight (halves s p) = i.val ∧ unplace s p = u := by
  rcases hu with ⟨hx, hy, hz, hcut⟩
  let b := bits (i.val : ℤ)
  let p := (reflectAxis s b.1 u.1, reflectAxis s b.2.1 u.2.1, reflectAxis s b.2.2 u.2.2)
  have hi8 : 0 ≤ (i.val : ℤ) ∧ (i.val : ℤ) < 8 := by omega
  obtain ⟨hx', hbx, hmx⟩ := outer_axis (bits_binary i.val) hx
  obtain ⟨hy', hby, hmy⟩ := outer_axis (bits_binary_middle i.val) hy
  obtain ⟨hz', hbz, hmz⟩ := outer_axis (bits_binary_last hi8) hz
  have hh : halves s p = b := Prod.ext hbx (Prod.ext hby hbz)
  have hweight : weight (halves s p) = i.val := hh ▸ weight_bits _
  have hm : ¬ central s p := by
    rintro ⟨ha, hb, hc⟩
    exact hcut ⟨hmx.mp ha, hmy.mp hb, hmz.mp hc⟩
  have hcell : cell (2 * s) p := by
    change 0 ≤ p.1 ∧ p.1 < 4 * s at hx'
    change 0 ≤ p.2.1 ∧ p.2.1 < 4 * s at hy'
    change 0 ≤ p.2.2 ∧ p.2.2 < 4 * s at hz'
    change (0 ≤ p.1 ∧ p.1 < 2 * (2 * s)) ∧ (0 ≤ p.2.1 ∧ p.2.1 < 2 * (2 * s)) ∧
      (0 ≤ p.2.2 ∧ p.2.2 < 2 * (2 * s)) ∧ ¬ (2 * s ≤ p.1 ∧ 2 * s ≤ p.2.1 ∧ 2 * s ≤ p.2.2)
    refine ⟨⟨hx'.1, by have := hx'.2; omega⟩, ⟨hy'.1, by have := hy'.2; omega⟩,
      ⟨hz'.1, by have := hz'.2; omega⟩, ?_⟩
    rintro ⟨ha, hb, hc⟩
    have he : halves s p = (1, 1, 1) := Prod.ext ((half_high _ _).mpr ha)
      (Prod.ext ((half_high _ _).mpr hb) ((half_high _ _).mpr hc))
    rw [he] at hweight
    change 7 = (i.val : ℤ) at hweight
    exact hi (by omega)
  rw [place_outer_formula hi u]
  refine ⟨hcell, hm, hweight, ?_⟩
  change unplace s p = u
  unfold unplace
  rw [ite_eq_right hm]
  exact Prod.ext (hbx ▸ reflect_back s b.1 u.1)
    (Prod.ext (hby ▸ reflect_back s b.2.1 u.2.1) (hbz ▸ reflect_back s b.2.2 u.2.2))

private theorem owner {s : ℤ} {p : ℤ × ℤ × ℤ} (hp : cell (2 * s) p) :
    ∃ i : Fin 8, cell s (unplace s p) ∧ place s i (unplace s p) = p := by
  rcases hp with ⟨hx, hy, hz, hcut⟩
  by_cases hm : central s p
  · refine ⟨7, ?_⟩
    unfold unplace
    rw [ite_eq_left hm]
    change cell s (p.1 - s, p.2.1 - s, p.2.2 - s) ∧
      (s + (p.1 - s), s + (p.2.1 - s), s + (p.2.2 - s)) = p
    rcases hm with ⟨ha, hb, hc⟩
    simp only [mid] at ha hb hc
    refine ⟨?_, Prod.ext (by omega) (Prod.ext ?_ ?_)⟩
    · simp only [cell]
      omega
    · change s + (p.2.1 - s) = p.2.1
      omega
    · change s + (p.2.2 - s) = p.2.2
      omega
  · let b := halves s p
    let u := unplace s p
    have hbx : b.1 = 0 ∨ b.1 = 1 := half_bit _ _
    have hby : b.2.1 = 0 ∨ b.2.1 = 1 := half_bit _ _
    have hbz : b.2.2 = 0 ∨ b.2.2 = 1 := half_bit _ _
    have hbweight : 0 ≤ weight b ∧ weight b < 7 := by
      unfold weight
      have hn : ¬ (b.1 = 1 ∧ b.2.1 = 1 ∧ b.2.2 = 1) := by
        rintro ⟨ha, hb, hc⟩
        exact hcut ⟨(half_high _ _).mp ha, (half_high _ _).mp hb, (half_high _ _).mp hc⟩
      omega
    let i : Fin 8 := ⟨(weight b).toNat, by omega⟩
    have hi : (i.val : ℤ) = weight b := Int.toNat_of_nonneg hbweight.1
    have hi7 : i.val ≠ 7 := by omega
    have hi8 : 0 ≤ (i.val : ℤ) ∧ (i.val : ℤ) < 8 := by omega
    have hbits : bits (i.val : ℤ) = b :=
      binary_weight_injective
        ⟨bits_binary _, bits_binary_middle _, bits_binary_last hi8⟩
        ⟨hbx, hby, hbz⟩ ((weight_bits _).trans hi)
    have hu : u = (reflectAxis s b.1 p.1, reflectAxis s b.2.1 p.2.1,
        reflectAxis s b.2.2 p.2.2) := ite_eq_right hm
    have ⟨hux, hxmid⟩ := folded_axis (s := s) (x := p.1) (by omega)
    have ⟨huy, hymid⟩ := folded_axis (s := s) (x := p.2.1) (by omega)
    have ⟨huz, hzmid⟩ := folded_axis (s := s) (x := p.2.2) (by omega)
    refine ⟨i, ?_, ?_⟩
    · change cell s u
      rw [hu]
      exact ⟨hux, huy, huz, fun h => hm ⟨hxmid.mp h.1, hymid.mp h.2.1, hzmid.mp h.2.2⟩⟩
    · change place s i u = p
      simp only [place_outer_formula hi7, hbits, hu, reflect_back]

/-- Every placed child cell lies in the parent, regardless of ownership. -/
theorem child_contained (s : ℤ) (a : Fin 8 × (ℤ × ℤ × ℤ)) :
    cell s a.2 → cell (2 * s) (place s a.1 a.2) := by
  intro h
  by_cases hi : a.1.val = 7
  · simpa only [place, ite_eq_left hi] using (placed_center h).1
  · exact (placed_outer hi h).1

/-- Exact union and unique ownership of every cell, including its local coordinates. -/
theorem subdivision (s : ℤ) (p : ℤ × ℤ × ℤ) :
    cell (2 * s) p ↔ ∃! a : Fin 8 × (ℤ × ℤ × ℤ), cell s a.2 ∧ place s a.1 a.2 = p := by
  constructor
  · intro hp
    obtain ⟨i, hu, he⟩ := owner hp
    refine ⟨(i, unplace s p), ⟨hu, he⟩, ?_⟩
    rintro ⟨j, v⟩ ⟨hv, hj⟩
    change place s j v = p at hj
    have properties (k : Fin 8) (u : ℤ × ℤ × ℤ) (h : cell s u) (e : place s k u = p) :
        (central s p ↔ k.val = 7) ∧
        (k.val ≠ 7 → weight (halves s p) = k.val) ∧ unplace s p = u := by
      by_cases hk : k.val = 7
      · simp only [place, ite_eq_left hk] at e
        obtain ⟨_, hm, hr⟩ := placed_center h
        rw [e] at hm hr
        exact ⟨iff_of_true hm hk, fun hn => (hn hk).elim, hr⟩
      · obtain ⟨_, hm, hw, hr⟩ := placed_outer hk h
        rw [e] at hm hw hr
        exact ⟨iff_of_false hm hk, fun _ => hw, hr⟩
    obtain ⟨hmi, hwi, _⟩ := properties i (unplace s p) hu he
    obtain ⟨hmj, hwj, hv'⟩ := properties j v hv hj
    refine Prod.ext (Fin.ext ?_) hv'.symm
    by_cases hm : central s p
    · exact (hmj.mp hm).trans (hmi.mp hm).symm
    · have hi := hwi (fun h => hm (hmi.mpr h))
      have hj' := hwj (fun h => hm (hmj.mpr h))
      exact Int.ofNat_inj.mp (hj'.symm.trans hi)
  · rintro ⟨a, ⟨hu, hplace⟩, _⟩
    exact hplace ▸ child_contained s a hu

/-- Translation subgroup cut out by the weight modulo seven. -/
@[expose] def shifts : AddSubgroup (ℤ × ℤ × ℤ) where
  carrier := {p | weight p % 7 = 0}
  zero_mem' := rfl
  add_mem' {p q} hp hq := by
    change weight p % 7 = 0 at hp
    change weight q % 7 = 0 at hq
    change (((p.1 + q.1) + 2 * (p.2.1 + q.2.1) + 4 * (p.2.2 + q.2.2)) % 7 = 0)
    unfold weight at hp hq
    omega
  neg_mem' {p} hp := by
    change weight p % 7 = 0 at hp
    change ((-p.1 + 2 * -p.2.1 + 4 * -p.2.2) % 7 = 0)
    unfold weight at hp
    omega

private theorem bare_weight_range {c : ℤ × ℤ × ℤ} (hc : cell 1 c) :
    0 ≤ weight c ∧ weight c < 7 := by
  rcases hc with ⟨hx, hy, hz, hcut⟩
  unfold weight
  omega

private theorem bare_bits {r : ℤ} (hr : 0 ≤ r ∧ r < 7) : cell 1 (bits r) := by
  have hweight := weight_bits r
  simp only [cell, bits] at *
  unfold weight at hweight
  omega

private theorem weight_sub (p q : ℤ × ℤ × ℤ) : weight (p - q) = weight p - weight q := by
  change p.1 - q.1 + 2 * (p.2.1 - q.2.1) + 4 * (p.2.2 - q.2.2) = weight p - weight q
  unfold weight
  omega

/-- Every lattice cell is covered by a unique translate, with a unique cell of the unit chair. -/
theorem lattice_tiling (p : ℤ × ℤ × ℤ) :
    ∃! a : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ), a.1 ∈ shifts ∧ cell 1 a.2 ∧ a.1 + a.2 = p := by
  let r := weight p % 7
  let c := bits r
  have hr : 0 ≤ r ∧ r < 7 := by dsimp [r]; omega
  have hc : cell 1 c := bare_bits hr
  have hw : weight c = r := weight_bits r
  have ht : p - c ∈ shifts := by
    change weight (p - c) % 7 = 0
    rw [weight_sub, hw]
    dsimp [r]
    omega
  refine ⟨(p - c, c), ⟨ht, hc, sub_add_cancel p c⟩, ?_⟩
  rintro ⟨t, d⟩ ⟨ht', hd, he⟩
  change cell 1 d at hd
  change t + d = p at he
  have htEq : t = p - d := eq_sub_of_add_eq he
  have hdw : weight d = r := by
    change weight t % 7 = 0 at ht'
    rw [htEq, weight_sub] at ht'
    have h := bare_weight_range hd
    dsimp [r]
    omega
  rcases hd with ⟨hx, hy, hz, _⟩
  have hr8 : 0 ≤ r ∧ r < 8 := by omega
  have hdEq : d = c := binary_weight_injective
    ⟨by omega, by omega, by omega⟩
    ⟨bits_binary r, bits_binary_middle r, bits_binary_last hr8⟩ (hdw.trans hw.symm)
  exact Prod.ext (hdEq ▸ htEq) hdEq

/-- The periods preserve the unique local chair cell and translate its shift.
They are exactly the shifts of the tiling, including the nonzero axial shift by seven. -/
theorem periods :
    let translate := fun v t : ℤ × ℤ × ℤ => t + v
    let covers := fun (p : ℤ × ℤ × ℤ) (a : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) =>
      a.1 ∈ shifts ∧ cell 1 a.2 ∧ a.1 + a.2 = p
    let preservesTiling := fun v : ℤ × ℤ × ℤ =>
      ∀ p a, covers p a →
        ∀ b, covers (p + v) b ↔ b = (translate v a.1, a.2)
    let preservesShifts := fun v : ℤ × ℤ × ℤ =>
      ∀ t, translate v t ∈ shifts ↔ t ∈ shifts
    (∀ v, preservesTiling v ↔ v ∈ shifts) ∧
      (∀ v, preservesShifts v ↔ v ∈ shifts) ∧
      (((7, 0, 0) : ℤ × ℤ × ℤ) ≠ 0 ∧
        preservesTiling (7, 0, 0) ∧ preservesShifts (7, 0, 0)) := by
  intro translate covers preservesTiling preservesShifts
  have tiling_classification (v : ℤ × ℤ × ℤ) : preservesTiling v ↔ v ∈ shifts := by
    constructor
    · intro h
      obtain ⟨a, ha, _⟩ := lattice_tiling 0
      have ht := ((h 0 a ha (translate v a.1, a.2)).mpr rfl).1
      change a.1 + v ∈ shifts at ht
      simpa only [neg_add_cancel_left] using shifts.add_mem (shifts.neg_mem ha.1) ht
    · rintro hv p a ⟨ht, hc, he⟩ b
      have translated : covers (p + v) (translate v a.1, a.2) := by
        refine ⟨shifts.add_mem ht hv, hc, ?_⟩
        change (a.1 + v) + a.2 = p + v
        calc
          (a.1 + v) + a.2 = (a.1 + a.2) + v := by ac_rfl
          _ = p + v := congrArg (fun q => q + v) he
      obtain ⟨_, _, unique⟩ := lattice_tiling (p + v)
      constructor
      · intro hb
        exact (unique b hb).trans (unique _ translated).symm
      · rintro rfl
        exact translated
  have shift_classification (v : ℤ × ℤ × ℤ) : preservesShifts v ↔ v ∈ shifts := by
    constructor
    · intro h
      simpa only [translate, zero_add] using (h 0).mpr shifts.zero_mem
    · intro hv t
      constructor
      · intro h
        simpa only [translate, add_neg_cancel_right] using shifts.add_mem h (shifts.neg_mem hv)
      · exact fun h => shifts.add_mem h hv
  have axial : ((7, 0, 0) : ℤ × ℤ × ℤ) ∈ shifts := rfl
  refine ⟨tiling_classification, shift_classification, ?_,
    (tiling_classification _).mpr axial, (shift_classification _).mpr axial⟩
  intro h
  have hx := congrArg Prod.fst h
  change (7 : ℤ) = 0 at hx
  omega

end BareChair
