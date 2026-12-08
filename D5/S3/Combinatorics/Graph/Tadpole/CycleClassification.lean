/- GID: D5/S3/Combinatorics/Graph/Tadpole/CycleClassification
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Tadpole/CycleClassification
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Classification of midpoint-closed subsets of the tadpole cycle. -/

/- proof_shape: content
   escape_witness: nontrivial_cycle_shape uses lifted midpoints across the wrap gap to
   classify a linear odd-step progression as an opposite-parity pair or a full residue class.
   consumer: cycleMidpointClosed_iff_cycleMidpointShape uses it for nonsingleton sets.
   admission_basis: escape-witness -/

module

public import D5.S3.Combinatorics.Graph.Tadpole.NativeClosure
import D5.S3.Combinatorics.Graph.Lollipop.DetourDistance
import Lean.Elab.Tactic.Omega
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic

/-!
Cycle midpoint classification for the tadpole clause of Problem 4.3.

The equivalence concerns the `cycle_pair_cycle` field of `ObserverConditions`.
Ruling out the full cycle and the classes through zero for native DDD sets
requires the tail and mixed observer conditions.
-/

@[expose] public section

namespace AlsinaiAhmed.Tadpole

open Lollipop (Feasible feasible_progression)

/-- Closure under the cycle observers tied on distinct selected cycle vertices. -/
def CycleMidpointClosed {m : ℕ} (C : Finset (Fin m)) : Prop :=
  ∀ u ∈ C, ∀ v ∈ C, u ≠ v → ∀ x : Fin m, x + x = u + v → x ∈ C

/-- The three shapes of a nonempty midpoint-closed cycle part. The residue-class
branch includes modulus one and the class through zero. -/
def CycleMidpointShape {m : ℕ} (C : Finset (Fin m)) : Prop :=
  (∃ u : Fin m, C = {u}) ∨
    (m % 2 = 0 ∧ ∃ u v : Fin m, C = {u, v} ∧ u.val % 2 ≠ v.val % 2) ∨
    (∃ a q : ℕ, q % 2 = 1 ∧ q ∣ m ∧ 3 ≤ m / q ∧ a < q ∧
      ∀ x : Fin m, x ∈ C ↔ x.val % q = a)

private theorem fin_midpoint_iff {m : ℕ} {u v x : Fin m} :
    x + x = u + v ↔ x.val + x.val ≡ u.val + v.val [MOD m] := by
  simp only [Fin.ext_iff, Fin.val_add, Nat.ModEq]

private theorem lifted_midpoint_mem {m : ℕ} (hm : 0 < m) {C : Finset (Fin m)}
    (hC : CycleMidpointClosed C) {u v : Fin m} (hu : u ∈ C) (hv : v ∈ C) (huv : u ≠ v)
    {b t : ℕ} (hvLift : v.val ≡ b [MOD m]) (ht : t + t = u.val + b) :
    (⟨t % m, Nat.mod_lt t hm⟩ : Fin m) ∈ C := by
  refine hC u hu v hv huv _ (fin_midpoint_iff.mpr ?_)
  change t % m + t % m ≡ u.val + v.val [MOD m]
  calc
    t % m + t % m ≡ t + t [MOD m] := (Nat.mod_modEq t m).add (Nat.mod_modEq t m)
    _ ≡ u.val + b [MOD m] := by rw [ht]
    _ ≡ u.val + v.val [MOD m] := hvLift.symm.add_left u.val

private theorem cycle_labels_progression {m : ℕ} {C : Finset (Fin m)}
    (hC : CycleMidpointClosed C) (hsize : 2 ≤ C.card) :
    ∃ a q : ℕ, q % 2 = 1 ∧
      (∀ j < C.card, a + j * q < m) ∧
      ∀ x : Fin m, x ∈ C ↔ ∃ j < C.card, x.val = a + j * q := by
  let shift (x : Fin m) : ℕ := x.val + 1
  let A := C.image shift
  have hinj : Function.Injective shift := fun _ _ h => Fin.ext (Nat.add_right_cancel h)
  have hbounds : ∀ h ∈ A, 1 ≤ h ∧ h ≤ m := by
    intro h hh
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hh
    change 1 ≤ x.val + 1 ∧ x.val + 1 ≤ m
    exact ⟨by omega, x.isLt⟩
  have hfeasible : Feasible (m + 1) m A := by
    refine ⟨hbounds, ?_, ?_⟩
    · intro i hi j hj k hk
      have hib := hbounds i hi
      have hjb := hbounds j hj
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hj
      dsimp only [shift] at hib hjb hk
      let x : Fin m := ⟨k - 1, by omega⟩
      have hx : shift x = k := by
        change k - 1 + 1 = k
        omega
      refine Finset.mem_image.mpr ⟨x, ?_, hx⟩
      by_cases huv : u = v
      · subst v
        have hxu : x = u := Fin.ext (by change k - 1 = u.val; omega)
        exact hxu.symm ▸ hu
      · apply hC u hu v hv huv x
        apply fin_midpoint_iff.mpr
        have he : x.val + x.val = u.val + v.val := by
          change k - 1 + (k - 1) = u.val + v.val
          omega
        rw [he]
    · intro i hi k hk
      have hiBound := (hbounds i hi).2
      omega
  have hcard : A.card = C.card := Finset.card_image_of_injective C hinj
  obtain ⟨start, q, hodd, hprog⟩ :=
    feasible_progression hfeasible (show 2 ≤ A.card by rwa [hcard])
  rw [hcard] at hprog
  have hstart : start ∈ A := (hprog start).mpr ⟨0, by omega, by simp⟩
  have hpos := (hbounds start hstart).1
  refine ⟨start - 1, q, hodd, ?_, ?_⟩
  · intro j hj
    have hterm := (hbounds (start + j * q) ((hprog _).mpr ⟨j, hj, rfl⟩)).2
    omega
  · intro x
    have hshift : shift x ∈ A ↔ x ∈ C := by
      constructor
      · intro hx
        obtain ⟨v, hv, he⟩ := Finset.mem_image.mp hx
        exact hinj he ▸ hv
      · intro hx
        exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
    rw [← hshift, hprog]
    constructor <;> rintro ⟨j, hj, he⟩ <;> refine ⟨j, hj, ?_⟩
    · change x.val + 1 = start + j * q at he
      omega
    · change x.val + 1 = start + j * q
      omega

private theorem nontrivial_cycle_shape {m : ℕ} (hm : 0 < m) {C : Finset (Fin m)}
    (hC : CycleMidpointClosed C) (hsize : 2 ≤ C.card) : CycleMidpointShape C := by
  obtain ⟨a, q, hodd, hbound, hmem⟩ := cycle_labels_progression hC hsize
  have hq : 0 < q := by omega
  have ha : a < m := by simpa using hbound 0 (by omega)
  have haNext : a + q < m := by simpa using hbound 1 (by omega)
  let b := a + (C.card - 1) * q
  have hb : b < m := hbound (C.card - 1) (by omega)
  have hab : a < b := by
    have hmul := Nat.mul_le_mul_right q (show 1 ≤ C.card - 1 by omega)
    simp only [Nat.one_mul] at hmul
    dsimp only [b]
    omega
  let first : Fin m := ⟨a, ha⟩
  let second : Fin m := ⟨a + q, haNext⟩
  let last : Fin m := ⟨b, hb⟩
  have hfirst : first ∈ C := (hmem first).mpr ⟨0, by omega, by simp [first]⟩
  have hsecond : second ∈ C := (hmem second).mpr ⟨1, by omega, by simp [second]⟩
  have hlast : last ∈ C := (hmem last).mpr ⟨C.card - 1, by omega, rfl⟩
  have hlastFirst : last ≠ first := by
    intro h
    have he := congrArg Fin.val h
    change b = a at he
    omega
  have hlabel_bounds (x : Fin m) (hx : x ∈ C) : a ≤ x.val ∧ x.val ≤ b := by
    obtain ⟨j, hj, he⟩ := (hmem x).mp hx
    have hmul := Nat.mul_le_mul_right q (show j ≤ C.card - 1 by omega)
    dsimp only [b]
    omega
  have hfirst_gap {x : Fin m} (hx : x ∈ C) (hxlt : x.val < a + q) : x.val = a := by
    obtain ⟨j, hj, he⟩ := (hmem x).mp hx
    have hj0 : j = 0 := by
      by_contra hj0
      have hmul := Nat.mul_le_mul_right q (show 1 ≤ j by omega)
      simp only [Nat.one_mul] at hmul
      omega
    simpa [hj0] using he
  -- A selected lifted label after the last must be in the next copy of the cycle.
  have hwrap_lift {t : ℕ} (hbt : b < t) (htt : t < m + m)
      (htC : (⟨t % m, Nat.mod_lt t hm⟩ : Fin m) ∈ C) :
      t % m + m = t := by
    have hle : t % m ≤ b := (hlabel_bounds _ htC).2
    have hmt : m ≤ t := by
      by_contra hmt
      rw [Nat.mod_eq_of_lt (show t < m by omega)] at hle
      omega
    rw [Nat.mod_eq_sub_mod hmt, Nat.mod_eq_of_lt (show t - m < m by omega)]
    omega
  -- An even wrap gap would put a selected midpoint strictly before the first label.
  have hwrap_odd : (b + (a + m)) % 2 = 1 := by
    by_contra hparity
    let t := (b + (a + m)) / 2
    have ht : t + t = b + (a + m) := by dsimp only [t]; omega
    have hcongr : first.val ≡ a + m [MOD m] :=
      Nat.modEq_add_modulus_iff.mpr (Nat.ModEq.refl a)
    have htC := lifted_midpoint_mem hm hC hlast hfirst hlastFirst hcongr ht
    have htlift := hwrap_lift (by omega : b < t) (by omega : t < m + m) htC
    have htMin : a ≤ t % m := (hlabel_bounds _ htC).1
    omega
  by_cases htwo : C.card = 2
  · have hbEq : b = a + q := by simp [b, htwo]
    have hpair : C = {first, last} := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx
        obtain ⟨j, hj, he⟩ := (hmem x).mp hx
        have hcases : j = 0 ∨ j = 1 := by omega
        rcases hcases with rfl | rfl
        · exact Or.inl (Fin.ext (by simpa [first] using he))
        · exact Or.inr (Fin.ext (by simpa [last, hbEq] using he))
      · rintro (rfl | rfl)
        · exact hfirst
        · exact hlast
    refine Or.inr (Or.inl ⟨by omega, first, last, hpair, ?_⟩)
    change a % 2 ≠ b % 2
    omega
  · have hthree : 3 ≤ C.card := by omega
    have hlastSecond : last ≠ second := by
      intro h
      have he := congrArg Fin.val h
      change b = a + q at he
      have hmul : 2 * q ≤ (C.card - 1) * q :=
        Nat.mul_le_mul_right q (by omega)
      dsimp only [b] at he
      omega
    -- Across the wrap the only selected label between the last and the
    -- lifted second is the lifted first.
    let t := (b + (a + q + m)) / 2
    have ht : t + t = b + (a + q + m) := by dsimp only [t]; omega
    have hcongr : second.val ≡ a + q + m [MOD m] :=
      Nat.modEq_add_modulus_iff.mpr (Nat.ModEq.refl (a + q))
    have htC := lifted_midpoint_mem hm hC hlast hsecond hlastSecond hcongr ht
    have htlift := hwrap_lift (by omega : b < t) (by omega : t < m + m) htC
    have htFirst : t % m = a :=
      hfirst_gap htC (show t % m < a + q by omega)
    have hgap : b + q = a + m := by omega
    have hlength : m = C.card * q := by
      have hprod : C.card * q = (C.card - 1) * q + q := calc
        C.card * q = (C.card - 1 + 1) * q := congrArg (· * q) (by omega)
        _ = (C.card - 1) * q + q := by rw [Nat.add_mul, Nat.one_mul]
      dsimp only [b] at hgap
      omega
    have haq : a < q := by
      have hlastEq : b + q = a + C.card * q := hgap.trans (congrArg (a + ·) hlength)
      omega
    have hquot : m / q = C.card := calc
      m / q = (C.card * q) / q := congrArg (fun n : ℕ => n / q) hlength
      _ = C.card := by rw [Nat.mul_comm C.card q, Nat.mul_div_cancel_left _ hq]
    refine Or.inr (Or.inr ⟨a, q, hodd, ⟨C.card, hlength.trans (Nat.mul_comm _ _)⟩,
      by simpa only [hquot] using hthree, haq, ?_⟩)
    intro x
    constructor
    · intro hx
      obtain ⟨j, _, he⟩ := (hmem x).mp hx
      have hmod : a + j * q ≡ a [MOD q] :=
        Nat.add_mul_modulus_modEq_iff.mpr (Nat.ModEq.refl a)
      simpa only [he, Nat.ModEq, Nat.mod_eq_of_lt haq] using hmod
    · intro hx
      have hj : x.val / q < C.card := by
        apply (Nat.div_lt_iff_lt_mul hq).mpr
        rw [← hlength]
        exact x.isLt
      have he := Nat.mod_add_div x.val q
      rw [hx, Nat.mul_comm q (x.val / q)] at he
      exact (hmem x).mpr ⟨x.val / q, hj, he.symm⟩

private theorem no_midpoint_of_opposite_parity {m : ℕ} {u v x : Fin m} (hm : m % 2 = 0)
    (huv : u.val % 2 ≠ v.val % 2) (hx : x + x = u + v) : False := by
  have hdiv : 2 ∣ m := Nat.dvd_of_mod_eq_zero hm
  have hparity : (x.val + x.val) % 2 = (u.val + v.val) % 2 :=
    (fin_midpoint_iff.mp hx).of_dvd hdiv
  omega

private theorem midpointClosed_of_shape {m : ℕ} {C : Finset (Fin m)}
    (hC : CycleMidpointShape C) : CycleMidpointClosed C := by
  rcases hC with ⟨p, rfl⟩ | ⟨heven, p, q, rfl, hpq⟩ | ⟨a, q, hodd, hdiv, _, haq, hres⟩
  · intro u hu v hv huv _ _
    rw [Finset.mem_singleton] at hu hv
    exact (huv (hu.trans hv.symm)).elim
  · intro u hu v hv huv x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact (huv rfl).elim
    · exact (no_midpoint_of_opposite_parity heven hpq hx).elim
    · exact (no_midpoint_of_opposite_parity heven hpq.symm hx).elim
    · exact (huv rfl).elim
  · intro u hu v hv _ x hx
    have hmod (y : Fin m) (hy : y ∈ C) : y.val ≡ a [MOD q] := by
      change y.val % q = a % q
      rw [(hres y).mp hy, Nat.mod_eq_of_lt haq]
    have hdouble : 2 * x.val ≡ 2 * a [MOD q] := by
      simpa only [two_mul] using
        ((fin_midpoint_iff.mp hx).of_dvd hdiv).trans ((hmod u hu).add (hmod v hv))
    have hcoprime : Nat.Coprime q 2 :=
      Nat.coprime_two_right.mpr ⟨q / 2, by omega⟩
    exact (hres x).mpr (by
      simpa only [Nat.ModEq, Nat.mod_eq_of_lt haq] using
        hdouble.cancel_left_of_coprime hcoprime)

/-- A nonempty cycle part is midpoint-closed exactly when it has one of the three shapes. -/
theorem cycleMidpointClosed_iff_cycleMidpointShape {m : ℕ} (hm : 0 < m)
    {C : Finset (Fin m)} (hne : C.Nonempty) :
    CycleMidpointClosed C ↔ CycleMidpointShape C := by
  refine ⟨?_, midpointClosed_of_shape⟩
  intro hC
  by_cases hsize : 2 ≤ C.card
  · exact nontrivial_cycle_shape hm hC hsize
  · have hpos := Finset.card_pos.mpr hne
    exact Or.inl (Finset.card_eq_one.mp (by omega))

/-- The cycle part of a native DDD set has the midpoint shape whenever it is nonempty. -/
theorem IsDDD.cycleMidpointShape {m n : ℕ} (hm : 3 ≤ m) {S : Finset (Vertex m n)}
    (hS : IsDDD S) (hne : S.toLeft.Nonempty) : CycleMidpointShape S.toLeft :=
  (cycleMidpointClosed_iff_cycleMidpointShape (by omega) hne).mp
    ((isDDD_iff_observerConditions hm S).mp hS).2.2.cycle_pair_cycle

end AlsinaiAhmed.Tadpole
