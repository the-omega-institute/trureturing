/- GID: D5/S3/Combinatorics/Compositions/PrellbergFourPartEven
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Compositions/PrellbergFourPartEven
   mirror-E: none(waiver:explicit-weight-partition)
   anchors: []
   utility: none
   digest: A direct strip partition gives Prellberg's four-part statistic for all even totals at least eight. -/

import D5.S3.Combinatorics.Compositions.PrellbergFourPart
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Compositions.PrellbergFourPartEven

open PrellbergFourPartClassifier (Cut Step)
open Polynomial
open scoped BigOperators
open D5.S3.Combinatorics.CylindricPartition.LiUncuDefs (gauss)
open private Point instFintypePoint cuts compositionEquiv rank gauss_lattice series series_four chainSeries
  from D5.S3.Combinatorics.Compositions.PrellbergFourPart

private noncomputable instance pointFintype (L : ℕ) : Fintype (Point L) := instFintypePoint L

private abbrev Path := Fin 4 → Cut

private def rho (p : Cut) : ℤ := p.x + p.y + p.z

private def shift (d : ℤ) (p : Cut) : Cut := ⟨p.x, p.y, p.z + 2 * d⟩

private theorem shift_shift (d e : ℤ) (p : Cut) :
    shift d (shift e p) = shift (d + e) p := by
  simp only [shift, Cut.mk.injEq, true_and]
  omega

private theorem shift_zero (p : Cut) : shift 0 p = p := by
  cases p
  simp [shift]

private theorem step_shift (d : ℤ) {p q : Cut} (h : Step p q) :
    Step (shift d p) (shift d q) := by
  unfold Step shift at *
  dsimp at *
  omega

private def edge (x t : ℤ) : Cut := ⟨x, t / 2, (t + 1) / 2⟩

private theorem edge_lattice {L x t : ℤ} (hx : 0 ≤ x) (hxt : 2 * x ≤ t)
    (ht : t ≤ 2 * L) : PrellbergFourPartClassifier.Lattice L (edge x t) ∧ (edge x t).z ≤ (edge x t).y + 1 := by
  unfold PrellbergFourPartClassifier.Lattice edge
  dsimp
  omega

@[local simp] private theorem edge_x (x t : ℤ) : (edge x t).x = x := rfl

private theorem edge_coords (x t : ℤ) :
    (edge x t).y + (edge x t).z = t := by
  unfold edge
  dsimp
  omega

private theorem edge_recover {p : Cut} (h : p.y ≤ p.z) (h' : p.z ≤ p.y + 1) :
    edge p.x (p.y + p.z) = p := by
  cases p
  simp only [edge, Cut.mk.injEq, true_and] at *
  omega

private theorem edge_step_time (x t : ℤ) : Step (edge x t) (edge x (t + 1)) := by
  unfold Step edge
  dsimp
  omega

private theorem edge_step_row (x t : ℤ) : Step (edge x t) (edge (x + 1) t) := by
  exact Or.inl ⟨rfl, rfl, rfl⟩

private def rowPair (x : ℤ) : ℤ := x - (x - 1) % 2

private def pairPath (a : ℤ) : Path :=
  ![edge a (2 * a), edge a (2 * a + 1), edge a (2 * a + 2), edge (a + 1) (2 * a + 2)]

private def topPath (t : ℤ) : Path := fun j => edge (1 + (j.val : ℤ)) t

private def rowPath (x b : ℤ) : Path := fun j => edge x (b + (j.val : ℤ))

/-- Correction indices and residual paths in the two outer diagonals. -/
private def strip (L x t : ℤ) : ℤ ⊕ Path :=
  if x = 0 then .inl (min (t / 2) (L / 2))
  else if x ≤ 4 ∧ t = 2 * L then .inl (L / 2)
  else
    let a := rowPair x
    let b := 2 * a + 3
    if t < b then .inr (pairPath a)
    else if x ≤ 4 ∧ 2 * L - 3 ≤ t then .inr (topPath t)
    else .inr (rowPath x (t - (t - b) % 4))

private def outerCorrection (L j : ℤ) : Cut :=
  if j ≤ L then edge 0 (L + j) else edge (j - L) (2 * L)

private theorem strip_prefix {L x t : ℤ} (h : x = 0) (ht : t < L) :
    strip L x t = .inl (t / 2) := by
  simp [strip, h, min_eq_left (by omega : t / 2 ≤ L / 2)]

private theorem strip_outer_at {L j : ℤ} (hL : 6 ≤ L) (hj : 0 ≤ j) (hj' : j < L + 5) :
    let p := outerCorrection L j
    PrellbergFourPartClassifier.Lattice L p ∧ p.z ≤ p.y + 1 ∧ rho p = L + j ∧
      strip L p.x (p.y + p.z) = .inl (L / 2) := by
  dsimp only
  rw [outerCorrection]
  split
  · rename_i h
    obtain ⟨hl, he⟩ := edge_lattice (L := L) (x := 0) (t := L + j)
      (by omega) (by omega) (by omega)
    refine ⟨hl, he, ?_, ?_⟩
    · simp [rho, edge]
      omega
    · rw [edge_coords]
      change strip L 0 (L + j) = _
      simp [strip, min_eq_right (by omega : L / 2 ≤ (L + j) / 2)]
  · rename_i h
    obtain ⟨hl, he⟩ := edge_lattice (L := L) (x := j - L) (t := 2 * L)
      (by omega) (by omega) (by omega)
    refine ⟨hl, he, ?_, ?_⟩
    · simp [rho, edge]
      omega
    · rw [edge_coords]
      change strip L (j - L) (2 * L) = _
      simp [strip, show j - L ≠ 0 by omega, show j - L ≤ 4 by omega]

private theorem outerCorrection_step {L j : ℤ} :
    Step (outerCorrection L j) (outerCorrection L (j + 1)) := by
  unfold outerCorrection
  by_cases h : j < L
  · rw [ite_eq_left (by omega), ite_eq_left (by omega), show L + (j + 1) = L + j + 1 by omega]
    exact edge_step_time 0 (L + j)
  · by_cases he : j = L
    · subst j
      rw [ite_eq_left (by omega), ite_eq_right (by omega), show L + L = 2 * L by omega,
        show L + 1 - L = 0 + 1 by omega]
      exact edge_step_row 0 (2 * L)
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), show j + 1 - L = j - L + 1 by omega]
      exact edge_step_row (j - L) (2 * L)

private theorem rowPair_bounds (x : ℤ) :
    rowPair x % 2 = 1 ∧ rowPair x ≤ x ∧ x ≤ rowPair x + 1 := by
  unfold rowPair
  omega

private theorem rowPair_eq {a x : ℤ} (ha : a % 2 = 1) (hx : a ≤ x) (hx' : x ≤ a + 1) :
    rowPair x = a := by
  unfold rowPair
  omega

private theorem strip_pair_at {L a x t : ℤ} (hL : 6 ≤ L) (hEven : L % 2 = 0)
    (ha : a % 2 = 1) (ha₀ : 1 ≤ a) (haL : a < L) (hx : a ≤ x) (hx' : x ≤ a + 1)
    (ht : 2 * x ≤ t) (ht' : t ≤ 2 * a + 2) :
    PrellbergFourPartClassifier.Lattice L (edge x t) ∧ (edge x t).z ≤ (edge x t).y + 1 ∧
      strip L x t = .inr (pairPath a) := by
  have hx₀ : x ≠ 0 := by omega
  have htop : ¬(x ≤ 4 ∧ t = 2 * L) := by omega
  obtain ⟨hl, he⟩ := edge_lattice (L := L) (by omega) ht (by omega)
  refine ⟨hl, he, ?_⟩
  simp [strip, hx₀, htop, rowPair_eq ha hx hx', show t < 2 * a + 3 by omega]

private theorem strip_top_at {L x t : ℤ} (hL : 6 ≤ L) (hx : 1 ≤ x) (hx' : x ≤ 4)
    (ht : 2 * L - 3 ≤ t) (ht' : t ≤ 2 * L - 1) :
    PrellbergFourPartClassifier.Lattice L (edge x t) ∧ (edge x t).z ≤ (edge x t).y + 1 ∧
      strip L x t = .inr (topPath t) := by
  have ha := rowPair_bounds x
  obtain ⟨hl, he⟩ := edge_lattice (L := L) (by omega : 0 ≤ x) (by omega : 2 * x ≤ t)
    (by omega : t ≤ 2 * L)
  refine ⟨hl, he, ?_⟩
  simp [strip, show x ≠ 0 by omega, show t ≠ 2 * L by omega,
    show ¬ t < 2 * rowPair x + 3 by omega, hx', ht]

private theorem strip_row_at {L x b s : ℤ} (hx : 1 ≤ x)
    (hb : b = 2 * rowPair x + 3) (hs : b ≤ s) (hsmod : (s - b) % 4 = 0)
    (hsL : s + 3 ≤ if x ≤ 4 then 2 * L - 4 else 2 * L) (j : Fin 4) :
    let p := rowPath x s j
    PrellbergFourPartClassifier.Lattice L p ∧ p.z ≤ p.y + 1 ∧ strip L x (s + (j.val : ℤ)) = .inr (rowPath x s) := by
  have ha := rowPair_bounds x
  have hj := j.isLt
  have ht : 2 * x ≤ s + (j.val : ℤ) := by omega
  have ht' : s + (j.val : ℤ) ≤ 2 * L := by split at hsL <;> omega
  have htop : ¬(x ≤ 4 ∧ s + (j.val : ℤ) = 2 * L) := by split at hsL <;> omega
  have htop' : ¬(x ≤ 4 ∧ 2 * L - 3 ≤ s + (j.val : ℤ)) := by split at hsL <;> omega
  have hstart : s + (j.val : ℤ) - (s + (j.val : ℤ) - b) % 4 = s := by omega
  obtain ⟨hl, he⟩ := edge_lattice (L := L) (by omega) ht ht'
  refine ⟨hl, he, ?_⟩
  simp only [strip, ite_eq_right (show x ≠ 0 by omega), ite_eq_right htop,
    ← hb, ite_eq_right (show ¬ s + (j.val : ℤ) < b by omega), ite_eq_right htop', hstart]

private def OnShell (L : ℤ) (p : Cut) : Prop :=
  PrellbergFourPartClassifier.Lattice L p ∧ (L = 4 ∨ p.z ≤ p.y + 1)

private def PathOn (L : ℤ) (label : Cut → ℤ ⊕ Path) (p : Cut) (f : Path) : Prop :=
  (∃ j, f j = p) ∧
    (∀ j, OnShell L (f j) ∧ label (f j) = .inr f) ∧
    (∀ j : Fin 3, Step (f j.castSucc) (f j.succ))

private def stripLabel (L : ℤ) (p : Cut) : ℤ ⊕ Path := strip L p.x (p.y + p.z)

private theorem strip_path {L x t : ℤ} {f : Path} (hL : 6 ≤ L) (hEven : L % 2 = 0)
    (hx : 0 ≤ x) (hxt : 2 * x ≤ t) (ht : t ≤ 2 * L)
    (hf : strip L x t = .inr f) :
    PathOn L (stripLabel L) (edge x t) f := by
  have hx₀ : x ≠ 0 := by
    intro h
    simp [strip, h] at hf
  have htop : ¬(x ≤ 4 ∧ t = 2 * L) := by
    intro h
    simp [strip, hx₀, h] at hf
  let a := rowPair x
  let b := 2 * a + 3
  have ha := rowPair_bounds x
  change a % 2 = 1 ∧ a ≤ x ∧ x ≤ a + 1 at ha
  have ha₀ : 1 ≤ a := by omega
  have haL : a < L := by omega
  simp only [strip, ite_eq_right hx₀, ite_eq_right htop] at hf
  change (if t < b then Sum.inr (α := ℤ) (pairPath a)
    else if x ≤ 4 ∧ 2 * L - 3 ≤ t then .inr (topPath t)
    else .inr (rowPath x (t - (t - b) % 4))) = .inr f at hf
  split at hf
  · rename_i htfirst
    cases hf
    have vertex {u v : ℤ} (hu : a ≤ u) (hu' : u ≤ a + 1)
        (hv : 2 * u ≤ v) (hv' : v ≤ 2 * a + 2) :
        OnShell L (edge u v) ∧ stripLabel L (edge u v) = .inr (pairPath a) := by
      obtain ⟨hl, he, hs⟩ := strip_pair_at hL hEven ha.1 ha₀ haL hu hu' hv hv'
      exact ⟨⟨hl, Or.inr he⟩, by simpa only [stripLabel, edge_coords, edge_x] using hs⟩
    refine ⟨?_, ?_, ?_⟩
    · by_cases hxa : x = a
      · have h : t = 2 * a ∨ t = 2 * a + 1 ∨ t = 2 * a + 2 := by omega
        rcases h with rfl | rfl | rfl
        · exact ⟨0, by rw [hxa]; rfl⟩
        · exact ⟨1, by rw [hxa]; rfl⟩
        · exact ⟨2, by rw [hxa]; rfl⟩
      · have hxa' : x = a + 1 := by omega
        have ht' : t = 2 * a + 2 := by omega
        rw [hxa', ht']
        exact ⟨3, rfl⟩
    · intro j
      fin_cases j
      · exact vertex (by omega) (by omega) (by omega) (by omega)
      · exact vertex (by omega) (by omega) (by omega) (by omega)
      · exact vertex (by omega) (by omega) (by omega) (by omega)
      · exact vertex (by omega) (by omega) (by omega) (by omega)
    · intro j
      fin_cases j
      · exact edge_step_time a (2 * a)
      · change Step (edge a (2 * a + 1)) (edge a (2 * a + 2))
        rw [show 2 * a + 2 = 2 * a + 1 + 1 by omega]
        exact edge_step_time _ _
      · exact edge_step_row a (2 * a + 2)
  · rename_i htfirst
    split at hf
    · rename_i htop'
      cases hf
      let j : Fin 4 := ⟨(x - 1).toNat, by omega⟩
      refine ⟨⟨j, ?_⟩, ?_, ?_⟩
      · unfold topPath
        congr 1
        dsimp [j]
        omega
      · intro k
        have hk := k.isLt
        obtain ⟨hl, he, hs⟩ := strip_top_at hL
          (x := 1 + (k.val : ℤ)) (by omega) (by omega) htop'.2 (by omega)
        exact ⟨⟨hl, Or.inr he⟩, by simpa only [topPath, stripLabel, edge_coords, edge_x] using hs⟩
      · intro k
        change Step (edge (1 + (k.val : ℤ)) t) (edge (1 + ((k.val + 1 : ℕ) : ℤ)) t)
        push_cast
        rw [← add_assoc]
        exact edge_step_row _ _
    · rename_i htop'
      cases hf
      let s := t - (t - b) % 4
      have hs : b ≤ s := by dsimp [s]; omega
      have hsmod : (s - b) % 4 = 0 := by dsimp [s]; omega
      have hsL : s + 3 ≤ if x ≤ 4 then 2 * L - 4 else 2 * L := by
        split
        · rename_i hx4
          have hend : (2 * L - 3 - b) % 4 = 0 := by dsimp [b]; omega
          omega
        · have hend : (2 * L + 1 - b) % 4 = 0 := by dsimp [b]; omega
          omega
      let j : Fin 4 := ⟨(t - s).toNat, by dsimp [s]; omega⟩
      refine ⟨⟨j, ?_⟩, ?_, ?_⟩
      · unfold rowPath
        congr 1
        dsimp [j, s]
        omega
      · intro k
        obtain ⟨hl, he, hc⟩ := strip_row_at (by omega : 1 ≤ x) (b := b) rfl hs hsmod hsL k
        exact ⟨⟨hl, Or.inr he⟩, by simpa only [rowPath, stripLabel, edge_coords, edge_x] using hc⟩
      · intro k
        change Step (edge x (s + (k.val : ℤ))) (edge x (s + ((k.val + 1 : ℕ) : ℤ)))
        push_cast
        rw [← add_assoc]
        exact edge_step_time _ _

-- The fixed base has three nine-vertex chains and two four-vertex chains.
private def baseCorrections : Fin 3 → Fin 9 → Cut :=
  ![![⟨0, 0, 0⟩, ⟨0, 0, 1⟩, ⟨0, 0, 2⟩, ⟨0, 0, 3⟩, ⟨0, 0, 4⟩,
      ⟨0, 1, 4⟩, ⟨1, 1, 4⟩, ⟨1, 2, 4⟩, ⟨2, 2, 4⟩],
    ![⟨0, 1, 1⟩, ⟨0, 1, 2⟩, ⟨0, 1, 3⟩, ⟨0, 2, 3⟩, ⟨0, 2, 4⟩,
      ⟨0, 3, 4⟩, ⟨0, 4, 4⟩, ⟨1, 4, 4⟩, ⟨2, 4, 4⟩],
    ![⟨0, 2, 2⟩, ⟨1, 2, 2⟩, ⟨2, 2, 2⟩, ⟨2, 2, 3⟩, ⟨2, 3, 3⟩,
      ⟨3, 3, 3⟩, ⟨3, 3, 4⟩, ⟨3, 4, 4⟩, ⟨4, 4, 4⟩]]

private def baseResiduals : Fin 2 → Path :=
  ![![⟨0, 3, 3⟩, ⟨1, 3, 3⟩, ⟨1, 3, 4⟩, ⟨2, 3, 4⟩],
    ![⟨1, 1, 1⟩, ⟨1, 1, 2⟩, ⟨1, 1, 3⟩, ⟨1, 2, 3⟩]]

private def baseCorrection (i j : ℤ) : Cut :=
  baseCorrections (Fin.ofNat 3 i.toNat) (Fin.ofNat 9 j.toNat)

private def baseLabel (p : Cut) : ℤ ⊕ Path :=
  match (List.finRange 3).find? (fun i => (List.ofFn (baseCorrections i)).contains p) with
  | some i => .inl i.val
  | none => .inr (if (List.ofFn (baseResiduals 0)).contains p then baseResiduals 0
      else baseResiduals 1)

/-- Lower the third cut as far as the outer diagonals or the width-four base. -/
private def depth (L : ℤ) (p : Cut) : ℤ := min ((p.z - p.y) / 2) ((L - 4) / 2)

private def classify (L : ℤ) (p : Cut) : ℤ ⊕ Path :=
  let d := depth L p
  let M := L - 2 * d
  let q := shift (-d) p
  (if M = 4 then baseLabel q else stripLabel M q).map id (fun f => shift d ∘ f)

/-- The vertex at position j of the correction chain with initial rank 2i. -/
private def correction (L i j : ℤ) : Cut :=
  let B := max 4 (2 * i)
  let h := (L - B) / 2
  if j < 2 * h then ⟨0, i, i + j⟩
  else
    let k := j - 2 * h
    shift h (if B = 4 then baseCorrection i k else outerCorrection B k)

private theorem classify_base {p : Cut} (hp : PrellbergFourPartClassifier.Lattice 4 p) :
    classify 4 p = baseLabel p := by
  have hd : depth 4 p = 0 := by
    unfold depth PrellbergFourPartClassifier.Lattice at *
    omega
  simp only [classify, hd, mul_zero, sub_zero, neg_zero, shift_zero, ite_true]
  cases baseLabel p <;> simp [Function.comp_def, shift_zero]

private theorem classify_strip {L : ℤ} {p : Cut} (hL : 6 ≤ L)
    (hp : PrellbergFourPartClassifier.Lattice L p) (he : p.z ≤ p.y + 1) :
    classify L p = stripLabel L p := by
  have hd : depth L p = 0 := by
    unfold depth PrellbergFourPartClassifier.Lattice at *
    omega
  simp only [classify, hd, mul_zero, sub_zero, neg_zero, shift_zero,
    ite_eq_right (show L ≠ 4 by omega)]
  cases stripLabel L p <;> simp [Function.comp_def, shift_zero]

private theorem classify_shift {L : ℤ} {p : Cut} (_hL : 6 ≤ L)
    (_he : p.y + 2 ≤ p.z) :
    classify L p = (classify (L - 2) (shift (-1) p)).map id (fun f => shift 1 ∘ f) := by
  have hd : depth L p = depth (L - 2) (shift (-1) p) + 1 := by
    unfold depth shift
    dsimp
    omega
  simp only [classify, hd, shift_shift]
  let d := depth (L - 2) (shift (-1) p)
  have hwidth : L - 2 * (d + 1) = L - 2 - 2 * d := by omega
  have hshift : -(d + 1) = -d + -1 := by omega
  rw [hwidth, hshift]
  cases (if L - 2 - 2 * d = 4 then baseLabel (shift (-d + -1) p)
      else stripLabel (L - 2 - 2 * d) (shift (-d + -1) p)) <;>
    simp [Sum.map, Function.comp_def, shift_shift, add_comm]

private theorem lattice_shift {L : ℤ} {p : Cut} (hp : PrellbergFourPartClassifier.Lattice L p) :
    PrellbergFourPartClassifier.Lattice (L + 2) (shift 1 p) := by
  unfold PrellbergFourPartClassifier.Lattice shift at *
  dsimp at *
  omega

private theorem lattice_lower {L : ℤ} {p : Cut} (hp : PrellbergFourPartClassifier.Lattice L p)
    (he : p.y + 2 ≤ p.z) : PrellbergFourPartClassifier.Lattice (L - 2) (shift (-1) p) := by
  unfold PrellbergFourPartClassifier.Lattice shift at *
  dsimp at *
  omega

private theorem shift_outer (p : Cut) (h : p.y ≤ p.z) :
    (shift 1 p).y + 2 ≤ (shift 1 p).z := by
  dsimp [shift]
  omega

private theorem classify_raise {L : ℤ} {p : Cut} (hL : 4 ≤ L)
    (hp : PrellbergFourPartClassifier.Lattice L p) :
    classify (L + 2) (shift 1 p) = (classify L p).map id (fun f => shift 1 ∘ f) := by
  rw [classify_shift (by omega) (shift_outer p hp.2.2.1), shift_shift,
    show (-1 : ℤ) + 1 = 0 by decide, shift_zero, add_sub_cancel_right]

private theorem rho_shift (d : ℤ) (p : Cut) : rho (shift d p) = rho p + 2 * d := by
  simp only [rho, shift]
  omega

private theorem correction_base {i j : ℤ} (hi : 2 * i ≤ 4) (hj : 0 ≤ j) :
    correction 4 i j = baseCorrection i j := by
  unfold correction
  rw [max_eq_left hi]
  simp [show ¬ j < 0 by omega, shift_zero]


private theorem correction_outer {L i j : ℤ} (hL : 6 ≤ L) (hi : 2 * i = L)
    (hj : 0 ≤ j) : correction L i j = outerCorrection L j := by
  unfold correction
  simp [hi, max_eq_right (by omega : 4 ≤ L), show L ≠ 4 by omega,
    show ¬ j < 0 by omega, shift_zero]

private theorem correction_prefix {L i j : ℤ} (hi : 2 * i ≤ L - 2)
    (hL : 6 ≤ L) (hj : j < 2) :
    correction L i j = ⟨0, i, i + j⟩ := by
  unfold correction
  apply ite_eq_left
  have hb : max 4 (2 * i) ≤ L - 2 := max_le (by omega) hi
  omega

private theorem correction_raise (L i j : ℤ) :
    correction L i (j + 2) = shift 1 (correction (L - 2) i j) := by
  let B := max 4 (2 * i)
  have hh : (L - B) / 2 = (L - 2 - B) / 2 + 1 := by omega
  unfold correction
  change (if j + 2 < 2 * ((L - B) / 2) then ⟨0, i, i + (j + 2)⟩
    else shift ((L - B) / 2) (if B = 4 then baseCorrection i (j + 2 - 2 * ((L - B) / 2))
      else outerCorrection B (j + 2 - 2 * ((L - B) / 2)))) =
    shift 1 (if j < 2 * ((L - 2 - B) / 2) then ⟨0, i, i + j⟩
    else shift ((L - 2 - B) / 2) (if B = 4 then baseCorrection i (j - 2 * ((L - 2 - B) / 2))
      else outerCorrection B (j - 2 * ((L - 2 - B) / 2))))
  rw [hh]
  by_cases hj : j < 2 * ((L - 2 - B) / 2)
  · rw [ite_eq_left (by omega), ite_eq_left hj]
    simp [shift]
    omega
  · rw [ite_eq_right (by omega), ite_eq_right hj, shift_shift, add_comm 1,
      show j + 2 - 2 * ((L - 2 - B) / 2 + 1) = j - 2 * ((L - 2 - B) / 2) by omega]

private theorem prefix_at {L i j : ℤ} (hL : 6 ≤ L) (he : L % 2 = 0)
    (hi : 0 ≤ i) (hi' : 2 * i ≤ L - 2) (hj : 0 ≤ j) (hj' : j < 2) :
    let p := correction L i j
    PrellbergFourPartClassifier.Lattice L p ∧ classify L p = .inl i ∧ rho p = 2 * i + j := by
  rw [correction_prefix hi' hL hj']
  have hp : PrellbergFourPartClassifier.Lattice L (⟨0, i, i + j⟩ : Cut) := by
    unfold PrellbergFourPartClassifier.Lattice
    dsimp
    omega
  refine ⟨hp, ?_, ?_⟩
  · rw [classify_strip hL hp (by dsimp; omega)]
    change strip L 0 (i + (i + j)) = _
    rw [strip_prefix rfl (by omega), show (i + (i + j)) / 2 = i by omega]
  · dsimp [rho]
    omega

private theorem strip_inverse {L : ℤ} {p : Cut} {i : ℤ} (hL : 6 ≤ L) (he : L % 2 = 0)
    (hp : PrellbergFourPartClassifier.Lattice L p) (hs : p.z ≤ p.y + 1)
    (hc : stripLabel L p = .inl i) :
    0 ≤ i ∧ 2 * i ≤ L ∧ 0 ≤ rho p - 2 * i ∧ rho p - 2 * i < L + 5 ∧
      correction L i (rho p - 2 * i) = p := by
  have hp' := hp
  unfold PrellbergFourPartClassifier.Lattice at hp'
  let t := p.y + p.z
  have hrec : edge p.x t = p := edge_recover hp.2.2.1 hs
  have hr : rho p = p.x + t := by simp [rho, t, add_assoc]
  change strip L p.x t = .inl i at hc
  unfold strip at hc
  split at hc
  · rename_i hx
    by_cases ht : t < L
    · have hi : i = t / 2 := by simpa only [min_eq_left (show t / 2 ≤ L / 2 by omega),
          Sum.inl.injEq, eq_comm] using hc
      have hj : rho p - 2 * i = t % 2 := by omega
      refine ⟨by omega, by omega, by omega, by omega, ?_⟩
      rw [correction_prefix (by omega : 2 * i ≤ L - 2) hL (by omega)]
      have hz : i + (rho p - 2 * i) = (t + 1) / 2 := by omega
      calc
        _ = edge p.x t := by rw [hz, hi, hx]; rfl
        _ = p := hrec
    · have hi : i = L / 2 := by simpa only [min_eq_right (show L / 2 ≤ t / 2 by omega),
          Sum.inl.injEq, eq_comm] using hc
      have htL : t ≤ 2 * L := by dsimp [t]; omega
      refine ⟨by omega, by omega, by omega, by omega, ?_⟩
      rw [correction_outer hL (by omega) (by omega), outerCorrection, ite_eq_left (by omega),
        show L + (rho p - 2 * i) = t by omega, ← hx, hrec]
  · rename_i hx
    split at hc
    · rename_i ht
      have hi : i = L / 2 := (Sum.inl.inj hc).symm
      refine ⟨by omega, by omega, by omega, by omega, ?_⟩
      rw [correction_outer hL (by omega) (by omega), outerCorrection, ite_eq_right (by omega),
        show rho p - 2 * i - L = p.x by omega, ← ht.2, hrec]
    · dsimp only at hc
      split at hc
      · contradiction
      · split at hc <;> contradiction

private def InCorrection (L : ℤ) (i j : ℤ) : Prop :=
  0 ≤ i ∧ 2 * i ≤ L ∧ 0 ≤ j ∧ j < L + 5

private def ResidualPathAt (L : ℤ) (p : Cut) (f : Path) : Prop :=
  (∃ j, f j = p) ∧
    (∀ j, PrellbergFourPartClassifier.Lattice L (f j) ∧ classify L (f j) = .inr f) ∧
    (∀ j : Fin 3, Step (f j.castSucc) (f j.succ))

private structure Partition (L : ℤ) : Prop where
  correctionStart : ∀ i, 0 ≤ i → 2 * i ≤ L → correction L i 0 = ⟨0, i, i⟩
  atCorrection : ∀ i j, InCorrection L i j →
    PrellbergFourPartClassifier.Lattice L (correction L i j) ∧
      classify L (correction L i j) = .inl i ∧ rho (correction L i j) = 2 * i + j
  correctionInverse : ∀ p i, PrellbergFourPartClassifier.Lattice L p → classify L p = .inl i →
    InCorrection L i (rho p - 2 * i) ∧ correction L i (rho p - 2 * i) = p
  correctionStep : ∀ i j, InCorrection L i (j + 1) → 0 ≤ j →
    Step (correction L i j) (correction L i (j + 1))
  residual : ∀ p f, PrellbergFourPartClassifier.Lattice L p → classify L p = .inr f →
    ResidualPathAt L p f

private instance (L : ℤ) (p : Cut) : Decidable (PrellbergFourPartClassifier.Lattice L p) := by
  unfold PrellbergFourPartClassifier.Lattice
  infer_instance

private instance (p q : Cut) : Decidable (Step p q) := by
  unfold Step
  infer_instance

private theorem partition_extend {L : ℤ} (hL : 6 ≤ L) (he : L % 2 = 0)
    (small : Partition (L - 2)) : Partition L := by
  have raised (i j : ℤ) : correction L i j = shift 1 (correction (L - 2) i (j - 2)) := by
    simpa only [sub_add_cancel] using correction_raise L i (j - 2)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i hi hi'
    by_cases ht : 2 * i = L
    · rw [correction_outer hL ht (by omega), outerCorrection, ite_eq_left (by omega)]
      simp [edge]
      omega
    · simpa only [add_zero] using correction_prefix (L := L) (i := i) (j := 0)
        (by omega) hL (by omega)
  · rintro i j ⟨hi, hi', hj, hj'⟩
    by_cases ht : 2 * i = L
    · rw [correction_outer hL ht hj]
      obtain ⟨hp, hgap, hrank, hlabel⟩ := strip_outer_at hL hj hj'
      refine ⟨hp, ?_, by omega⟩
      rw [classify_strip hL hp hgap, stripLabel, hlabel, show L / 2 = i by omega]
    · by_cases hprefix : j < 2
      · exact prefix_at hL he hi (by omega) hj hprefix
      · obtain ⟨hp, hlabel, hrank⟩ := small.atCorrection i (j - 2)
          ⟨hi, by omega, by omega, by omega⟩
        have hp' := lattice_shift hp
        rw [sub_add_cancel] at hp'
        refine ⟨by simpa only [raised] using hp', ?_, ?_⟩
        · rw [raised]
          have hh := classify_raise (by omega : 4 ≤ L - 2) hp
          rw [sub_add_cancel, hlabel] at hh
          exact hh
        · rw [raised, rho_shift, hrank]
          omega
  · intro p i hp hlabel
    by_cases hgap : p.z ≤ p.y + 1
    · rw [classify_strip hL hp hgap] at hlabel
      obtain ⟨hi, hi', hj, hj', hc⟩ := strip_inverse hL he hp hgap hlabel
      exact ⟨⟨hi, hi', hj, hj'⟩, hc⟩
    · let q := shift (-1) p
      have hq : PrellbergFourPartClassifier.Lattice (L - 2) q := lattice_lower hp (by omega)
      have hpq : shift 1 q = p := by rw [show q = shift (-1) p by rfl, shift_shift]; exact shift_zero p
      have hr : rho p = rho q + 2 := by rw [← hpq, rho_shift]; norm_num
      rw [classify_shift hL (by omega), ← show q = shift (-1) p by rfl] at hlabel
      cases hqLabel : classify (L - 2) q with
      | inl k =>
        rw [hqLabel] at hlabel
        have hk : k = i := Sum.inl.inj hlabel
        subst k
        obtain ⟨⟨hi, hi', hj, hj'⟩, hcorr⟩ := small.correctionInverse q i hq hqLabel
        refine ⟨⟨hi, by omega, by omega, by omega⟩, ?_⟩
        rw [raised, show rho p - 2 * i - 2 = rho q - 2 * i by omega, hcorr, hpq]
      | inr f =>
        rw [hqLabel] at hlabel
        contradiction
  · rintro i j ⟨hi, hi', _, hj'⟩ hj
    by_cases ht : 2 * i = L
    · rw [correction_outer hL ht hj, correction_outer hL ht (by omega)]
      exact outerCorrection_step
    · have hi' : 2 * i ≤ L - 2 := by omega
      by_cases h0 : j = 0
      · subst j
        rw [correction_prefix hi' hL (by omega), correction_prefix hi' hL (by omega)]
        exact Or.inr (Or.inr ⟨rfl, rfl, by dsimp; omega⟩)
      · by_cases h1 : j = 1
        · subst j
          rw [correction_prefix hi' hL (by omega), raised, show (1 : ℤ) + 1 - 2 = 0 by decide,
            small.correctionStart i hi hi']
          exact Or.inr (Or.inr ⟨rfl, rfl, by dsimp [shift]; omega⟩)
        · rw [raised i j, raised i (j + 1), show j + 1 - 2 = (j - 2) + 1 by omega]
          exact step_shift 1 (small.correctionStep i (j - 2)
            ⟨hi, hi', by omega, by omega⟩ (by omega))
  · intro p f hp hlabel
    by_cases hgap : p.z ≤ p.y + 1
    · rw [classify_strip hL hp hgap] at hlabel
      have h := strip_path hL he (x := p.x) (t := p.y + p.z)
        hp.1 (by have := hp.2; omega) (by have := hp.2; omega) hlabel
      rw [edge_recover hp.2.2.1 hgap] at h
      refine ⟨h.1, ?_, h.2.2⟩
      intro j
      obtain ⟨⟨hl, hs⟩, hc⟩ := h.2.1 j
      refine ⟨hl, ?_⟩
      rw [classify_strip hL hl (hs.resolve_left (by omega)), hc]
    · let q := shift (-1) p
      have hq : PrellbergFourPartClassifier.Lattice (L - 2) q := lattice_lower hp (by omega)
      have hpq : shift 1 q = p := by rw [show q = shift (-1) p by rfl, shift_shift]; exact shift_zero p
      rw [classify_shift hL (by omega), ← show q = shift (-1) p by rfl] at hlabel
      cases hqLabel : classify (L - 2) q with
      | inl i =>
        rw [hqLabel] at hlabel
        contradiction
      | inr g =>
        rw [hqLabel] at hlabel
        have hf : shift 1 ∘ g = f := Sum.inr.inj hlabel
        subst f
        obtain ⟨⟨j, hj⟩, hv, hstep⟩ := small.residual q g hq hqLabel
        refine ⟨⟨j, by rw [Function.comp_apply, hj, hpq]⟩, ?_, fun k => step_shift 1 (hstep k)⟩
        intro k
        obtain ⟨hl, hc⟩ := hv k
        have hl' := lattice_shift hl
        rw [sub_add_cancel] at hl'
        refine ⟨hl', ?_⟩
        change classify L (shift 1 (g k)) = _
        rw [show L = (L - 2) + 2 by omega, classify_raise (by omega) hl, hc]
        rfl

private def BaseCover (p : Cut) : Prop :=
  match baseLabel p with
  | .inl i => 0 ≤ i ∧ 2 * i ≤ 4 ∧ 0 ≤ rho p - 2 * i ∧ rho p - 2 * i < 9 ∧
      baseCorrection i (rho p - 2 * i) = p
  | .inr f => (∃ j, f j = p) ∧
      (∀ j, PrellbergFourPartClassifier.Lattice 4 (f j) ∧ baseLabel (f j) = .inr f) ∧
      (∀ j : Fin 3, Step (f j.castSucc) (f j.succ))

private instance (p : Cut) : Decidable (BaseCover p) := by
  unfold BaseCover
  split <;> infer_instance

private theorem partition (L : ℤ) (hL : 4 ≤ L) (he : L % 2 = 0) : Partition L := by
  have base : Partition 4 := by
    -- The finite checks here are the base case of the unbounded partition proof.
    have corr : ∀ (i : Fin 3) (j : Fin 9),
        let p := baseCorrections i j
        PrellbergFourPartClassifier.Lattice 4 p ∧ baseLabel p = .inl (i.val : ℤ) ∧
          rho p = 2 * (i.val : ℤ) + (j.val : ℤ) := by decide
    have start : ∀ i : Fin 3, baseCorrections i 0 = ⟨0, i.val, i.val⟩ := by decide
    have next : ∀ (i : Fin 3) (j : Fin 8),
        Step (baseCorrections i j.castSucc) (baseCorrections i j.succ) := by decide
    have cover : ∀ (x y z : Fin 5),
        let p : Cut := ⟨x.val, y.val, z.val⟩
        PrellbergFourPartClassifier.Lattice 4 p → BaseCover p := by decide
    have asFin (i : ℤ) (hi : 0 ≤ i) (hi' : 2 * i ≤ 4) (j : ℤ) (hj : 0 ≤ j) (hj' : j < 9) :
        ∃ (a : Fin 3) (b : Fin 9), (a.val : ℤ) = i ∧ (b.val : ℤ) = j ∧
          correction 4 i j = baseCorrections a b := by
      refine ⟨⟨i.toNat, by omega⟩, ⟨j.toNat, by omega⟩, by dsimp; omega,
        by dsimp; omega, ?_⟩
      rw [correction_base hi' hj]
      unfold baseCorrection
      congr 1 <;> apply Fin.ext <;> dsimp [Fin.ofNat]
      · exact Nat.mod_eq_of_lt (show i.toNat < 3 by omega)
      · exact Nat.mod_eq_of_lt (show j.toNat < 9 by omega)
    have pointCover (p : Cut) (hp : PrellbergFourPartClassifier.Lattice 4 p) :
        BaseCover p := by
      rcases p with ⟨x, y, z⟩
      have hp' := hp
      change 0 ≤ x ∧ x ≤ y ∧ y ≤ z ∧ z ≤ 4 at hp'
      simpa only [Int.toNat_of_nonneg (show 0 ≤ x by omega),
        Int.toNat_of_nonneg (show 0 ≤ y by omega), Int.toNat_of_nonneg (show 0 ≤ z by omega)]
        using cover ⟨x.toNat, by omega⟩ ⟨y.toNat, by omega⟩ ⟨z.toNat, by omega⟩
          (by simpa only [Int.toNat_of_nonneg (show 0 ≤ x by omega),
            Int.toNat_of_nonneg (show 0 ≤ y by omega), Int.toNat_of_nonneg (show 0 ≤ z by omega)] using hp)
    constructor
    · intro i hi hi'
      obtain ⟨a, b, ha, hb, hcorr⟩ := asFin i hi hi' 0 (by omega) (by omega)
      have hb' : b = 0 := Fin.ext (by omega)
      rw [hcorr, hb', start, ha]
    · rintro i j ⟨hi, hi', hj, hj'⟩
      obtain ⟨a, b, ha, hb, hcorr⟩ := asFin i hi hi' j hj (by omega)
      obtain ⟨hl, hlabel, hr⟩ := corr a b
      rw [hcorr, classify_base hl]
      exact ⟨hl, by rwa [ha] at hlabel, by rwa [ha, hb] at hr⟩
    · intro p i hp hc
      rw [classify_base hp] at hc
      have h := pointCover p hp
      unfold BaseCover at h
      rw [hc] at h
      obtain ⟨hi, hi', hj, hj', hcorr⟩ := h
      exact ⟨⟨hi, hi', hj, by omega⟩, (correction_base hi' hj).trans hcorr⟩
    · rintro i j ⟨hi, hi', _, hj'⟩ hj
      let a : Fin 3 := ⟨i.toNat, by omega⟩
      let b : Fin 8 := ⟨j.toNat, by omega⟩
      have h₀ : correction 4 i j = baseCorrections a b.castSucc := by
        rw [correction_base hi' hj]
        unfold baseCorrection
        congr 1 <;> apply Fin.ext <;> dsimp [a, b, Fin.ofNat]
        · exact Nat.mod_eq_of_lt (show i.toNat < 3 by omega)
        · exact Nat.mod_eq_of_lt (show j.toNat < 9 by omega)
      have h₁ : correction 4 i (j + 1) = baseCorrections a b.succ := by
        rw [correction_base hi' (by omega)]
        unfold baseCorrection
        congr 1 <;> apply Fin.ext
        · exact Nat.mod_eq_of_lt (show i.toNat < 3 by omega)
        · change (j + 1).toNat % 9 = j.toNat + 1
          rw [Nat.mod_eq_of_lt (show (j + 1).toNat < 9 by omega)]
          omega
      rw [h₀, h₁]
      exact next a b
    · intro p f hp hc
      rw [classify_base hp] at hc
      have h := pointCover p hp
      unfold BaseCover at h
      rw [hc] at h
      refine ⟨h.1, fun j => ⟨(h.2.1 j).1, ?_⟩, h.2.2⟩
      rw [classify_base (h.2.1 j).1, (h.2.1 j).2]
  have width (k : ℕ) : Partition (4 + 2 * (k : ℤ)) := by
    induction k with
    | zero => simpa using base
    | succ k ih =>
      apply partition_extend (by omega) (by omega)
      convert ih using 2
      omega
  have h : L = 4 + 2 * (((L - 4) / 2).toNat : ℤ) := by omega
  rw [h]
  exact width _


private def pointStatistic (L : ℕ) (p : Cut) : ℕ :=
  match classify L p with
  | .inl i => 2 * i.toNat + 4 * (rho p - 2 * i).toNat
  | .inr f =>
    let r := rank (f 0)
    r + (rank p - r) * (L + 5)

/-- The direct cut statistic for an ordered positive four-part composition. -/
def statistic {n : ℕ} (p : PrellbergFourPart.Composition n) : ℕ :=
  pointStatistic (n - 4) (cuts p)

/-- The generating polynomial of the direct statistic. -/
noncomputable def compositionPolynomial (n : ℕ) : ℤ[X] :=
  ∑ p : PrellbergFourPart.Composition n, X ^ statistic p

private def Anchor (L : ℕ) :=
  {f : Path // ∀ j, PrellbergFourPartClassifier.Lattice L (f j) ∧ classify L (f j) = .inr f}

private noncomputable instance (L : ℕ) : Fintype (Anchor L) :=
  Fintype.ofInjective (β := Point L)
    (fun f : Anchor L => (⟨f.val 0, (f.property 0).1⟩ : Point L))
    (by
      intro f g h
      have e : f.val 0 = g.val 0 := congrArg Subtype.val h
      have hf := (f.property 0).2
      rw [e, (g.property 0).2] at hf
      exact Subtype.ext (Sum.inr.inj hf.symm))

private theorem residual_rank {L : ℤ} {p : Cut} {f : Path}
    (h : ResidualPathAt L p f) (j : Fin 4) :
    rank (f j) = rank (f 0) + j.val := by
  have next (k : Fin 3) : rank (f k.succ) = rank (f k.castSucc) + 1 := by
    have hs := h.2.2 k
    have hl := (h.2.1 k.castSucc).1
    unfold Step at hs
    unfold PrellbergFourPartClassifier.Lattice at hl
    unfold rank
    omega
  have h0 := next 0
  have h1 := next 1
  have h2 := next 2
  change rank (f 1) = rank (f 0) + 1 at h0
  change rank (f 2) = rank (f 1) + 1 at h1
  change rank (f 3) = rank (f 2) + 1 at h2
  fin_cases j <;> simp_all

private theorem anchor_rank {L : ℕ} (h : Partition L) (a : Anchor L) (j : Fin 4) :
    rank (a.val j) = rank (a.val 0) + j.val :=
  residual_rank (h.residual _ _ (a.property 0).1 (a.property 0).2) j

private def partitionMap {L : ℕ} (h : Partition L) :
    (Fin (L / 2 + 1) × Fin (L + 5)) ⊕ (Anchor L × Fin 4) → Point L
  | .inl (i, j) => ⟨correction L i.val j.val,
      (h.atCorrection _ _ ⟨by omega, by have := i.isLt; omega, by omega,
        by have := j.isLt; omega⟩).1⟩
  | .inr (a, j) => ⟨a.val j, (a.property j).1⟩

private noncomputable def partitionEquiv {L : ℕ} (h : Partition L) :
    (Fin (L / 2 + 1) × Fin (L + 5)) ⊕ (Anchor L × Fin 4) ≃ Point L := by
  apply Equiv.ofBijective (partitionMap h)
  have corr (i : Fin (L / 2 + 1)) (j : Fin (L + 5)) :
      classify L (partitionMap h (.inl (i, j))).val = .inl (i.val : ℤ) ∧
        rho (partitionMap h (.inl (i, j))).val = 2 * (i.val : ℤ) + (j.val : ℤ) :=
    (h.atCorrection _ _ ⟨by omega, by have := i.isLt; omega, by omega,
      by have := j.isLt; omega⟩).2
  constructor
  · rintro (⟨i, j⟩ | ⟨a, j⟩) (⟨k, l⟩ | ⟨b, l⟩) e
    · have ec := congrArg (fun p : Point L => classify L p.val) e
      rw [(corr i j).1, (corr k l).1] at ec
      have ei : i = k := Fin.ext (by exact_mod_cast Sum.inl.inj ec)
      subst k
      have er := congrArg (fun p : Point L => rho p.val) e
      rw [(corr i j).2, (corr i l).2] at er
      have ej : j.val = l.val := by omega
      exact congrArg Sum.inl (Prod.ext rfl (Fin.ext ej))
    · have ec := congrArg (fun p : Point L => classify L p.val) e
      rw [(corr i j).1] at ec
      change .inl (i.val : ℤ) = classify L (b.val l) at ec
      rw [(b.property l).2] at ec
      contradiction
    · have ec := congrArg (fun p : Point L => classify L p.val) e
      rw [(corr k l).1] at ec
      change classify L (a.val j) = .inl (k.val : ℤ) at ec
      rw [(a.property j).2] at ec
      contradiction
    · have ec := congrArg (fun p : Point L => classify L p.val) e
      change classify L (a.val j) = classify L (b.val l) at ec
      rw [(a.property j).2, (b.property l).2] at ec
      have ea : a = b := Subtype.ext (Sum.inr.inj ec)
      subst b
      have er := congrArg (fun p : Point L => rank p.val) e
      change rank (a.val j) = rank (a.val l) at er
      rw [anchor_rank h a j, anchor_rank h a l] at er
      have ej : j.val = l.val := by omega
      exact congrArg Sum.inr (Prod.ext rfl (Fin.ext ej))
  · intro p
    cases hc : classify L p.val with
    | inl i =>
      obtain ⟨⟨hi, hi', hj, hj'⟩, he⟩ := h.correctionInverse _ _ p.property hc
      let ii : Fin (L / 2 + 1) := ⟨i.toNat, by omega⟩
      let jj : Fin (L + 5) := ⟨(rho p.val - 2 * i).toNat, by omega⟩
      refine ⟨.inl (ii, jj), Subtype.ext ?_⟩
      change correction L ii.val jj.val = p.val
      simpa only [ii, jj, Int.toNat_of_nonneg hi, Int.toNat_of_nonneg hj] using he
    | inr f =>
      have hpath := h.residual _ _ p.property hc
      obtain ⟨j, hj⟩ := hpath.1
      have hpos : rank p.val - rank (f 0) = j.val := by
        rw [← hj, residual_rank hpath j, Nat.add_sub_cancel_left]
      let jj : Fin 4 := ⟨rank p.val - rank (f 0), by rw [hpos]; exact j.isLt⟩
      have hjj : jj = j := Fin.ext hpos
      refine ⟨.inr (⟨f, hpath.2.1⟩, jj), Subtype.ext ?_⟩
      change f jj = p.val
      rwa [hjj]

private theorem partition_identity {L : ℕ} (h : Partition L) :
    series 4 1 * (∑ p : Point L, (X : ℤ[X]) ^ pointStatistic L p.val) =
      (∑ p : Point L, (X : ℤ[X]) ^ rank p.val) * series 4 (L + 5) := by
  let e := partitionEquiv h
  rw [← e.sum_comp (fun p : Point L => (X : ℤ[X]) ^ pointStatistic L p.val),
    ← e.sum_comp (fun p : Point L => (X : ℤ[X]) ^ rank p.val)]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, mul_add, add_mul,
    Finset.mul_sum, Finset.sum_mul]
  have stretch (r w d : ℕ) :
      (∑ j : Fin r, (X : ℤ[X]) ^ (w + j.val * d)) = X ^ w * series r d := by
    simp only [series, Finset.mul_sum, pow_add]
  refine congrArg₂ (· + ·) ?_ ?_
  · apply Finset.sum_congr rfl
    intro i _
    have hc (j : Fin (L + 5)) := h.atCorrection (i.val : ℤ) (j.val : ℤ)
      ⟨by omega, by have := i.isLt; omega, by omega, by have := j.isLt; omega⟩
    have hr (j : Fin (L + 5)) : rank (correction L i.val j.val) = 2 * i.val + j.val := by
      change (rho (correction L i.val j.val)).toNat = _
      rw [(hc j).2.2]
      omega
    have hs (j : Fin (L + 5)) : pointStatistic L (correction L i.val j.val) =
        2 * i.val + 4 * j.val := by
      rw [pointStatistic, (hc j).2.1, (hc j).2.2]
      have hh : 2 * (i.val : ℤ) + (j.val : ℤ) - 2 * (i.val : ℤ) = j.val := by omega
      simp only [hh, Int.toNat_natCast]
    change (∑ j : Fin (L + 5), series 4 1 * (X : ℤ[X]) ^ pointStatistic L
        (correction L i.val j.val)) =
      ∑ j : Fin (L + 5), (X : ℤ[X]) ^ rank (correction L i.val j.val) * series 4 (L + 5)
    simp only [hs, hr, ← Finset.mul_sum, ← Finset.sum_mul]
    have h4 : (∑ j : Fin (L + 5), (X : ℤ[X]) ^ (2 * i.val + 4 * j.val)) =
        X ^ (2 * i.val) * series (L + 5) 4 := by
      simpa only [Nat.mul_comm 4] using stretch (L + 5) (2 * i.val) 4
    have h1 : (∑ j : Fin (L + 5), (X : ℤ[X]) ^ (2 * i.val + j.val)) =
        X ^ (2 * i.val) * series (L + 5) 1 := by
      simpa only [Nat.mul_one] using stretch (L + 5) (2 * i.val) 1
    rw [h4, h1, ← mul_assoc, mul_comm (series 4 1), mul_assoc, chainSeries, mul_assoc]
  · apply Finset.sum_congr rfl
    intro a _
    have hr (j : Fin 4) := anchor_rank h a j
    have hs (j : Fin 4) :
        pointStatistic L (a.val j) = rank (a.val 0) + j.val * (L + 5) := by
      rw [pointStatistic, (a.property j).2]
      change rank (a.val 0) + (rank (a.val j) - rank (a.val 0)) * (L + 5) = _
      rw [hr j, Nat.add_sub_cancel_left]
    change (∑ j : Fin 4, series 4 1 * (X : ℤ[X]) ^ pointStatistic L (a.val j)) =
      ∑ j : Fin 4, (X : ℤ[X]) ^ rank (a.val j) * series 4 (L + 5)
    rw [← Finset.mul_sum, ← Finset.sum_mul]
    have rankSum :
        (∑ j : Fin 4, (X : ℤ[X]) ^ rank (a.val j)) =
          ∑ j : Fin 4, (X : ℤ[X]) ^ (rank (a.val 0) + j.val) :=
      Finset.sum_congr rfl (fun j _ => congrArg (fun n : ℕ => (X : ℤ[X]) ^ n) (hr j))
    simp only [hs, rankSum]
    rw [stretch 4 (rank (a.val 0)) (L + 5)]
    have h1 : (∑ j : Fin 4, (X : ℤ[X]) ^ (rank (a.val 0) + j.val)) =
        X ^ rank (a.val 0) * series 4 1 := by
      simpa only [Nat.mul_one] using stretch 4 (rank (a.val 0)) 1
    rw [h1]
    ac_rfl

/-- The Gaussian identity for the direct statistic on every even total at least eight. -/
theorem composition_identity (n : ℕ) (hn : 8 ≤ n) (he : 2 ∣ n) :
    (1 + X + X ^ 2 + X ^ 3) * compositionPolynomial n =
      gauss (n - 1) 3 * (1 + X ^ (n + 1) + X ^ (2 * (n + 1)) + X ^ (3 * (n + 1))) := by
  have h := partition_identity (L := n - 4) (partition _ (by omega) (by omega))
  rw [← gauss_lattice (n - 4), show n - 4 + 3 = n - 1 by omega, show n - 4 + 5 = n + 1 by omega,
    series_four, series_four] at h
  rw [← (compositionEquiv (by omega : 4 ≤ n)).sum_comp
    (fun p : Point (n - 4) => (X : ℤ[X]) ^ pointStatistic (n - 4) p.val)] at h
  change (1 + X ^ 1 + X ^ (2 * 1) + X ^ (3 * 1)) * compositionPolynomial n = _ at h
  simpa only [pow_one, mul_one] using h

end D5.S3.Combinatorics.Compositions.PrellbergFourPartEven
