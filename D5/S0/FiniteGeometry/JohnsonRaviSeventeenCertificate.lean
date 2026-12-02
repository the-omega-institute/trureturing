/- GID: D5/S0/FiniteGeometry/JohnsonRaviSeventeenCertificate
   generality: G
   mirror-B: D5/B/S0/FiniteGeometry/JohnsonRaviSeventeenCertificate
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S0/FiniteGeometry/JohnsonRaviSeventeenShiftMaximum.result_seventeen; instance=D5/S0/FiniteGeometry/JohnsonRaviSeventeenCertificate.rows
   digest: Checked joint horizontal-deficit and spread bound for the transverse seventeen-shift cases. -/

import D5.S0.FiniteGeometry.JohnsonRaviFifteenShiftMaximum

/-! Finite min-plus certificate for the transverse cases of the seventeen-shift bound. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.SeventeenCertificate

open scoped BigOperators

/-- The six certificates share the same residue and spread coordinates. -/
inductive Profile
  | seven | nine | eleven | thirteen | fifteen | sevenWithoutExceptional
  deriving DecidableEq

private def unreachable : ℕ := 113

/-- Rows are exact spreads 0 through 7, with residues 0 through 26 in each row.
The five ordinary candidates are from the preregistered probe. The sixth
runs the same recurrence with both exceptional occupancy multisets removed.
Entries exceeding the cap are written as 113. -/
def rows : Profile → Array (Array ℕ)
  | .seven => #[
      #[0, 113, 113, 18, 113, 113, 30, 113, 113, 36, 113, 113, 48, 113, 113, 48, 113, 113, 36, 113, 113, 30, 113, 113, 18, 113, 113],
      #[113, 6, 12, 113, 22, 26, 113, 32, 34, 113, 40, 44, 113, 50, 50, 113, 44, 40, 113, 34, 32, 113, 26, 22, 113, 12, 6],
      #[12, 18, 10, 16, 20, 24, 28, 30, 36, 38, 42, 42, 46, 48, 48, 46, 42, 42, 38, 36, 30, 28, 24, 20, 16, 10, 18],
      #[22, 16, 22, 12, 18, 22, 24, 32, 34, 38, 40, 44, 42, 46, 46, 42, 44, 40, 38, 34, 32, 24, 22, 18, 12, 22, 16],
      #[20, 24, 18, 24, 16, 22, 26, 28, 32, 36, 38, 40, 44, 44, 44, 44, 40, 38, 36, 32, 28, 26, 22, 16, 24, 18, 24],
      #[28, 22, 28, 22, 28, 18, 24, 28, 30, 34, 36, 40, 42, 42, 42, 42, 40, 36, 34, 30, 28, 24, 18, 28, 22, 28, 22],
      #[24, 30, 26, 30, 24, 30, 18, 24, 28, 30, 34, 36, 36, 42, 42, 36, 36, 34, 30, 28, 24, 18, 30, 24, 30, 26, 30],
      #[34, 28, 34, 28, 30, 24, 30, 20, 26, 30, 32, 36, 38, 38, 38, 38, 36, 32, 30, 26, 20, 30, 24, 30, 28, 34, 28]]
  | .nine => #[
      #[0, 113, 113, 24, 113, 113, 42, 113, 113, 54, 113, 113, 60, 113, 113, 60, 113, 113, 54, 113, 113, 42, 113, 113, 24, 113, 113],
      #[113, 8, 16, 113, 30, 36, 113, 46, 50, 113, 56, 58, 113, 60, 60, 113, 58, 56, 113, 50, 46, 113, 36, 30, 113, 16, 8],
      #[16, 24, 14, 22, 28, 34, 40, 44, 48, 52, 54, 56, 58, 58, 58, 58, 56, 54, 52, 48, 44, 40, 34, 28, 22, 14, 24],
      #[30, 22, 30, 18, 26, 32, 36, 42, 46, 48, 52, 54, 54, 56, 56, 54, 54, 52, 48, 46, 42, 36, 32, 26, 18, 30, 22],
      #[28, 34, 26, 34, 20, 28, 34, 36, 40, 46, 46, 48, 52, 50, 50, 52, 48, 46, 46, 40, 36, 34, 28, 20, 34, 26, 34],
      #[40, 32, 36, 28, 36, 20, 28, 34, 34, 40, 40, 42, 46, 44, 44, 46, 42, 40, 40, 34, 34, 28, 20, 36, 28, 36, 32],
      #[36, 42, 34, 36, 28, 36, 18, 26, 32, 30, 36, 38, 36, 40, 40, 36, 38, 36, 30, 32, 26, 18, 36, 28, 36, 34, 42],
      #[46, 38, 42, 34, 34, 26, 34, 14, 22, 28, 24, 30, 34, 28, 28, 34, 30, 24, 28, 22, 14, 34, 26, 34, 34, 42, 38]]
  | .eleven => #[
      #[0, 113, 113, 30, 113, 113, 54, 113, 113, 72, 113, 113, 84, 113, 113, 84, 113, 113, 72, 113, 113, 54, 113, 113, 30, 113, 113],
      #[113, 10, 20, 113, 38, 46, 113, 60, 66, 113, 76, 80, 113, 86, 86, 113, 80, 76, 113, 66, 60, 113, 46, 38, 113, 20, 10],
      #[20, 30, 18, 28, 36, 44, 52, 58, 64, 70, 74, 78, 82, 84, 84, 82, 78, 74, 70, 64, 58, 52, 44, 36, 28, 18, 30],
      #[38, 28, 38, 24, 34, 42, 48, 56, 62, 66, 72, 76, 78, 82, 82, 78, 76, 72, 66, 62, 56, 48, 42, 34, 24, 38, 28],
      #[36, 44, 34, 44, 28, 38, 46, 50, 56, 64, 66, 70, 76, 76, 76, 76, 70, 66, 64, 56, 50, 46, 38, 28, 44, 34, 44],
      #[52, 42, 48, 38, 48, 30, 40, 48, 50, 58, 60, 64, 70, 70, 70, 70, 64, 60, 58, 50, 48, 40, 30, 48, 38, 48, 42],
      #[48, 56, 46, 50, 40, 50, 30, 40, 48, 48, 56, 60, 60, 66, 66, 60, 60, 56, 48, 48, 40, 30, 50, 40, 50, 46, 56],
      #[62, 52, 58, 48, 50, 40, 50, 28, 38, 46, 44, 52, 58, 54, 54, 58, 52, 44, 46, 38, 28, 50, 40, 50, 48, 58, 52]]
  | .thirteen => #[
      #[0, 113, 113, 36, 113, 113, 66, 113, 113, 90, 113, 113, 108, 113, 113, 108, 113, 113, 90, 113, 113, 66, 113, 113, 36, 113, 113],
      #[113, 12, 24, 113, 46, 56, 113, 74, 82, 113, 96, 102, 113, 112, 112, 113, 102, 96, 113, 82, 74, 113, 56, 46, 113, 24, 12],
      #[24, 36, 22, 34, 44, 54, 64, 72, 80, 88, 94, 100, 106, 110, 110, 106, 100, 94, 88, 80, 72, 64, 54, 44, 34, 22, 36],
      #[46, 34, 46, 30, 42, 52, 60, 70, 78, 84, 92, 98, 102, 108, 108, 102, 98, 92, 84, 78, 70, 60, 52, 42, 30, 46, 34],
      #[44, 54, 42, 54, 36, 48, 58, 64, 72, 82, 86, 92, 100, 102, 102, 100, 92, 86, 82, 72, 64, 58, 48, 36, 54, 42, 54],
      #[64, 52, 60, 48, 60, 40, 52, 62, 66, 76, 80, 86, 94, 96, 96, 94, 86, 80, 76, 66, 62, 52, 40, 60, 48, 60, 52],
      #[60, 70, 58, 64, 52, 64, 42, 54, 64, 66, 76, 82, 84, 92, 92, 84, 82, 76, 66, 64, 54, 42, 64, 52, 64, 58, 70],
      #[78, 66, 74, 62, 66, 54, 66, 42, 54, 64, 64, 74, 82, 80, 80, 82, 74, 64, 64, 54, 42, 66, 54, 66, 62, 74, 66]]
  | .fifteen => #[
      #[0, 113, 113, 42, 113, 113, 78, 113, 113, 108, 113, 113, 113, 113, 113, 113, 113, 113, 108, 113, 113, 78, 113, 113, 42, 113, 113],
      #[113, 14, 28, 113, 54, 66, 113, 88, 98, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 98, 88, 113, 66, 54, 113, 28, 14],
      #[28, 42, 26, 40, 52, 64, 76, 86, 96, 106, 113, 113, 113, 113, 113, 113, 113, 113, 106, 96, 86, 76, 64, 52, 40, 26, 42],
      #[54, 40, 54, 36, 50, 62, 72, 84, 94, 102, 112, 113, 113, 113, 113, 113, 113, 112, 102, 94, 84, 72, 62, 50, 36, 54, 40],
      #[52, 64, 50, 64, 44, 58, 70, 78, 88, 100, 106, 113, 113, 113, 113, 113, 113, 106, 100, 88, 78, 70, 58, 44, 64, 50, 64],
      #[76, 62, 72, 58, 72, 50, 64, 76, 82, 94, 100, 108, 113, 113, 113, 113, 108, 100, 94, 82, 76, 64, 50, 72, 58, 72, 62],
      #[72, 84, 70, 78, 64, 78, 54, 68, 80, 84, 96, 104, 108, 113, 113, 108, 104, 96, 84, 80, 68, 54, 78, 64, 78, 70, 84],
      #[94, 80, 90, 76, 82, 68, 82, 56, 70, 82, 84, 96, 106, 106, 106, 106, 96, 84, 82, 70, 56, 82, 68, 82, 76, 90, 80]]
  | .sevenWithoutExceptional => #[
      #[0, 113, 113, 18, 113, 113, 30, 113, 113, 36, 113, 113, 48, 113, 113, 48, 113, 113, 36, 113, 113, 30, 113, 113, 18, 113, 113],
      #[113, 6, 12, 113, 22, 26, 113, 32, 34, 113, 40, 44, 113, 50, 50, 113, 44, 40, 113, 34, 32, 113, 26, 22, 113, 12, 6],
      #[12, 18, 10, 16, 20, 24, 28, 30, 36, 38, 42, 42, 46, 48, 48, 46, 42, 42, 38, 36, 30, 28, 24, 20, 16, 10, 18],
      #[22, 16, 22, 12, 18, 22, 28, 32, 34, 38, 40, 44, 42, 46, 46, 42, 44, 40, 38, 34, 32, 28, 22, 18, 12, 22, 16],
      #[20, 24, 18, 24, 16, 22, 26, 28, 32, 36, 38, 40, 44, 44, 44, 44, 40, 38, 36, 32, 28, 26, 22, 16, 24, 18, 24],
      #[28, 22, 28, 22, 28, 18, 24, 28, 30, 34, 36, 40, 42, 42, 42, 42, 40, 36, 34, 30, 28, 24, 18, 28, 22, 28, 22],
      #[24, 30, 26, 30, 24, 30, 18, 24, 28, 30, 34, 36, 36, 42, 42, 36, 36, 34, 30, 28, 24, 18, 30, 24, 30, 26, 30],
      #[34, 28, 34, 28, 30, 24, 30, 20, 26, 30, 32, 36, 38, 38, 38, 38, 36, 32, 30, 26, 20, 30, 24, 30, 28, 34, 28]]

/-- Capped min-plus lower potential on a residue and an exact spread. -/
private def M (s : Profile) (r : ZMod 27) (f : ℕ) : ℕ :=
  ((rows s).getD f #[]).getD r.val unreachable

/-- The cube lower bound available for a horizontal set of size `s`. -/
def horizontal (s m : ℕ) : ℕ :=
  match s with
  | 7 => independentTripleDeficit (m : ZMod 27)
  | 9 => deficitNine (m : ZMod 9)
  | 11 => elevenDeficit (m : ZMod 27)
  | 13 => thirteenProfile (m : ZMod 27)
  | 15 => fifteenDeficit (m : ZMod 27)
  | _ => 0

private def Profile.shiftCount : Profile → ℕ
  | .seven | .sevenWithoutExceptional => 7
  | .nine => 9
  | .eleven => 11
  | .thirteen => 13
  | .fifteen => 15

/-- The two occupancy multisets, in any order. -/
def Exceptional (a b c : Fin 28) : Prop :=
  (a = 0 ∧ b = 3 ∧ c = 3) ∨ (a = 3 ∧ b = 0 ∧ c = 3) ∨
  (a = 3 ∧ b = 3 ∧ c = 0) ∨
  (a = 27 ∧ b = 24 ∧ c = 24) ∨ (a = 24 ∧ b = 27 ∧ c = 24) ∨
  (a = 24 ∧ b = 24 ∧ c = 27)

instance (a b c : Fin 28) : Decidable (Exceptional a b c) :=
  by unfold Exceptional; infer_instance

/-- Residue of the total occupancy of a triple of parallel cubes. -/
def tripleResidue (a b c : Fin 28) : ZMod 27 :=
  (a.val + b.val + c.val : ℕ)

/-- Horizontal lower bound summed over the three parallel cubes. -/
def tripleHorizontal (s : ℕ) (a b c : Fin 28) : ℕ :=
  horizontal s a.val + horizontal s b.val + horizontal s c.val

private theorem all_range {n : ℕ} {p : ℕ → Bool}
    (check : (List.range n).all p = true) (i : ℕ) (hi : i < n) : p i = true :=
  List.all_eq_true.mp check i (List.mem_range.mpr hi)

private def localCheck (s : Profile) (a b c : ℕ) : Bool :=
  if ha : a < 28 then
    if hb : b < 28 then
      if hc : c < 28 then
        let a : Fin 28 := ⟨a, ha⟩
        let b : Fin 28 := ⟨b, hb⟩
        let c : Fin 28 := ⟨c, hc⟩
        decide (spread a.val b.val c.val ≤ 7 →
          (s = .sevenWithoutExceptional → ¬ Exceptional a b c) →
          M s (tripleResidue a b c) (spread a.val b.val c.val) ≤
            tripleHorizontal s.shiftCount a b c)
      else false
    else false
  else false

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem local_checked (s : Profile) :
    ((List.range 28).all fun a => (List.range 28).all fun b =>
      (List.range 28).all (localCheck s a b)) = true := by
  cases s <;> decide +kernel

/-- The potential is bounded by the available horizontal bound of a cube triple. -/
private theorem M_le_horizontal (s : Profile) (a b c : Fin 28)
    (hf : spread a.val b.val c.val ≤ 7)
    (hlocal : s = .sevenWithoutExceptional → ¬ Exceptional a b c) :
    M s (tripleResidue a b c) (spread a.val b.val c.val) ≤ tripleHorizontal s.shiftCount a b c := by
  have h := all_range (all_range (all_range (local_checked s) a.val a.isLt) b.val b.isLt)
    c.val c.isLt
  simp only [localCheck, dite_eq_left a.isLt, dite_eq_left b.isLt, dite_eq_left c.isLt,
    decide_eq_true_eq] at h
  exact h hf hlocal

private def compositionCheck (s : Profile) (f g a b : ℕ) : Bool :=
  decide (f + g ≤ 7 →
    M s ((a : ZMod 27) + (b : ZMod 27)) (f + g) ≤ M s a f + M s b g)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem composition_checked (s : Profile) :
    ((List.range 8).all fun f => (List.range 8).all fun g =>
      (List.range 27).all fun a => (List.range 27).all (compositionCheck s f g a)) = true := by
  cases s <;> decide +kernel

/-- The potential is subadditive for valid sums of exact spreads. -/
private theorem M_add_le (s : Profile) (r t : ZMod 27) (f g : ℕ) (hfg : f + g ≤ 7) :
    M s (r + t) (f + g) ≤ M s r f + M s t g := by
  have h := all_range (all_range
      (all_range (all_range (composition_checked s) f (by omega)) g (by omega))
      r.val (ZMod.val_lt r)) t.val (ZMod.val_lt t)
  have hle := of_decide_eq_true h hfg
  simpa only [ZMod.natCast_zmod_val] using hle

/-- The target deficit for seventeen shifts. -/
def seventeenDeficit (r : ZMod 27) : ℕ :=
  17 * r.val + 10 * omittedMin r.val - r.val ^ 2

private theorem M_zero (s : Profile) : M s 0 0 = 0 := by
  cases s <;> decide +kernel

/-- Composition across any finite set of outer fibers with total spread at most seven. -/
private theorem M_sum_le {ι : Type*} (I : Finset ι) (a b c : ι → Fin 28) (s : Profile)
    (hf : (∑ i ∈ I, spread (a i).val (b i).val (c i).val) ≤ 7)
    (hlocal : ∀ i ∈ I, s = .sevenWithoutExceptional → ¬ Exceptional (a i) (b i) (c i)) :
    M s (∑ i ∈ I, tripleResidue (a i) (b i) (c i))
        (∑ i ∈ I, spread (a i).val (b i).val (c i).val) ≤
      ∑ i ∈ I, tripleHorizontal s.shiftCount (a i) (b i) (c i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty, M_zero] using (Nat.le_refl 0)
  | @insert i I hi ih =>
    simp only [Finset.sum_insert hi] at hf ⊢
    have hiBound := M_le_horizontal s (a i) (b i) (c i) (by omega)
      (hlocal i (Finset.mem_insert_self i I))
    have hIBound := ih (by omega) (fun j hj => hlocal j (Finset.mem_insert_of_mem hj))
    exact (M_add_le s _ _ _ _ hf).trans (Nat.add_le_add hiBound hIBound)

private def strictCheck (s : Profile) (r : ZMod 27) (q f : ℕ) : Bool :=
  let k := cyclicDistance r
  let h := M s r f
  decide ((s = .nine → k ≤ 6) → q ≤ min k 9 - 2 → f ≤ q →
    h ≤ (s.shiftCount - 1) * q → h + (17 - s.shiftCount) * q < seventeenDeficit r →
    s = .seven ∧ k = 6 ∧ q = 4)

private theorem strict_checked (s : Profile) (hs : s ≠ .sevenWithoutExceptional) :
    ((List.range 27).all fun r => (List.range 8).all fun q =>
      (List.range 8).all (strictCheck s r q)) = true := by
  cases s <;> first | (exact (hs rfl).elim) | (decide +kernel)

private theorem strict_case (s : Profile) (r : ZMod 27) (q f : ℕ)
    (hs : s ≠ .sevenWithoutExceptional)
    (hnine : s = .nine → cyclicDistance r ≤ 6)
    (hq : q ≤ min (cyclicDistance r) 9 - 2) (hf : f ≤ q)
    (hh : M s r f ≤ (s.shiftCount - 1) * q)
    (hstrict : M s r f + (17 - s.shiftCount) * q < seventeenDeficit r) :
    s = .seven ∧ cyclicDistance r = 6 ∧ q = 4 ∧ f = 3 ∧ M s r f = 24 := by
  have hq8 : q < 8 := by omega
  have h := all_range (all_range (all_range (strict_checked s hs) r.val (ZMod.val_lt r))
    q hq8) f (by omega)
  simp only [strictCheck, ZMod.natCast_zmod_val, decide_eq_true_eq] at h
  obtain ⟨rfl, hd, rfl⟩ := h hnine hq hf hh hstrict
  have exactSeven := (by decide +kernel : ∀ (r : ZMod 27) (f : Fin 5),
    cyclicDistance r = 6 → M .seven r f.val ≤ 24 → f.val = 3 ∧ M .seven r f.val = 24)
  exact ⟨rfl, hd, rfl, exactSeven r ⟨f, by omega⟩ hd hh⟩

private def exclusionCheck (r : ZMod 27) (f : ℕ) : Bool :=
  decide (cyclicDistance r = 6 → 24 < M .sevenWithoutExceptional r f)

private theorem exclusion_checked :
    ((List.range 27).all fun r => (List.range 5).all (exclusionCheck r)) = true := by
  decide +kernel

private theorem M_exclusion (r : ZMod 27) (f : ℕ)
    (hr : cyclicDistance r = 6) (hf : f ≤ 4) : 24 < M .sevenWithoutExceptional r f := by
  have h := all_range (all_range exclusion_checked r.val (ZMod.val_lt r)) f (by omega)
  simp only [exclusionCheck, ZMod.natCast_zmod_val, decide_eq_true_eq] at h
  exact h hr

private theorem profile_of_shiftCount (s : ℕ) (hs : s = 7 ∨ s = 9 ∨ s = 11 ∨ s = 13 ∨ s = 15) :
    ∃ p : Profile, p ≠ .sevenWithoutExceptional ∧ p.shiftCount = s := by
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact ⟨.seven, by decide, rfl⟩
  · exact ⟨.nine, by decide, rfl⟩
  · exact ⟨.eleven, by decide, rfl⟩
  · exact ⟨.thirteen, by decide, rfl⟩
  · exact ⟨.fifteen, by decide, rfl⟩

/-- A strict transverse deficit with these budgets fixes the horizontal deficit and total
spread and requires an exceptional outer fiber. -/
theorem strict_deficit_forces_exceptional {ι : Type*}
    (I : Finset ι) (a b c : ι → Fin 28) (s q h f : ℕ) (r : ZMod 27)
    (hs : s = 7 ∨ s = 9 ∨ s = 11 ∨ s = 13 ∨ s = 15)
    (hr : (∑ i ∈ I, tripleResidue (a i) (b i) (c i)) = r)
    (hh : (∑ i ∈ I, tripleHorizontal s (a i) (b i) (c i)) ≤ h)
    (hf : (∑ i ∈ I, spread (a i).val (b i).val (c i).val) ≤ f)
    (hnine : s = 9 → cyclicDistance r ≤ 6)
    (hq : q ≤ min (cyclicDistance r) 9 - 2)
    (hhq : h ≤ (s - 1) * q) (hfq : f ≤ q)
    (hstrict : h + (17 - s) * q < seventeenDeficit r) :
    s = 7 ∧ cyclicDistance r = 6 ∧ q = 4 ∧ h = 24 ∧
      (∑ i ∈ I, spread (a i).val (b i).val (c i).val) = 3 ∧
      ∃ i ∈ I, Exceptional (a i) (b i) (c i) := by
  let totalSpread := ∑ i ∈ I, spread (a i).val (b i).val (c i).val
  have hSpread : totalSpread ≤ q := hf.trans hfq
  have hSeven : totalSpread ≤ 7 := by omega
  obtain ⟨p, hp, hps⟩ := profile_of_shiftCount s hs
  have hM := M_sum_le I a b c p hSeven (fun _ _ h => (hp h).elim)
  rw [hr, hps] at hM
  have hM' : M p r totalSpread ≤ h := hM.trans hh
  have hpNine : p = .nine → cyclicDistance r ≤ 6 := by
    rintro rfl
    exact hnine hps.symm
  obtain ⟨rfl, hd, rfl, hSpreadExact, hPotential⟩ := strict_case p r q totalSpread hp hpNine hq hSpread
    (hM'.trans (by simpa only [hps] using hhq))
    ((Nat.add_le_add_right hM' _).trans_lt (by simpa only [hps] using hstrict))
  have hs7 : s = 7 := hps.symm
  have h24 : h ≤ 24 := by simpa [hs7] using hhq
  rw [hPotential] at hM'
  refine ⟨hs7, hd, rfl, Nat.le_antisymm h24 hM', hSpreadExact, ?_⟩
  by_contra hnone
  have hFiltered := M_sum_le I a b c .sevenWithoutExceptional hSeven
    (fun i hi _ he => hnone ⟨i, hi, he⟩)
  rw [hr, show Profile.shiftCount .sevenWithoutExceptional = s from hs7.symm] at hFiltered
  exact (not_lt_of_ge ((hFiltered.trans hh).trans h24)) (M_exclusion r totalSpread hd hSpread)

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.SeventeenCertificate
