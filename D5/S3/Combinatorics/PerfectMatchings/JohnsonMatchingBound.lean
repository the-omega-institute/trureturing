/- GID: D5/S3/Combinatorics/PerfectMatchings/JohnsonMatchingBound
   generality: I
   mirror-B: D5/B/S3/Combinatorics/PerfectMatchings/JohnsonMatchingBound
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Positive antitone log-convex kernels bound every perfect matching product by the Pfaffian. -/

import D5.S3.Combinatorics.PerfectMatchings.CrossingDominanceNormalization
import D5.S3.Combinatorics.PerfectMatchings.PfaffianAuthorMatching
import D5.S3.Combinatorics.PerfectMatchings.TwoBoundaryPfaffian

/-! # Johnson's Pfaffian bound for all perfect matchings -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.PerfectMatchings.JohnsonMatchingBound

open D5.S0.Certificates.Combinatorics.DeformedJucysMurphyNoncommutation (P)
open D5.S0.Certificates.Combinatorics.NormalizedPfaffianCount (Pos lowerEndpoints)
open D5.S0.Certificates.IshikawaKoutschanMotzkinPfaffianRefutation (pfaffian)
open CrossingDominanceNormalization PfaffianMatchingOrder

noncomputable section

/-- The skew matrix of the kernel on an increasing coordinate sequence. -/
def kernelSkew {k : ℕ} (f : ℝ → ℝ) (x : Pos k → ℝ) :
    Matrix (Pos k) (Pos k) ℝ :=
  fun i j => if i < j then f (x j - x i) else if j < i then -f (x i - x j) else 0

private theorem rotation_inverse {n : ℕ} (cut : Fin n) (i : Fin n) :
    (rotate n cut.val cut.isLt.le).symm i = i + cut := by
  apply Fin.ext
  change (if i.val < n - cut.val then i.val + cut.val else i.val - (n - cut.val)) =
    (i + cut).val
  rw [Fin.val_add]
  have hi := i.isLt
  have hc := cut.isLt
  split
  · rw [Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_sub_mod (by omega : n ≤ i.val + cut.val),
      Nat.mod_eq_of_lt (by omega)]
    omega

private theorem scale_product {k : ℕ} (w : Matrix (Pos (k + 1)) (Pos (k + 1)) ℝ) :
    (∏ i, endpointScale w i) = ∏ i : Pos k, endpointScale w (interior i) := by
  rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc]
  change endpointScale w 0 *
    ((∏ i : Pos k, endpointScale w (interior i)) * endpointScale w (Fin.last (2 * k + 1))) = _
  simp [endpointScale]

open IntervalPfaffianPolynomial (intervals alpha pad)
open Finset

private def interiorIndex {m t : ℕ} (h : 1 ≤ t ∧ t ≤ m) : Fin m :=
  ⟨t - 1, by omega⟩

private def interiorMatrix {m : ℕ} (A : Fin m → Fin m → ℝ) : Matrix ℕ ℕ ℝ :=
  fun i j => if hi : 1 ≤ i ∧ i ≤ m then
    if hj : 1 ≤ j ∧ j ≤ m then A (interiorIndex hi) (interiorIndex hj) else 0 else 0

private def lastProfile {m : ℕ} (v : Fin m → ℝ) (i : ℕ) : ℝ :=
  if hi : 1 ≤ i ∧ i ≤ m then v (interiorIndex hi) else 0

private theorem interiorMatrix_apply {m : ℕ} (A : Fin m → Fin m → ℝ) (i j : Fin m) :
    interiorMatrix A (i.val + 1) (j.val + 1) = A i j := by
  have hi : 1 ≤ i.val + 1 ∧ i.val + 1 ≤ m := ⟨by omega, i.isLt⟩
  have hj : 1 ≤ j.val + 1 ∧ j.val + 1 ≤ m := ⟨by omega, j.isLt⟩
  have hi' : interiorIndex hi = i := Fin.ext (by simp [interiorIndex])
  have hj' : interiorIndex hj = j := Fin.ext (by simp [interiorIndex])
  rw [interiorMatrix, dite_eq_left hi, dite_eq_left hj, hi', hj']

private theorem lastProfile_apply {m : ℕ} (v : Fin m → ℝ) (i : Fin m) :
    lastProfile v (i.val + 1) = v i := by
  have hi : 1 ≤ i.val + 1 ∧ i.val + 1 ≤ m := ⟨by omega, i.isLt⟩
  have hi' : interiorIndex hi = i := Fin.ext (by simp [interiorIndex])
  rw [lastProfile, dite_eq_left hi, hi']

private theorem lastProfile_step {m : ℕ} (v : Fin m → ℝ) (hpos : ∀ i, 0 ≤ v i)
    (hmono : Monotone v) {j : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m) :
    lastProfile v (j - 1) ≤ lastProfile v j := by
  unfold lastProfile
  rw [dite_eq_left (show 1 ≤ j ∧ j ≤ m from ⟨hj, hjm⟩)]
  by_cases hprev : 1 ≤ j - 1
  · rw [dite_eq_left (show 1 ≤ j - 1 ∧ j - 1 ≤ m from ⟨hprev, by omega⟩)]
    apply hmono
    change j - 1 - 1 ≤ j - 1
    omega
  · rw [dite_eq_right (fun h => hprev h.1)]
    exact hpos _

private theorem alpha_interiorMatrix {m : ℕ} (A : Fin m → Fin m → ℝ)
    {p q : ℕ} (hp : 1 ≤ p) (hpq : p < q) (hq : q ≤ m) :
    alpha m (interiorMatrix A) (p, q) =
      paddedMixedDifference A (interiorIndex ⟨hp, hpq.le.trans hq⟩)
        (interiorIndex ⟨by omega, hq⟩) := by
  let i : Fin m := interiorIndex ⟨hp, hpq.le.trans hq⟩
  let j : Fin m := interiorIndex ⟨by omega, hq⟩
  have hi : i.val + 1 = p := by dsimp [i, interiorIndex]; omega
  have hj : j.val + 1 = q := by dsimp [j, interiorIndex]; omega
  have hbase : pad m (interiorMatrix A) p q = A i j := by
    rw [pad, ite_eq_right (by omega : ¬ (p = 0 ∨ q = m + 1)), ← hi, ← hj, interiorMatrix_apply]
  have hleft (h : 0 < i.val) :
      pad m (interiorMatrix A) (p - 1) q = A ⟨i.val - 1, by omega⟩ j := by
    let prev : Fin m := ⟨i.val - 1, by omega⟩
    have hprev : prev.val + 1 = p - 1 := by dsimp [prev]; omega
    rw [pad, ite_eq_right (by omega : ¬ (p - 1 = 0 ∨ q = m + 1))]
    exact (congrArg₂ (interiorMatrix A) hprev hj).symm.trans (interiorMatrix_apply A prev j)
  have hright (h : j.val + 1 < m) :
      pad m (interiorMatrix A) p (q + 1) = A i ⟨j.val + 1, h⟩ := by
    let next : Fin m := ⟨j.val + 1, h⟩
    have hnext : next.val + 1 = q + 1 := by dsimp [next]; omega
    rw [pad, ite_eq_right (by omega : ¬ (p = 0 ∨ q + 1 = m + 1)), ← hi, ← hnext, interiorMatrix_apply]
  have hdiag (hl : 0 < i.val) (hr : j.val + 1 < m) :
      pad m (interiorMatrix A) (p - 1) (q + 1) =
        A ⟨i.val - 1, by omega⟩ ⟨j.val + 1, hr⟩ := by
    let prev : Fin m := ⟨i.val - 1, by omega⟩
    let next : Fin m := ⟨j.val + 1, hr⟩
    have hprev : prev.val + 1 = p - 1 := by dsimp [prev]; omega
    have hnext : next.val + 1 = q + 1 := by dsimp [next]; omega
    rw [pad, ite_eq_right (by omega : ¬ (p - 1 = 0 ∨ q + 1 = m + 1)),
      ← hprev, ← hnext, interiorMatrix_apply]
  have hzeroRow (h : ¬ 0 < i.val) (t : ℕ) : pad m (interiorMatrix A) (p - 1) t = 0 := by
    simp [pad, show p - 1 = 0 by omega]
  have hzeroCol (h : ¬ j.val + 1 < m) (t : ℕ) : pad m (interiorMatrix A) t (q + 1) = 0 := by
    simp [pad, show q + 1 = m + 1 by omega]
  change pad m (interiorMatrix A) p q - pad m (interiorMatrix A) (p - 1) q -
    pad m (interiorMatrix A) p (q + 1) + pad m (interiorMatrix A) (p - 1) (q + 1) =
    paddedMixedDifference A i j
  rw [hbase, paddedMixedDifference]
  by_cases hl : 0 < i.val
  · rw [dite_eq_left hl, hleft hl]
    by_cases hr : j.val + 1 < m
    · rw [dite_eq_left hr, hright hr, hdiag hl hr]
    · rw [dite_eq_right hr, hzeroCol hr, hzeroCol hr, sub_zero, add_zero]
  · rw [dite_eq_right hl, hzeroRow hl, hzeroRow hl, sub_zero, add_zero]
    by_cases hr : j.val + 1 < m
    · rw [dite_eq_left hr, hright hr]
    · rw [dite_eq_right hr, hzeroCol hr, sub_zero]

private theorem alpha_normalized_nonneg {m : ℕ} (w : Fin (m + 2) → Fin (m + 2) → ℝ)
    (hw : CrossingDominant w) {J : ℕ × ℕ} (hJ : J ∈ intervals m) :
    0 ≤ alpha m (interiorMatrix (B w)) J := by
  obtain ⟨p, q⟩ := J
  simp only [intervals, mem_filter, mem_product, mem_Icc] at hJ
  obtain ⟨⟨⟨hp, hpm⟩, hq, hqm⟩, hpq⟩ := hJ
  rw [alpha_interiorMatrix (B w) hp hpq hqm]
  apply paddedMixedDifference_nonneg w hw
  change p - 1 < q - 1
  omega

private theorem normalized_upper_entries {m : ℕ} (w : Fin (m + 2) → Fin (m + 2) → ℝ)
    (hw : CrossingDominant w) {i j : Fin (m + 2)} (hij : i < j) :
    normalized w i j =
      (if i.val + 1 = 1 then
        (if j.val + 1 = m + 2 then w 0 (Fin.last (m + 1)) else 1)
       else if j.val + 1 = m + 2 then lastProfile (v w) (i.val + 1 - 1)
       else interiorMatrix (B w) (i.val + 1 - 1) (j.val + 1 - 1)) := by
  have hj := j.isLt
  have hlt : i.val < j.val := hij
  have hin (s : Fin (m + 2)) (hs : 0 < s.val) (hsl : s.val < m + 1) :
      ∃ t : Fin m, interior t = s ∧ t.val + 1 = s.val := by
    let t : Fin m := ⟨s.val - 1, by omega⟩
    have ht : t.val + 1 = s.val := by dsimp [t]; omega
    exact ⟨t, Fin.ext ht, ht⟩
  by_cases hi : i.val = 0
  · have hieq : i = 0 := Fin.ext hi
    by_cases hlast : j.val + 1 = m + 2
    · have hjeq : j = Fin.last (m + 1) := Fin.ext (by change j.val = m + 1; omega)
      rw [ite_eq_left (by omega : i.val + 1 = 1), ite_eq_left hlast, hieq, hjeq, normalized_corner]
    · obtain ⟨t, ht, _⟩ := hin j (by omega) (by omega)
      rw [ite_eq_left (by omega : i.val + 1 = 1), ite_eq_right hlast, hieq, ← ht, normalized_first w hw]
  · rw [ite_eq_right (by omega : ¬ i.val + 1 = 1)]
    obtain ⟨s, hs, hsval⟩ := hin i (by omega) (by omega)
    by_cases hlast : j.val + 1 = m + 2
    · have hjeq : j = Fin.last (m + 1) := Fin.ext (by change j.val = m + 1; omega)
      rw [ite_eq_left hlast, ← hs, hjeq, normalized_last,
        show (interior s).val + 1 - 1 = s.val + 1 by rfl, lastProfile_apply]
    · obtain ⟨t, ht, htval⟩ := hin j (by omega) (by omega)
      rw [ite_eq_right hlast, show i.val + 1 - 1 = s.val + 1 by omega,
        show j.val + 1 - 1 = t.val + 1 by omega, ← hs, ← ht, normalized_interior,
        interiorMatrix_apply]


private theorem normalized_border (k : ℕ)
    (w : Matrix (Pos (k + 1)) (Pos (k + 1)) ℝ) (hw : CrossingDominant w) :
    w 0 (Fin.last (2 * k + 1)) * pfaffian (Matrix.of (B w)) ≤
      pfaffian (n := k + 1) (Matrix.of (normalized w)) := by
  let A := interiorMatrix (B w)
  let r := lastProfile (v w)
  let c := w 0 (Fin.last (2 * k + 1))
  have hb := TwoBoundaryPfaffian.bordered_ge_corner (2 * k) A r c (by simp [r, lastProfile])
    (fun _ hJ => alpha_normalized_nonneg w hw hJ)
    (fun _ hj hbound => lastProfile_step (v w) (fun i => (v_pos w hw i).le) (v_monotone w hw) hj hbound)
  have hi : pfaffian (Matrix.of (B w)) =
      IntervalPfaffianPolynomial.pfaffian (Icc 1 (2 * k)) A := by
    rw [← pfaffian_oneBased (k := k) A]
    exact pfaffian_upper_congr _ _ (fun i j _ => (interiorMatrix_apply (B w) i j).symm)
  have hf : pfaffian (n := k + 1) (Matrix.of (normalized w)) =
      IntervalPfaffianPolynomial.pfaffian (Icc 1 (2 * k + 2)) (TwoBoundaryPfaffian.borderedMatrix (2 * k) A r c) := by
    change _ = IntervalPfaffianPolynomial.pfaffian (Icc 1 (2 * (k + 1))) _
    rw [← pfaffian_oneBased (k := k + 1)]
    exact pfaffian_upper_congr (k := k + 1) _ _ (fun _ _ hij => normalized_upper_entries w hw hij)
  rw [hi, hf]
  exact hb

private theorem endpoint_deletion {k : ℕ}
    (w : Matrix (Pos (k + 1)) (Pos (k + 1)) ℝ) (hw : CrossingDominant w) :
    w 0 (Fin.last (2 * k + 1)) * pfaffian (Matrix.of fun i j : Pos k => w (interior i) (interior j)) ≤
      pfaffian w := by
  have hb := show _ from normalized_border k w hw
  let s : Pos k → ℝ := fun i => endpointScale w (interior i)
  have hB : pfaffian (Matrix.of (B w)) =
      (∏ i, s i) * pfaffian (Matrix.of fun i j : Pos k => w (interior i) (interior j)) := by
    rw [← pfaffian_scale s (Matrix.of fun i j : Pos k => w (interior i) (interior j))]
    apply pfaffian_upper_congr
    intro i j _
    simpa [normalized, mul_comm] using (normalized_interior w i j).symm
  have hfull : pfaffian (n := k + 1) (Matrix.of (normalized w)) =
      (∏ i, s i) * pfaffian w := by
    calc
      _ = pfaffian (n := k + 1) (Matrix.of fun i j => endpointScale w i * endpointScale w j * w i j) :=
        pfaffian_upper_congr _ _ (fun i j _ => mul_comm _ _)
      _ = (∏ i, endpointScale w i) * pfaffian w := pfaffian_scale (k := k + 1) (endpointScale w) w
      _ = _ := congrArg (fun t : ℝ => t * pfaffian w) (scale_product w)
  rw [hB, hfull, mul_left_comm] at hb
  exact le_of_mul_le_mul_left hb (Finset.prod_pos fun i _ => endpointScale_pos w hw (interior i))

private theorem adjacent_deletion {k : ℕ}
    (w : Matrix (Pos (k + 1)) (Pos (k + 1)) ℝ) (hw : CrossingDominant w)
    {a b : Pos (k + 1)} (hab : a < b) (hnext : b.val = a.val + 1) :
    w a b * pfaffian (Matrix.of fun i j : Pos k =>
      w (survive a b hab.ne i) (survive a b hab.ne j)) ≤ pfaffian w := by
  let e := rotate (2 * (k + 1)) b.val b.isLt.le
  let r : Matrix (Pos (k + 1)) (Pos (k + 1)) ℝ := Matrix.of fun i j => w (e.symm i) (e.symm j)
  have hr : CrossingDominant r := by
    change CrossingDominant (fun i j => w (e.symm i) (e.symm j))
    simpa only [e, rotation_inverse] using hw.rotate b
  have ha : a.val ≤ 2 * k := by have hb := b.isLt; omega
  let w' : Matrix (Pos k) (Pos k) ℝ := Matrix.of fun i j =>
    w (survive a b hab.ne i) (survive a b hab.ne j)
  have hpf : pfaffian r = pfaffian w := pfaffian_rotate _ _ _ hw.symm
  let er := rotate (2 * k) a.val ha
  have hin (i : Pos k) : e.symm (interior i) = survive a b hab.ne (er.symm i) := by
    apply e.injective
    have h := rotate_adjacent_survive hab hnext (er.symm i)
    change e (survive a b hab.ne (er.symm i)) =
      survive (outerFirst k) (outerLast k) (outerFirst_lt_outerLast k).ne (er (er.symm i)) at h
    rw [e.apply_symm_apply, h, er.apply_symm_apply]
    exact Fin.ext (survive_outer_val i).symm
  have hpf' : pfaffian (Matrix.of fun i j : Pos k => r (interior i) (interior j)) =
      pfaffian w' := by
    have hrot := pfaffian_rotate a.val ha w' (fun i j => hw.symm _ _)
    convert hrot using 2
    ext i j
    simp only [r, w', Matrix.of_apply, hin, er]
  have hcorner : r 0 (Fin.last (2 * k + 1)) = w a b := by
    obtain ⟨hfirst, hlast⟩ := rotate_adjacent_endpoints hnext
    change w (e.symm (outerFirst k)) (e.symm (outerLast k)) = _
    change e b = outerFirst k at hfirst
    change e a = outerLast k at hlast
    rw [← hfirst, ← hlast, e.symm_apply_apply, e.symm_apply_apply]
    exact hw.symm _ _
  simpa only [hcorner, hpf, hpf'] using endpoint_deletion r hr

private theorem empty_pfaffian (w : Matrix (Pos 0) (Pos 0) ℝ) : pfaffian w = 1 := by
  let A : Matrix ℕ ℕ ℝ := 0
  have h := pfaffian_oneBased (k := 0) A
  calc
    _ = pfaffian (Matrix.of fun i j : Pos 0 => A (i.val + 1) (j.val + 1)) :=
      pfaffian_upper_congr _ _ (fun i => Fin.elim0 i)
    _ = _ := h
    _ = 1 := by
      rw [show Icc 1 (2 * 0 : ℕ) = ∅ by decide]
      exact IntervalPfaffianPolynomial.pfaffian_empty A

private theorem all_matchings (k : ℕ)
    (w : Matrix (Pos k) (Pos k) ℝ) (hw : CrossingDominant w) (p : P k) :
    matchingProduct w p ≤ pfaffian w := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero =>
      rw [empty_pfaffian]
      have : IsEmpty (lowerEndpoints p) := ⟨fun i => Fin.elim0 i.val⟩
      unfold matchingProduct
      rw [Fintype.prod_empty]
    | succ k =>
      obtain ⟨q, hq, hpq⟩ := exists_noncrossing_dominating p w
        (fun _ _ hij => (hw.pos hij).le) (fun _ _ _ _ hab hbc hcd => (hw.fourPoint hab hbc hcd).1)
      obtain ⟨a, ha, hgap⟩ := exists_adjacent_of_noncrossing (Nat.succ_pos k) q hq
      let b := q.val a
      have hab : a < b := ha
      have hnext : b.val = a.val + 1 := by
        have hlt : a.val < b.val := hab
        by_contra hne
        have hblt := b.isLt
        let mid : Pos (k + 1) := ⟨a.val + 1, by omega⟩
        exact hgap mid (show a.val < mid.val by dsimp [mid]; omega)
          (show mid.val < b.val by dsimp [mid]; omega)
      let choosePair := containingPairEquiv (k := k) hab.ne
      let p' := choosePair.symm ⟨q, rfl⟩
      have hq' : insertPair hab.ne p' = q :=
        congrArg Subtype.val (choosePair.apply_symm_apply ⟨q, rfl⟩)
      let w' : Matrix (Pos k) (Pos k) ℝ := Matrix.of fun i j =>
        w (survive a b hab.ne i) (survive a b hab.ne j)
      have hw' : CrossingDominant w' := hw.restrict fun _ _ hij => (survive_lt_iff a b hab.ne).2 hij
      calc
        matchingProduct w p ≤ matchingProduct w q := hpq
        _ = w a b * matchingProduct w' p' := by
          rw [← hq']
          exact matchingProduct_insertPair hab p' w
        _ ≤ w a b * pfaffian w' := mul_le_mul_of_nonneg_left
          (ih k (Nat.lt_succ_self k) w' hw' p') (hw.pos hab).le
        _ ≤ pfaffian w := adjacent_deletion w hw hab hnext

/-- The bound holds on every even board and for every perfect matching. -/
theorem johnson_conjecture_7_1 (k : ℕ) (f : ℝ → ℝ)
    (hpos : ∀ t ∈ Set.Ioi (0 : ℝ), 0 < f t)
    (hanti : AntitoneOn f (Set.Ioi 0))
    (hlog : ConvexOn ℝ (Set.Ioi 0) (fun t => Real.log (f t)))
    (x : Pos k → ℝ) (hx : StrictMono x) (p : P k) :
    (∏ a : lowerEndpoints p, f (x (p.val a.val) - x a.val)) ≤ pfaffian (kernelSkew f x) := by
  have hw := kernel_crossingDominant f x hpos hanti hlog hx
  rw [pfaffian_upper_congr (kernelSkew f x) (Matrix.of (kernelWeight f x))
    (fun i j hij => by simp [kernelSkew, hij, kernelWeight_of_lt hx hij])]
  convert all_matchings k (Matrix.of (kernelWeight f x)) hw p using 1
  apply Finset.prod_congr rfl
  intro a _
  exact (kernelWeight_of_lt hx (by simpa [lowerEndpoints] using a.property)).symm

end
end D5.S3.Combinatorics.PerfectMatchings.JohnsonMatchingBound
