/- GID: D5/S3/Combinatorics/SpectralGraph/Blattner/BlattnerSixCertificate
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/Blattner/BlattnerSixCertificate
   mirror-E: none(waiver:consumed-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/SpectralGraph/Blattner/BlattnerSixBoundary.quadratic_false_at_six; instance=D5/S3/Combinatorics/SpectralGraph/Blattner/BlattnerSixBoundary.six_certificate_blocks
   digest: A modular checker tests the remaining residue class at dyadic level six. -/

import D5.S3.Combinatorics.SpectralGraph.Blattner.BlattnerSmallBoundary
import Batteries.Data.Nat.Bitwise.Lemmas
import D5.S3.Combinatorics.SpectralGraph.Blattner.BlattnerCubicCoordinateRows
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

section

namespace BlattnerAffine

/-- Apply a binary matrix given by bit-packed columns to a bit-packed vector. -/
def applyColumns : List ℕ → ℕ → ℕ
  | [], _ => 0
  | c :: cs, x => (if x.testBit 0 then c else 0) ^^^ applyColumns cs (x / 2)

@[simp] theorem applyColumns_zero (cs : List ℕ) : applyColumns cs 0 = 0 := by
  induction cs <;> simp_all [applyColumns]

theorem applyColumns_xor (cs : List ℕ) (x y : ℕ) :
    applyColumns cs (x ^^^ y) = applyColumns cs x ^^^ applyColumns cs y := by
  induction cs generalizing x y with
  | nil => simp [applyColumns]
  | cons c cs ih =>
      simp only [applyColumns, Nat.xor_div_two, ih]
      rw [Nat.testBit_xor]
      rw [show (if x.testBit 0 ^^ y.testBit 0 then c else 0) =
        (if x.testBit 0 then c else 0) ^^^ (if y.testBit 0 then c else 0) by
          cases x.testBit 0 <;> cases y.testBit 0 <;> simp]
      ac_rfl

theorem applyColumns_map (f : ℕ → ℕ) (hf : ∀ x y, f (x ^^^ y) = f x ^^^ f y)
    (h0 : f 0 = 0) (cs : List ℕ) (x : ℕ) :
    applyColumns (cs.map f) x = f (applyColumns cs x) := by
  induction cs generalizing x with
  | nil => simp [applyColumns, h0]
  | cons c cs ih =>
      simp only [List.map_cons, applyColumns, hf, ih]
      cases x.testBit 0 <;> simp [h0]

theorem applyColumns_zip_xor (xs ys : List ℕ) (hlen : xs.length = ys.length) (m : ℕ) :
    applyColumns (List.zipWith Nat.xor xs ys) m = applyColumns xs m ^^^ applyColumns ys m := by
  induction xs generalizing ys m with
  | nil => have h : ys = [] := List.length_eq_zero_iff.mp hlen.symm
           simp [h, applyColumns]
  | cons x xs ih =>
      cases ys with
      | nil => simp at hlen
      | cons y ys =>
          simp only [List.length_cons, Nat.succ.injEq] at hlen
          rw [List.zipWith_cons_cons]
          simp only [applyColumns, ih ys hlen]
          cases m.testBit 0
          · simp
          · simp only [ite_true]
            change ((x ^^^ y) ^^^ _) = _
            ac_rfl

theorem applyColumns_units (n m : ℕ) (hm : m < 2 ^ n) :
    applyColumns ((List.range n).map (fun i => 2 ^ i)) m = m := by
  induction n generalizing m with
  | zero =>
      simp only [pow_zero] at hm
      have hm' : m = 0 := by omega
      simp [hm']
  | succ n ih =>
      have hn : m / 2 < 2 ^ n := by rw [pow_succ] at hm; omega
      have hmul (x y : ℕ) : 2 * (x ^^^ y) = (2 * x) ^^^ (2 * y) := by
        have h (z : ℕ) : 2 * z = z <<< 1 := by rw [Nat.shiftLeft_eq]; omega
        rw [h, h, h, Nat.shiftLeft_xor_distrib]
      have htail :
          (List.range' 1 n).map (fun i => 2 ^ i) =
            ((List.range n).map (fun i => 2 ^ i)).map (2 * ·) := by
        simp only [List.range'_eq_map_range, List.map_map]
        apply List.map_congr_left
        intro i _
        simp [pow_succ, Nat.add_comm, Nat.mul_comm]
      rw [List.range_eq_range', List.range'_succ, List.map_cons, applyColumns, htail,
        applyColumns_map _ hmul (by simp), ih _ hn]
      simp only [pow_zero, Nat.testBit_zero]
      by_cases hodd : m % 2 = 1
      · simp only [hodd, decide_true, ite_true]
        have hq : (1 ^^^ (2 * (m / 2))) / 2 = m / 2 := by
          rw [Nat.xor_div_two]
          simp
        have hp : (1 ^^^ (2 * (m / 2))) % 2 = 1 := by simp
        omega
      · simp [hodd]
        omega

/-- Removing zero columns gives every possible value using a vector with one
bit per remaining column. -/
theorem applyColumns_filter_ne_zero (cs : List ℕ) (x : ℕ) :
    ∃ y < 2 ^ (cs.filter (· != 0)).length,
      applyColumns cs x = applyColumns (cs.filter (· != 0)) y := by
  induction cs generalizing x with
  | nil => exact ⟨0, by decide, rfl⟩
  | cons c cs ih =>
      obtain ⟨y, hy, hval⟩ := ih (x / 2)
      by_cases hc : c = 0
      · exact ⟨y, by simpa [hc] using hy, by simpa [applyColumns, hc] using hval⟩
      · have hcs : (c :: cs).filter (· != 0) = c :: cs.filter (· != 0) := by simp [hc]
        let b := x % 2
        have hb : b < 2 := Nat.mod_lt _ (by decide)
        refine ⟨2 * y + b, ?_, ?_⟩
        · rw [hcs, List.length_cons, pow_succ]
          omega
        · rw [hcs, applyColumns, applyColumns, hval]
          have hq : (2 * y + b) / 2 = y := by omega
          have hb' : (2 * y + b).testBit 0 = x.testBit 0 := by
            simp only [Nat.testBit_zero]
            rw [show (2 * y + b) % 2 = x % 2 by dsimp [b]; omega]
          rw [hq, hb']

/-- A left inverse on the pivot columns gives a certified affine list for the
solutions of a binary linear system. -/
theorem affine_coordinates (cs inv : List ℕ) (base mask : ℕ)
    (hm : mask < 2 ^ cs.length) (hs : base ^^^ applyColumns cs mask = 0) :
    let unit := (List.range cs.length).map (fun i => 2 ^ i)
    let deltas := (List.zipWith Nat.xor unit (cs.map (applyColumns inv))).filter (· != 0)
    ∃ x < 2 ^ deltas.length, mask = applyColumns inv base ^^^ applyColumns deltas x := by
  dsimp
  let unit := (List.range cs.length).map (fun i => 2 ^ i)
  let ker := List.zipWith Nat.xor unit (cs.map (applyColumns inv))
  have hker : applyColumns ker mask = mask ^^^ applyColumns inv base := by
    unfold ker
    rw [applyColumns_zip_xor _ _ (by simp [unit]), applyColumns_map _
      (applyColumns_xor _) (applyColumns_zero _), applyColumns_units _ _ hm]
    have eq : applyColumns cs mask = base := Nat.eq_of_xor_eq_zero hs |>.symm
    rw [eq]
  obtain ⟨x, hx, he⟩ := applyColumns_filter_ne_zero ker mask
  refine ⟨x, hx, ?_⟩
  rw [← he, hker]
  rw [← Nat.xor_assoc, Nat.xor_comm (applyColumns inv base) mask, Nat.xor_assoc,
    Nat.xor_self, Nat.xor_zero]

end BlattnerAffine

end

section

open Polynomial BlattnerContinuants


namespace BlattnerAffine

theorem predict_eq_applyColumns (cs : List ℕ) (base mask : ℕ) :
    BlattnerAffine.boundaryPredict cs base mask = base ^^^ applyColumns cs mask := by
  induction cs generalizing base mask with
  | nil => exact (Nat.xor_zero base).symm
  | cons c cs ih =>
      change BlattnerAffine.boundaryPredict cs
        (if mask.testBit 0 then base ^^^ c else base) (mask / 2) = _
      rw [ih, applyColumns]
      cases mask.testBit 0 <;> simp [Nat.xor_assoc]

def mismatchSix (a : Bool) : ℕ := if a then 214748364 else 1932735283

def baseSix (a : Bool) : ℕ := if a then 28774 else 20548

def columnsSix (a : Bool) : List ℕ := if a then
  [201327620, 150996229, 121635137, 122683472, 160695312, 215287056, 7422224, 7426304, 215814400, 160960768, 123080960, 122032128, 151818240, 201904128, 28672, 28672, 201906176, 151821312, 122033664, 123082496, 160963968, 215816640, 7426400, 7422320, 215289304, 160696476, 122685014, 121636679, 150997257, 201329676]
else
  [67111948, 16780557, 88081219, 89129554, 18091160, 72682904, 5325104, 5329184, 72685952, 17832320, 89395968, 88347136, 17045504, 67131392, 20480, 20480, 67131392, 17046528, 88348160, 89396992, 17833344, 72686016, 5329248, 5325168, 72682968, 18090140, 89130582, 88082247, 16779529, 67111948]

def pivotsSix (a : Bool) : List ℕ := if a then
  [0, 120851256, 53478192, 18874656, 3084, 7549824, 3355392, 1184256, 0, 473088, 208896, 73728, 3276, 32767, 13107, 53484846, 0, 3355896, 816, 209376, 3072, 13132, 51, 53477406, 0, 3355444, 3, 53687090]
else
  [0, 2098936, 7710, 135648, 3084, 13132, 2097408, 0, 7472, 0, 135168, 0, 3276, 0, 13107, 0, 1996, 0, 7680, 0, 4400, 0, 2047, 0, 716, 0, 8191, 0]

def originSix (a : Bool) : ℕ := applyColumns (pivotsSix a) (baseSix a)

def kernelSix (a : Bool) : List ℕ :=
  (List.zipWith Nat.xor ((List.range (columnsSix a).length).map (fun i => 2 ^ i))
    ((columnsSix a).map (applyColumns (pivotsSix a)))).filter (· != 0)

def generatedSix (a : Bool) (x : ℕ) : ℕ :=
  originSix a ^^^ applyColumns (kernelSix a) x

def rawOrigin : ℕ := 1365208833820991713

def rawColumns : List ℕ := [4611545280939065343, 4611474912194904063, 316659348873216, 1715238139729920, 2836740000322560, 5086340791276032, 27023247037956480, 45037370673725760, 81066030262124832, 2025511593349090830, 1881396370947051030, 1593165977682578970, 1016705216923438620, 2305843014045532161]

def evalWord : ℕ → ℕ → ℤ → ℤ → ℤ
  | 0, _, _, q => q
  | n+1, mask, p, q =>
      evalWord n (mask / 2) q (if mask.testBit 0 then q - (2^20)*p else q + (2^20)*p)

def radialCheckSix (x : ℕ) : Bool :=
  let b : ℤ := 2^20
  let z := evalWord 62 (rawOrigin ^^^ applyColumns rawColumns x) 1 1
  decide (|z| < b^3/2 ∨ b^4/2 ≤ |z|)

end BlattnerAffine

end

section

open Polynomial BlattnerContinuants


namespace BlattnerAffine

local notation "sixMismatch" => BlattnerAffine.mismatchSix
local notation "sixGenerated" => BlattnerAffine.generatedSix
local notation "sixRawOrigin" => BlattnerAffine.rawOrigin
local notation "sixRawColumns" => BlattnerAffine.rawColumns
local notation "sixOrigin" => BlattnerAffine.originSix
local notation "sixKernel" => BlattnerAffine.kernelSix
local notation "sixEvalWord" => BlattnerAffine.evalWord
local notation "sixBase" => BlattnerAffine.baseSix
local notation "sixColumns" => BlattnerAffine.columnsSix
local notation "sixPivots" => BlattnerAffine.pivotsSix
local notation "six_predict_eq_applyColumns" => BlattnerAffine.predict_eq_applyColumns

set_option backward.isDefEq.respectTransparency true
set_option maxRecDepth 4096

private theorem six_evalWord_step (n mask : ℕ) (p q : ℤ) :
    sixEvalWord (n+1) mask p q =
      sixEvalWord n (mask / 2) q (if mask.testBit 0 then q - (2^20)*p else q + (2^20)*p) :=
  rfl

private theorem evalWord_correct (s : ℕ → ℤ) (n a mask : ℕ)
    (hs : ∀ j < n, s (a+j) = if mask.testBit j then -1 else 1) :
    sixEvalWord n mask ((signed s 0 a).eval (2^20)) ((signed s 0 (a+1)).eval (2^20)) =
      (signed s 0 (a+n+1)).eval (2^20) := by
  induction n generalizing a mask with
  | zero => rfl
  | succ n ih =>
      have he : (if mask.testBit 0 then (signed s 0 (a+1)).eval (2^20) -
          (2:ℤ)^20 * (signed s 0 a).eval (2^20) else (signed s 0 (a+1)).eval (2^20) +
          (2:ℤ)^20 * (signed s 0 a).eval (2^20)) = (signed s 0 (a+2)).eval (2^20) := by
        rw [signed_step]
        simp only [eval_add, eval_mul, eval_C, eval_X, Nat.zero_add]
        have h₀ := hs 0 (by omega)
        simp only [Nat.add_zero] at h₀
        rw [h₀]
        cases mask.testBit 0 <;> (simp; try ring)
      rw [six_evalWord_step, he]
      have h' := ih (a+1) (mask/2) (fun j hj => by
        rw [show a+1+j = a+(j+1) by omega, hs (j+1) (by omega)]
        rw [show (mask/2).testBit j = mask.testBit (j+1) from Nat.testBit_div_two_pow (n := 1) mask j])
      simpa only [Nat.add_right_comm a 1 n, Nat.add_assoc] using h'

private theorem bound_signed_coeff {s : ℕ → ℤ} (hs : ∀ i, s i = 1 ∨ s i = -1)
    (n d : ℕ) : |(signed s 0 n).coeff d| ≤ (Nat.choose (n-1) d : ℤ) := by
  rw [signed_coeff_eq_sum_matchings]
  have hcard : (matchings n d).card ≤ Nat.choose (n-1) d := by
    rw [← Finset.card_range (n-1), ← Finset.card_powersetCard]
    apply Finset.card_le_card
    intro M hM
    obtain ⟨hc, hsub, _⟩ := (mem_matchings n d M).mp hM
    refine Finset.mem_powersetCard.mpr ⟨fun e he => Finset.mem_range.mpr ?_, hc⟩
    have := hsub e he
    omega
  calc
    _ ≤ ∑ M ∈ matchings n d, |∏ e ∈ M, s (0+e)| := Finset.abs_sum_le_sum_abs ..
    _ = ((matchings n d).card : ℤ) := by
      simp only [Finset.abs_prod]
      have h₁ (e : ℕ) : |s e| = 1 := by rcases hs e with h | h <;> simp [h]
      simp [h₁]
    _ ≤ _ := by exact_mod_cast hcard

private theorem small_packed_cubic (c₁ c₂ c₃ : ℤ)
    (h₁ : |c₁| ≤ 37820) (h₂ : |c₂| ≤ 37820) (h₃ : |c₃| ≤ 37820)
    (h : |1+c₁*2^20+c₂*(2^20)^2+c₃*(2^20)^3| < ((2:ℤ)^20)^3/2 ∨
      ((2:ℤ)^20)^4/2 ≤ |1+c₁*2^20+c₂*(2^20)^2+c₃*(2^20)^3|) : c₃ = 0 := by
  have h₁' := abs_le.mp h₁
  have h₂' := abs_le.mp h₂
  have h₃' := abs_le.mp h₃
  norm_num at h
  rcases h with h | h
  · rw [abs_lt] at h
    omega
  · rw [le_abs] at h
    omega

theorem six_evalWord_from_start (s : ℕ → ℤ) (n mask : ℕ)
    (hs : ∀ e < n, s e = if mask.testBit e then -1 else 1) :
    sixEvalWord n mask 1 1 = (signed s 0 (n+1)).eval (2^20) := by
  simpa only [Nat.zero_add, signed,
    D5.S3.Combinatorics.NarayanaStrip.CiglerStripProductAlgebra.cont.eq_1,
    D5.S3.Combinatorics.NarayanaStrip.CiglerStripProductAlgebra.cont.eq_2, eval_one] using
    evalWord_correct s n 0 mask (fun e he => by simpa only [Nat.zero_add] using hs e he)

private theorem packed_cubic_polynomial (P : ℤ[X]) (hd : P.natDegree ≤ 3)
    (h₀ : P.coeff 0 = 1) (h₁ : |P.coeff 1| ≤ 37820) (h₂ : |P.coeff 2| ≤ 37820)
    (h₃ : |P.coeff 3| ≤ 37820)
    (h : |P.eval (2^20)| < ((2:ℤ)^20)^3 / 2 ∨ ((2:ℤ)^20)^4 / 2 ≤ |P.eval (2^20)|) :
    P.coeff 3 = 0 := by
  have hP : P.eval (2^20) = 1 + P.coeff 1 * (2^20) + P.coeff 2 * (2^20)^2 +
      P.coeff 3 * (2^20)^3 := by
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le hd)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one,
      h₀, pow_one]
  rw [hP] at h
  exact small_packed_cubic _ _ _ h₁ h₂ h₃ h

def SixPackedCheck (z : ℤ) : Prop :=
  |z| < ((2:ℤ)^20)^3 / 2 ∨ ((2:ℤ)^20)^4 / 2 ≤ |z|

instance (z : ℤ) : Decidable (SixPackedCheck z) :=
  inferInstanceAs (Decidable (|z| < ((2:ℤ)^20)^3 / 2 ∨ ((2:ℤ)^20)^4 / 2 ≤ |z|))

theorem packed_signs_sound (s : ℕ → ℤ) (n : ℕ) (P : ℤ[X]) (hP : signed s 0 n = P)
    (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hbound : ∀ d < 4, (Nat.choose (n-1) d : ℤ) ≤ 37820)
    (hev : SixPackedCheck (P.eval (2^20)))
    (hd : P.natDegree ≤ 3) :
    P.coeff 3 = 0 := by
  have h₀ : P.coeff 0 = 1 := by
    rw [← hP]
    exact signed_coeff_zero s 0 n
  have hc (d : ℕ) (hd : d < 4) : |P.coeff d| ≤ 37820 := by
    rw [← hP]
    exact (bound_signed_coeff hs n d).trans (hbound d hd)
  exact packed_cubic_polynomial P hd h₀ (hc 1 (by decide)) (hc 2 (by decide)) (hc 3 (by decide)) hev

theorem packed_signs_sound_from_decide (s : ℕ → ℤ) (n m mask : ℕ) (P : ℤ[X])
    (hm : n+1 = m) (hP : signed s 0 m = P)
    (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hread : ∀ e < n, s e = if mask.testBit e then -1 else 1)
    (hbound : ∀ d < 4, (Nat.choose n d : ℤ) ≤ 37820)
    (hcheck : decide (SixPackedCheck (sixEvalWord n mask 1 1)) = true)
    (hd : P.natDegree ≤ 3) : P.coeff 3 = 0 := by
  have he : sixEvalWord n mask 1 1 = P.eval (2^20) := by
    rw [← hP, ← hm]
    exact six_evalWord_from_start s n mask hread
  have hpoly : SixPackedCheck (P.eval (2^20)) := he ▸ of_decide_eq_true hcheck
  exact packed_signs_sound s m P hP hs (by simpa only [← hm, Nat.add_sub_cancel] using hbound) hpoly hd

end BlattnerAffine

end

section

open Polynomial BlattnerContinuants


namespace BlattnerAffine

local notation "sixMismatch" => BlattnerAffine.mismatchSix
local notation "sixGenerated" => BlattnerAffine.generatedSix
local notation "sixRawOrigin" => BlattnerAffine.rawOrigin
local notation "sixRawColumns" => BlattnerAffine.rawColumns
local notation "sixOrigin" => BlattnerAffine.originSix
local notation "sixKernel" => BlattnerAffine.kernelSix
local notation "sixEvalWord" => BlattnerAffine.evalWord
local notation "sixBase" => BlattnerAffine.baseSix
local notation "sixColumns" => BlattnerAffine.columnsSix
local notation "sixPivots" => BlattnerAffine.pivotsSix
local notation "six_predict_eq_applyColumns" => BlattnerAffine.predict_eq_applyColumns

set_option backward.isDefEq.respectTransparency true
set_option maxRecDepth 4096

private theorem testBit_applyColumns_congr (cs ds : List ℕ) (i j x : ℕ)
    (h : cs.map (fun c => c.testBit i) = ds.map (fun d => d.testBit j)) :
    (applyColumns cs x).testBit i = (applyColumns ds x).testBit j := by
  induction cs generalizing ds x with
  | nil =>
      have hf : ds = [] := List.length_eq_zero_iff.mp (by simpa using (congrArg List.length h).symm)
      simp [hf, applyColumns]
  | cons c cs ih =>
      cases ds with
      | nil => simp at h
      | cons d ds =>
          simp only [List.map_cons, List.cons.injEq] at h
          rw [applyColumns, applyColumns, Nat.testBit_xor, Nat.testBit_xor, ih _ _ h.2]
          cases x.testBit 0 <;> simp [h.1]

private theorem raw_sign (x e : ℕ) (he : e < 62) :
    fiberWord 31 (sixMismatch false).testBit (sixGenerated false x).testBit e =
      if (sixRawOrigin ^^^ applyColumns sixRawColumns x).testBit e then -1 else 1 := by
  let i := if e < 31 then e else 61-e
  have horigin : (sixRawOrigin).testBit e = ((sixOrigin false).testBit i ^^
      (if e < 31 then false else (sixMismatch false).testBit i)) := by
    have hh : ∀ k : Fin 62, (sixRawOrigin).testBit k.val =
        ((sixOrigin false).testBit (if k.val < 31 then k.val else 61-k.val) ^^
          (if k.val < 31 then false else (sixMismatch false).testBit (61-k.val))) := by decide +kernel
    by_cases hb : e < 31 <;> simpa [i, hb] using hh ⟨e, he⟩
  have hcols : (sixRawColumns).map (fun c => c.testBit e) =
      (sixKernel false).map (fun c => c.testBit i) :=
    (show ∀ k : Fin 62, (sixRawColumns).map (fun c => c.testBit k.val) =
      (sixKernel false).map (fun c => c.testBit (if k.val < 31 then k.val else 61-k.val))
      by decide +kernel) ⟨e, he⟩
  rw [Nat.testBit_xor, horigin, testBit_applyColumns_congr _ _ _ _ x hcols]
  have hgen (j : ℕ) : (sixGenerated false x).testBit j =
      ((sixOrigin false).testBit j ^^ (applyColumns (sixKernel false) x).testBit j) :=
    Nat.testBit_xor _ _ _
  by_cases hb : e < 31
  · simp only [fiberWord, fiberBit, hb, i, ite_true, hgen, Bool.xor_false]
  · have hmirror : mirror 31 e = 61-e := rfl
    simp only [fiberWord, fiberBit, hb, ite_false, hmirror, i, hgen]
    rw [Bool.xor_assoc, Bool.xor_assoc,
      Bool.xor_comm (applyColumns (sixKernel false) x |>.testBit (61-e))
        ((sixMismatch false).testBit (61-e))]

private theorem six_coefficient_bounds (d : ℕ) (hd : d < 4) :
    (Nat.choose 62 d : ℤ) ≤ 37820 :=
  (show ∀ k : Fin 4, (Nat.choose 62 k.val : ℤ) ≤ 37820 by decide) ⟨d, hd⟩

private theorem radial_check_eq (x : ℕ) :
    radialCheckSix x = decide
      (SixPackedCheck (sixEvalWord 62 (sixRawOrigin ^^^ applyColumns sixRawColumns x) 1 1)) :=
  rfl

private theorem fiber_sign (h : ℕ) (k z : ℕ → Bool) (i : ℕ) :
    fiberWord h k z i = 1 ∨ fiberWord h k z i = -1 := by
  unfold fiberWord
  split <;> simp

theorem six_check_sound (x : ℕ) (hx : radialCheckSix x = true)
    (P : ℤ[X])
    (hP : P = signed (fiberWord 31 (sixMismatch false).testBit (sixGenerated false x).testBit) 0 63)
    (hd : P.natDegree ≤ 3) : P.coeff 3 = 0 := by
  exact packed_signs_sound_from_decide
    (fiberWord 31 (sixMismatch false).testBit (sixGenerated false x).testBit)
    62 63 (sixRawOrigin ^^^ applyColumns sixRawColumns x) P
    (Eq.refl 63) (Eq.symm hP)
    (fiber_sign 31 (sixMismatch false).testBit (sixGenerated false x).testBit)
    (raw_sign x) six_coefficient_bounds ((radial_check_eq x).symm.trans hx) hd

end BlattnerAffine

end
