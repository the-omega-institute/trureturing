/- GID: D5/S3/Combinatorics/Polycubes/GroupedRounding/SevenAxisEndpointProfiles
   generality: I
   mirror-B: none(waiver:covered-by-seven-axis-cutoff-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Polycubes/GroupedRounding/SevenAxisCutoffSix.seven_axis_cutoff_six; instance=D5/S3/Combinatorics/Polycubes/GroupedRounding/SevenAxisEndpointProfiles.codes
   digest: The finite price catalogue yields equal gaps across every comparison in the seven-axis window. -/
import D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisEndpointArithmetic
import D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisCertificateCore
import Batteries.Tactic.OpenPrivate

/-! The finite price catalogue yields equal gaps across every comparison in the seven-axis window. -/

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisCutoffDetails

namespace SevenCatalog

open D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisEndpointArithmetic.Certificate
open private finalCheck eq_terms between real_affine grid_affine real_min_from_endpoints
  grid_max_from_endpoints add_radius from
  D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisEndpointArithmetic

theorem exact_endpoint_difference
    (steps t real₀ real₁ value grid₀ slope : ℤ) (positive : 0 < steps)
    (endpoint : real₁ - real₀ = 4 * (steps * slope))
    (valueAligned : steps * value = between steps t real₀ real₁) :
    value - 4 * (grid₀ + t * slope) = real₀ - 4 * grid₀ := by
  have rend : real₁ = real₀ + 4 * (steps * slope) := by omega
  rw [rend] at valueAligned
  have scaled : steps * value = steps * (real₀ + 4 * (t * slope)) := by
    calc
      _ = between steps t real₀ (real₀ + 4 * (steps * slope)) := valueAligned
      _ = _ := by unfold between; ring
  rw [mul_left_cancel₀ (ne_of_gt positive) scaled]
  ring

theorem endpoint_difference_constant (steps r : ℕ) (size : ℤ)
    (real : Fin 3 → ℤ × ℤ) (grid : Fin 2 → Fin 3 → ℤ × ℤ)
    (ok : finalCheck steps r (r + 4 * steps) size (size * (r / 2 : ℕ)) (size * ((r + 4 * steps) / 2 : ℕ))
      (List.ofFn fun i => priceAt r (real i))
      (List.ofFn fun i => priceAt (r + 4 * steps : ℕ) (real i))
      (List.ofFn fun i => priceAt r (grid 0 i))
      (List.ofFn fun i => priceAt (r + 4 * steps : ℕ) (grid 0 i))
      (List.ofFn fun i => priceAt r (grid 1 i))
      (List.ofFn fun i => priceAt (r + 4 * steps : ℕ) (grid 1 i)) = true)
    (pos : 0 < steps) :
    ∃ gap : ℤ, ∀ t : ℕ, t ≤ steps →
      let radius := r + 4 * t
      let re := fun i => priceAt (radius : ℕ) (real i)
      let gr := fun e i => priceAt (radius : ℕ) (grid e i)
      let a := realBounds size radius (re 0) (re 1) (re 2)
      let b := fun e => gridBounds size (size * (radius / 2 : ℕ)) (gr e 0) (gr e 1) (gr e 2)
      ∃ m z : ℤ, IsLeast (Set.range a) m ∧
        IsGreatest {z : ℤ | ∃ e, ∀ i, 2 * z ≤ b e i} z ∧ m - 4 * z = gap := by
  obtain ⟨m₀, m₁, z₀, slope, lo, hi, ⟨pick, pickLo, pickHi⟩, ⟨achieve, attain⟩, blockage, gap⟩ :=
    eq_terms size (size * (r / 2 : ℕ)) (size * ((r + 4 * steps) / 2 : ℕ))
      (fun i => priceAt r (real i)) (fun i => priceAt (r + 4 * steps : ℕ) (real i))
      (fun e i => priceAt r (grid e i)) (fun e i => priceAt (r + 4 * steps : ℕ) (grid e i)) ok
  classical
  choose block blockLo blockHi using blockage
  refine ⟨m₀-4 * z₀, ?_⟩
  intro t ht radius re gr a b
  have posZ : (0 : ℤ) < steps := by exact_mod_cast pos
  have nonneg : (0 : ℤ) ≤ t := Int.natCast_nonneg t
  have leZ : (t : ℤ) ≤ steps := by exact_mod_cast ht
  have shift (line : ℤ × ℤ) (u : ℤ) :
      priceAt ((r : ℤ) + 4 * u) line = priceAt r line + 4 * line.1 * u := by
    simp [priceAt]
    ring
  have alignedReal (i : Fin 4) :
      (steps : ℤ) * a i =
      between steps t
        (realBounds size r (priceAt r (real 0)) (priceAt r (real 1)) (priceAt r (real 2)) i)
        (realBounds size (r + 4 * steps : ℕ) (priceAt (r + 4 * steps : ℕ) (real 0))
          (priceAt (r + 4 * steps : ℕ) (real 1)) (priceAt (r + 4 * steps : ℕ) (real 2)) i) := by
    simp only [a, re, radius, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, shift]
    exact real_affine _ _ _ _ _ _ _ _ _ _ i
  have alignedGrid (e : Fin 2) (i : Fin 4) :
      (steps : ℤ) * b e i =
      between steps t
        (gridBounds size (size * (r / 2 : ℕ)) (priceAt r (grid e 0))
          (priceAt r (grid e 1)) (priceAt r (grid e 2)) i)
        (gridBounds size (size * ((r + 4 * steps) / 2 : ℕ)) (priceAt (r + 4 * steps : ℕ) (grid e 0))
          (priceAt (r + 4 * steps : ℕ) (grid e 1)) (priceAt (r + 4 * steps : ℕ) (grid e 2)) i) := by
    simp only [b, gr, radius, add_radius, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, shift]
    have cap (u : ℤ) : size * (↑(r / 2) + 2 * u) = size * ↑(r / 2) + 2 * size * u := by ring
    rw [cap, cap]
    exact grid_affine _ _ _ _ _ _ _ _ _ _ i
  obtain ⟨least, value⟩ :=
    real_min_from_endpoints a _ _ m₀ m₁ steps t posZ nonneg leZ alignedReal lo hi pick pickLo pickHi
  refine ⟨a pick, z₀+t * slope, least, ?_, exact_endpoint_difference steps t m₀ m₁ _ z₀ slope posZ gap value⟩
  exact grid_max_from_endpoints b _ _ z₀ slope steps t posZ nonneg leZ alignedGrid achieve block
    (fun i => (attain i).1) (fun i => (attain i).2) blockLo blockHi



def leastBound (bound : Fin 4 → ℤ) : ℤ :=
  (List.ofFn bound).min?.getD 0

theorem leastBound_spec (bound : Fin 4 → ℤ) :
    IsLeast (Set.range bound) (leastBound bound) := by
  unfold leastBound
  cases h : (List.ofFn bound).min? with
  | none =>
    have empty := List.min?_eq_none_iff.mp h
    exact (by simpa using congrArg List.length empty : False).elim
  | some x =>
    have hx := List.min?_eq_some_iff.mp h
    refine ⟨?_, ?_⟩
    · exact List.mem_ofFn.mp hx.1
    · rintro _ ⟨i, rfl⟩
      exact hx.2 _ (List.mem_ofFn.mpr ⟨i, rfl⟩)

def gridMaximum (bound : Fin 2 → Fin 4 → ℤ) : ℤ :=
  max (leastBound (bound 0) / 2) (leastBound (bound 1) / 2)

theorem gridMaximum_spec (bound : Fin 2 → Fin 4 → ℤ) :
    IsGreatest {z : ℤ | ∃ e, ∀ i, 2 * z ≤ bound e i} (gridMaximum bound) := by
  have attain (e : Fin 2) (i : Fin 4) : 2 * (leastBound (bound e) / 2) ≤ bound e i := by
    have low : leastBound (bound e) ≤ bound e i := (leastBound_spec (bound e)).2 ⟨i, rfl⟩
    omega
  have upper (e : Fin 2) (z : ℤ) (fit : ∀ i : Fin 4, 2 * z ≤ bound e i) :
      z ≤ leastBound (bound e) / 2 := by
    obtain ⟨i, eq⟩ := (leastBound_spec (bound e)).1
    have h := fit i
    rw [eq] at h
    omega
  constructor
  · by_cases ordered : leastBound (bound 0) / 2 ≤ leastBound (bound 1) / 2
    · rw [gridMaximum, max_eq_right ordered]
      exact ⟨1, attain 1⟩
    · rw [gridMaximum, max_eq_left (le_of_not_ge ordered)]
      exact ⟨0, attain 0⟩
  · rintro z ⟨e, fit⟩
    have h := upper e z fit
    fin_cases e
    · exact h.trans (le_max_left _ _)
    · exact h.trans (le_max_right _ _)

def profileReal (size : ℤ) (real : Fin 3 → ℤ × ℤ) (r : Nat) : Fin 4 → ℤ :=
  realBounds size r (priceAt r (real 0)) (priceAt r (real 1)) (priceAt r (real 2))

def profileGrid (size : ℤ) (grid : Fin 2 → Fin 3 → ℤ × ℤ)
    (r : Nat) (e : Fin 2) : Fin 4 → ℤ :=
  gridBounds size (size * (r / 2 : Nat)) (priceAt r (grid e 0)) (priceAt r (grid e 1)) (priceAt r (grid e 2))

def profileGap (size : ℤ) (real : Fin 3 → ℤ × ℤ)
    (grid : Fin 2 → Fin 3 → ℤ × ℤ) (r : Nat) : ℤ :=
  (leastBound (profileReal size real r) - 4 * gridMaximum (profileGrid size grid r) - 2) / 4

theorem profile_gap_constant (size : ℤ) (real : Fin 3 → ℤ × ℤ)
    (grid : Fin 2 → Fin 3 → ℤ × ℤ) (start steps : Nat) (positive : 0 < steps)
    (checked : endpointCheck size start steps (List.ofFn real)
      (List.ofFn (grid 0)) (List.ofFn (grid 1)) = true) :
    ∃ gap : ℤ, ∀ t ≤ steps, profileGap size real grid (start + 4*t) = gap := by
  have h := endpoint_difference_constant steps start size real grid
    (by simpa [endpointCheck, List.map_ofFn, Function.comp_def] using checked) positive
  obtain ⟨difference, constant⟩ := h
  refine ⟨(difference - 2) / 4, fun t ht => ?_⟩
  let r := start + 4*t
  obtain ⟨m, z, minima, maxima, eq⟩ := constant t ht
  have em := (leastBound_spec (profileReal size real r)).unique minima
  have ez := (gridMaximum_spec (profileGrid size grid r)).unique maxima
  change (leastBound (profileReal size real r) - 4 * gridMaximum (profileGrid size grid r) - 2) / 4 = _
  rw [em, ez, eq]

theorem profile_window (size : ℤ) (real : Fin 3 → ℤ × ℤ)
    (grid : Fin 2 → Fin 3 → ℤ × ℤ)
    (first : profileGap size real grid 7 = profileGap size real grid 11)
    (run₁ : endpointCheck size 9 66 (List.ofFn real)
      (List.ofFn (grid 0)) (List.ofFn (grid 1)) = true)
    (run₃ : endpointCheck size 11 66 (List.ofFn real)
      (List.ofFn (grid 0)) (List.ofFn (grid 1)) = true)
    (r : Nat) (lower : 6 ≤ r) (upper : r < 32 * 7 + 48) (odd : r % 2 = 1) :
    profileGap size real grid (r + 4) = profileGap size real grid r := by
  by_cases exactFirst : r = 7
  · simpa [exactFirst] using first.symm
  by_cases residue : r % 4 = 1
  · obtain ⟨g, eq⟩ := profile_gap_constant size real grid 9 66 (by decide) run₁
    let t := (r-9)/4
    have hr : r = 9 + 4*t := by dsimp [t]; omega
    have next : r+4 = 9 + 4*(t+1) := by omega
    rw [next, hr, eq _ (by omega), eq _ (by omega)]
  · obtain ⟨g, eq⟩ := profile_gap_constant size real grid 11 66 (by decide) run₃
    let t := (r-11)/4
    have hr : r = 11 + 4*t := by dsimp [t]; omega
    have next : r+4 = 11 + 4*(t+1) := by omega
    rw [next, hr, eq _ (by omega), eq _ (by omega)]


def decodeLine (code : Nat) (place : Nat) : ℤ × ℤ :=
  let value := code / 128^place % 128
  (value / 16, (value % 16 : Nat) - (10 : ℤ))

def sizeOfCode (code : Nat) : ℤ := code / 128^9

def realOfCode (code : Nat) (side : Fin 3) : ℤ × ℤ :=
  decodeLine code (8 - side.val)

def gridOfCode (code : Nat) (layer : Fin 2) (side : Fin 3) : ℤ × ℤ :=
  decodeLine code (5 - (3*layer.val + side.val))

def codeValid (code : Nat) : Bool :=
  let size := sizeOfCode code
  let real := realOfCode code
  let grid := gridOfCode code
  profileGap size real grid 7 == profileGap size real grid 11 &&
    endpointCheck size 9 66 (List.ofFn real) (List.ofFn (grid 0)) (List.ofFn (grid 1)) &&
    endpointCheck size 11 66 (List.ofFn real) (List.ofFn (grid 0)) (List.ofFn (grid 1))

theorem codeValid_sound (code : Nat) (checked : codeValid code = true)
    (r : Nat) (lower : 6 ≤ r) (upper : r < 32*7+48) (odd : r % 2 = 1) :
    profileGap (sizeOfCode code) (realOfCode code) (gridOfCode code) (r + 4) =
      profileGap (sizeOfCode code) (realOfCode code) (gridOfCode code) r := by
  simp only [codeValid, Bool.and_eq_true, beq_iff_eq] at checked
  exact profile_window _ _ _ checked.1.1 checked.1.2 checked.2 r lower upper odd

def codes : List Nat := profileCatalog.toList
theorem all_of_chunks {α : Type} (xs : List α) (valid : α → Bool) (width n : ℕ)
    (tail : xs.drop (width * n) = [])
    (chunks : ∀ i < n, ((xs.drop (width * i)).take width).all valid = true) :
    xs.all valid = true := by
  induction n generalizing xs with
  | zero =>
    have empty : xs = [] := by simpa using tail
    simp [empty]
  | succ n ih =>
    have cut (i : ℕ) : (xs.drop width).drop (width * i) = xs.drop (width * (i + 1)) := by
      rw [List.drop_drop, Nat.mul_add, Nat.mul_one, Nat.add_comm]
    have passedTail : (xs.drop width).all valid = true :=
      ih (xs.drop width) (by rwa [cut]) (fun i hi => by
        rw [cut]
        exact chunks (i + 1) (by omega))
    have first : (xs.take width).all valid = true := by simpa using chunks 0 (by omega)
    calc
      xs.all valid = ((xs.take width ++ xs.drop width).all valid) :=
        congrArg (fun ys => ys.all valid) (List.take_append_drop width xs).symm
      _ = true := by rw [List.all_append, first, passedTail]; rfl


set_option maxRecDepth 8192
set_option maxHeartbeats 80000000
theorem chunk00 : ((codes.drop (64 * 0)).take 64).all codeValid = true := by
  decide +kernel

theorem chunk01 : ((codes.drop (64 * 1)).take 64).all codeValid = true := by
  decide +kernel

theorem chunk02 : ((codes.drop (64 * 2)).take 64).all codeValid = true := by
  decide +kernel

theorem chunk03 : ((codes.drop (64 * 3)).take 64).all codeValid = true := by
  decide +kernel

theorem chunk04 : ((codes.drop (64 * 4)).take 64).all codeValid = true := by
  decide +kernel

theorem chunk05 : ((codes.drop (64 * 5)).take 64).all codeValid = true := by
  decide +kernel

theorem chunk06 : ((codes.drop (64 * 6)).take 64).all codeValid = true := by
  decide +kernel

theorem chunk07 : ((codes.drop (64 * 7)).take 64).all codeValid = true := by
  decide +kernel

theorem chunk08 : ((codes.drop (64 * 8)).take 64).all codeValid = true := by
  decide +kernel

theorem chunk09 : ((codes.drop (64 * 9)).take 64).all codeValid = true := by
  decide +kernel

theorem chunk10 : ((codes.drop (64 * 10)).take 64).all codeValid = true := by
  decide +kernel

theorem chunk11 : ((codes.drop (64 * 11)).take 64).all codeValid = true := by
  decide +kernel

theorem chunk12 : ((codes.drop (64 * 12)).take 64).all codeValid = true := by
  decide +kernel

theorem chunk13 : ((codes.drop (64 * 13)).take 64).all codeValid = true := by
  decide +kernel

theorem chunk14 : ((codes.drop (64 * 14)).take 64).all codeValid = true := by
  decide +kernel

theorem chunk15 : ((codes.drop (64 * 15)).take 64).all codeValid = true := by
  decide +kernel

theorem chunk16 : ((codes.drop (64 * 16)).take 64).all codeValid = true := by
  decide +kernel

theorem chunk17 : ((codes.drop (64 * 17)).take 64).all codeValid = true := by
  decide +kernel

theorem chunk18 : ((codes.drop (64 * 18)).take 64).all codeValid = true := by
  decide +kernel

theorem chunk19 : ((codes.drop (64 * 19)).take 64).all codeValid = true := by
  decide +kernel

theorem chunk20 : ((codes.drop (64 * 20)).take 64).all codeValid = true := by
  decide +kernel

theorem chunk21 : ((codes.drop (64 * 21)).take 64).all codeValid = true := by
  decide +kernel

theorem chunk22 : ((codes.drop (64 * 22)).take 64).all codeValid = true := by
  decide +kernel

theorem chunk23 : ((codes.drop (64 * 23)).take 64).all codeValid = true := by
  decide +kernel

theorem everyCode : codes.all codeValid = true := by
  apply all_of_chunks codes codeValid 64 24
  · decide +kernel
  · intro i bounded
    interval_cases i
    · exact chunk00
    · exact chunk01
    · exact chunk02
    · exact chunk03
    · exact chunk04
    · exact chunk05
    · exact chunk06
    · exact chunk07
    · exact chunk08
    · exact chunk09
    · exact chunk10
    · exact chunk11
    · exact chunk12
    · exact chunk13
    · exact chunk14
    · exact chunk15
    · exact chunk16
    · exact chunk17
    · exact chunk18
    · exact chunk19
    · exact chunk20
    · exact chunk21
    · exact chunk22
    · exact chunk23

theorem catalog_window (code : Nat) (member : code ∈ codes)
    (r : Nat) (lower : 6 ≤ r) (upper : r < 32*7+48) (odd : r % 2 = 1) :
    profileGap (sizeOfCode code) (realOfCode code) (gridOfCode code) (r + 4) =
      profileGap (sizeOfCode code) (realOfCode code) (gridOfCode code) r :=
  codeValid_sound code (List.all_eq_true.mp everyCode code member) r lower upper odd

theorem binary_aux_sound (data : Array Nat) (key : Nat)
    (lo : Fin (data.size + 1)) (hi : Fin data.size) (ordered : lo.val ≤ hi.val)
    (found : Array.binSearchAux (fun a b => decide (a < b)) Option.isSome data key lo hi ordered = true) :
    key ∈ data.toList := by
  rw [Array.binSearchAux] at found
  split at found
  · split at found
    · exact binary_aux_sound data key _ _ _ found
    · contradiction
  · split at found
    · split at found
      · contradiction
      · exact binary_aux_sound data key _ _ _ found
    · rename_i before after
      have joined : key = data[(lo.val + hi.val) / 2]'(by omega) := by
        simp only [decide_eq_true_eq] at before after
        omega
      rw [joined]
      exact Array.getElem_mem_toList _
termination_by hi.val - lo.val

theorem binary_sound (data : Array Nat) (key : Nat)
    (found : data.binSearchContains key (fun a b => decide (a < b)) = true) :
    key ∈ data.toList := by
  unfold Array.binSearchContains at found
  split at found
  · simp only [dite_eq_left (Nat.zero_le _)] at found
    exact binary_aux_sound data key _ _ _ found
  · contradiction


def encode (digits : List Nat) : Nat :=
  digits.foldl (fun acc digit => (acc <<< 7) ||| digit) 0

theorem checked_codes_sound (digits : List Nat)
    (present : codes.toArray.binSearchContains (encode digits) (fun a b => decide (a < b)) = true)
    (r : Nat) (lower : 6 ≤ r) (upper : r < 32*7+48) (odd : r % 2 = 1) :
    profileGap (sizeOfCode (encode digits)) (realOfCode (encode digits)) (gridOfCode (encode digits)) (r+4) =
      profileGap (sizeOfCode (encode digits)) (realOfCode (encode digits)) (gridOfCode (encode digits)) r :=
  catalog_window _ (by simpa using binary_sound codes.toArray (encode digits) present)
    r lower upper odd

end SevenCatalog
end D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisCutoffDetails
