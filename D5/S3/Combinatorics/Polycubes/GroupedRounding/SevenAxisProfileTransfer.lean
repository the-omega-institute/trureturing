/- GID: D5/S3/Combinatorics/Polycubes/GroupedRounding/SevenAxisProfileTransfer
   generality: I
   mirror-B: none(waiver:covered-by-seven-axis-cutoff-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A checked packed profile supplies the finite-window comparison. -/
import D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisPriceEncoding
import D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisPairFold
import D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisRegularPrices
import D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisEndpointProfiles

/-! A checked packed profile supplies the finite-window comparison. -/

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisCutoffDetails

open SevenPriceDigits SevenPairFold
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

namespace SevenProfileLink

private def digits (size : Nat) (key : Fin 3 → Fin 3 → Nat) : List Nat :=
  [size, key 0 0, key 0 1, key 0 2, key 1 0, key 1 1, key 1 2, key 2 0, key 2 1, key 2 2]

private theorem keys_match (packed : Nat) (rows : List Nat) (axis : Fin 7) :
    profile packed rows axis.val =
      digits (popFast (packedGroup packed axis.val))
        (fun layer side => cellKey (127 ^^^ packedGroup packed axis.val) axis.val rows side layer) := by
  unfold profile digits cellKey
  dsimp only
  generalize rowsFold (127 ^^^ packedGroup packed axis.val) axis.val rows
    ((255,255,255),(255,255,255),(255,255,255)) = scores
  obtain ⟨⟨a,b,c⟩,⟨d,e,f⟩,g,h,i⟩ := scores
  rfl

private theorem digits_bounded (size : Nat) (key : Fin 3 → Fin 3 → Nat)
    (sizeBound : size < 128) (keyBound : ∀ layer side, key layer side < 128) :
    ∀ d ∈ digits size key, d < 128 := by
  intro d member
  simp only [digits, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact sizeBound
  all_goals exact keyBound _ _

def decoded (key : Nat) : ℤ × ℤ := (key / 16, (key % 16 : Nat) - (10 : ℤ))

theorem size_matches (size : Nat) (key : Fin 3 → Fin 3 → Nat) (bound : ∀ a b, key a b < 128) :
    SevenCatalog.sizeOfCode (encode (digits size key)) = (size : ℤ) := by
  unfold SevenCatalog.sizeOfCode
  unfold digits
  exact congrArg (fun n : Nat => (n : ℤ))
    (top_digit size [key 0 0, key 0 1, key 0 2, key 1 0, key 1 1, key 1 2, key 2 0, key 2 1, key 2 2]
      (by intro n member; simp only [List.mem_cons, List.not_mem_nil, or_false] at member
          rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact bound _ _))

private theorem decode_matches (size : Nat) (key : Fin 3 → Fin 3 → Nat)
    (sizeBound : size < 128) (keyBound : ∀ layer side, key layer side < 128)
    (layer side : Fin 3) :
    digitOf (encode (digits size key)) (8 - (3 * layer.val + side.val)) = key layer side := by
  have bounded := digits_bounded size key sizeBound keyBound
  have limit : 8 - (3 * layer.val + side.val) < (digits size key).length := by
    apply Nat.lt_of_le_of_lt (Nat.sub_le _ _)
    change 8 < 10
    decide
  rw [numeral_digit _ bounded _ limit]
  fin_cases layer <;> fin_cases side <;> rfl

theorem certified_profile (packed : Nat) (rows : List Nat) (axis : Fin 7)
    (cert : certificate packed rows axis.val = true)
    (sizeBound : popFast (packedGroup packed axis.val) < 128)
    (keyBound : ∀ layer side,
      cellKey (127 ^^^ packedGroup packed axis.val) axis.val rows side layer < 128)
    (r : Nat) (low : 6 ≤ r) (high : r < 32*7+48) (odd : r%2 = 1) :
    let size := popFast (packedGroup packed axis.val)
    let key := fun layer side => cellKey (127 ^^^ packedGroup packed axis.val) axis.val rows side layer
    let real (side : Fin 3) := decoded (key 0 side)
    let grid (e : Fin 2) (side : Fin 3) := decoded (key ⟨e.val+1, by omega⟩ side)
    SevenCatalog.profileGap size real grid (r+4) = SevenCatalog.profileGap size real grid r := by
  intro size key real grid
  let code := encode (digits size key)
  have hit : SevenCatalog.codes.toArray.binSearchContains code (fun a b => decide (a < b)) = true := by
    change SevenCatalog.codes.toArray.binSearchContains
      (encode (digits size key)) (fun a b => decide (a < b)) = true
    rw [← show profile packed rows axis.val = digits size key from keys_match packed rows axis]
    exact cert
  have sizeEq : SevenCatalog.sizeOfCode code = size := size_matches size key keyBound
  have realEq : SevenCatalog.realOfCode code = real := by
    funext i
    change decoded (digitOf code (8 - i.val)) = decoded (key 0 i)
    rw [show 8 - i.val = 8 - (3 * (0 : Fin 3).val + i.val) by simp, decode_matches _ _ sizeBound keyBound]
  have gridEq : SevenCatalog.gridOfCode code = grid := by
    funext e i
    change decoded (digitOf code (5 - (3*e.val+i.val))) = decoded (key _ i)
    have place : 5 - (3 * e.val + i.val) = 8 - (3 * (e.val+1) + i.val) := by omega
    rw [place]
    exact congrArg decoded (decode_matches size key sizeBound keyBound ⟨e.val+1, by omega⟩ i)
  have h := SevenCatalog.checked_codes_sound (digits size key) hit r low high odd
  change SevenCatalog.profileGap (SevenCatalog.sizeOfCode code) (SevenCatalog.realOfCode code)
    (SevenCatalog.gridOfCode code) (r+4) = SevenCatalog.profileGap (SevenCatalog.sizeOfCode code) (SevenCatalog.realOfCode code) (SevenCatalog.gridOfCode code) r at h
  simpa only [sizeEq, realEq, gridEq] using h
end SevenProfileLink
end D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisCutoffDetails
