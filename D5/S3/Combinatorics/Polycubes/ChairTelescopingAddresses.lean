/- GID: D5/S3/Combinatorics/Polycubes/ChairTelescopingAddresses
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/ChairTelescopingAddresses
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Nested bare-chair subdivision gives a unique finite voxel address. -/

import D5.S3.Combinatorics.Polycubes.BareChair
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Basic

/-! A finite voxel address from repeated subdivision of the bare three-dimensional chair. -/

set_option autoImplicit false

namespace ChairTelescopingAddresses

abbrev Digit := Fin 3 → Bool
abbrev Point := Fin 3 → ℤ

def inBox (side : ℤ) (p : Point) : Prop :=
  ∀ i, 0 ≤ p i ∧ p i < side

def octant (half : ℤ) (p : Point) : Digit :=
  fun i => decide (half ≤ p i)

def cell (half : ℤ) (notch : Digit) (p : Point) : Prop :=
  inBox (2 * half) p ∧ octant half p ≠ notch

def centered (quarter : ℤ) (p : Point) : Prop :=
  ∀ i, quarter ≤ p i ∧ p i < 3 * quarter

def step (notch digit : Digit) : Digit :=
  if digit = notch then notch else fun i => !(digit i)

def place (quarter : ℤ) (notch digit : Digit) (u : Point) : Point :=
  if digit = notch then fun i => quarter + u i
  else fun i => (if digit i then 2 * quarter else 0) + u i

private theorem translated_center (quarter : ℤ) (u : Point) :
    centered quarter (fun i => quarter + u i) ↔ inBox (2 * quarter) u := by
  constructor <;> intro h i <;> specialize h i <;> dsimp at h ⊢ <;> omega

private theorem center_octant (quarter : ℤ) (u : Point) :
    octant (2 * quarter) (fun i => quarter + u i) = octant quarter u := by
  funext i
  unfold octant
  congr 1
  exact propext (by dsimp; omega)

private theorem outer_octant {quarter : ℤ} {u : Point} (digit : Digit)
    (h : inBox (2 * quarter) u) :
    octant (2 * quarter) (fun i => (if digit i then 2 * quarter else 0) + u i) = digit := by
  funext i
  have hui := h i
  unfold octant
  cases hd : digit i <;> simp [hd] <;> omega

private theorem outer_center_iff {quarter : ℤ} {u : Point} (digit : Digit)
    (h : inBox (2 * quarter) u) :
    centered quarter (fun i => (if digit i then 2 * quarter else 0) + u i) ↔
      octant quarter u = fun i => !(digit i) := by
  constructor
  · intro hm
    funext i
    have hmi := hm i
    have hui := h i
    unfold octant
    cases hd : digit i <;> simp [hd] at hmi ⊢ <;> omega
  · intro hm i
    have hmi := congrFun hm i
    have hui := h i
    unfold octant at hmi
    cases hd : digit i <;> simp [hd] at hmi ⊢ <;> omega

/-- Every local child point gives a point in the parent, with the advertised owner test. -/
private theorem placed_child {quarter : ℤ} (notch digit : Digit)
    (u : Point) (hu : cell quarter (step notch digit) u) :
    cell (2 * quarter) notch (place quarter notch digit u) ∧
      (centered quarter (place quarter notch digit u) ↔ digit = notch) ∧
      (digit ≠ notch → octant (2 * quarter) (place quarter notch digit u) = digit) := by
  rcases hu with ⟨inside, allowed⟩
  by_cases same : digit = notch
  · simp only [step, place, ite_eq_left same] at allowed ⊢
    refine ⟨⟨?_, ?_⟩, ⟨fun _ => same, fun _ => (translated_center quarter u).2 inside⟩,
      fun h => (h same).elim⟩
    · intro i
      have hi := inside i
      dsimp
      omega
    · rw [center_octant]
      exact allowed
  · simp only [step, place, ite_eq_right same] at allowed ⊢
    have hot := outer_octant digit inside
    refine ⟨⟨?_, hot.trans_ne same⟩, ?_, fun _ => hot⟩
    · intro i
      have hi := inside i
      cases hd : digit i <;> simp [hd] <;> omega
    · constructor
      · intro hmid
        exact (allowed ((outer_center_iff digit inside).1 hmid)).elim
      · intro contradiction
        exact (same contradiction).elim

def tuple (p : Point) : ℤ × ℤ × ℤ := (p 0, p 1, p 2)

def orient (side : ℤ) (notch : Digit) (p : Point) : Point :=
  fun i => if notch i then p i else side - 1 - p i

private theorem orient_involutive (side : ℤ) (notch : Digit) (p : Point) :
    orient side notch (orient side notch p) = p := by
  funext i
  unfold orient
  split <;> simp_all

private theorem orient_mem (half : ℤ) (notch : Digit) (p : Point) :
    cell half notch p ↔ BareChair.cell half (tuple (orient (2 * half) notch p)) := by
  have bounds : ∀ i, (0 ≤ orient (2 * half) notch p i ∧ orient (2 * half) notch p i < 2 * half) ↔
      (0 ≤ p i ∧ p i < 2 * half) := by
    intro i
    simp only [orient]
    split <;> omega
  have threshold : ∀ i, half ≤ orient (2 * half) notch p i ↔ octant half p i = notch i := by
    intro i
    unfold orient octant
    cases notch i
    · simp
      omega
    · simp
  unfold cell BareChair.cell tuple
  constructor
  · rintro ⟨box, denied⟩
    refine ⟨(bounds 0).2 (box 0), (bounds 1).2 (box 1), (bounds 2).2 (box 2), ?_⟩
    rintro ⟨h₀,h₁,h₂⟩
    apply denied
    funext i
    have h : (i = 0) ∨ (i = 1) ∨ (i = 2) := by omega
    rcases h with rfl | rfl | rfl
    · exact (threshold 0).1 h₀
    · exact (threshold 1).1 h₁
    · exact (threshold 2).1 h₂
  · rintro ⟨h₀,h₁,h₂,denied⟩
    constructor
    · intro i
      have h : (i = 0) ∨ (i = 1) ∨ (i = 2) := by omega
      rcases h with rfl | rfl | rfl
      · exact (bounds 0).1 h₀
      · exact (bounds 1).1 h₁
      · exact (bounds 2).1 h₂
    · intro eq
      apply denied
      exact ⟨(threshold 0).2 (congrFun eq 0), (threshold 1).2 (congrFun eq 1),
        (threshold 2).2 (congrFun eq 2)⟩

def relabel (notch digit : Digit) : Digit :=
  fun i => decide (digit i = notch i)

def bitWeight (d : Digit) : ℕ :=
  (if d 0 then 1 else 0) + (if d 1 then 2 else 0) + (if d 2 then 4 else 0)

def digitCode (d : Digit) : Fin 8 := ⟨bitWeight d, by
  unfold bitWeight
  split <;> split <;> split <;> omega⟩

private theorem digitCode_center (notch digit : Digit) :
    (digitCode (relabel notch digit)).val = 7 ↔ digit = notch := by
  have all (d : Digit) : (digitCode d).val = 7 ↔ ∀ i, d i = true := by
    have h (i : Fin 3) : (i = 0) ∨ (i = 1) ∨ (i = 2) := by omega
    have recog : (∀ i, d i = true) ↔ d 0 = true ∧ d 1 = true ∧ d 2 = true := by
      refine ⟨fun f => ⟨f 0,f 1,f 2⟩, ?_⟩
      rintro ⟨a,b,c⟩ i
      rcases h i with rfl | rfl | rfl <;> assumption
    rw [recog]
    change bitWeight d = 7 ↔ _
    unfold bitWeight
    cases h0 : d 0 <;> cases h1 : d 1 <;> cases h2 : d 2 <;> simp_all
  rw [all]
  simp [relabel, funext_iff]

private theorem relabel_axis (notch digit : Bool) (q x : ℤ) :
    (if notch then ((if digit then 2 * q else 0) + x) else
      4 * q - 1 - ((if digit then 2 * q else 0) + x)) =
    (if digit = notch then 4 * q - 1 - (if !digit then x else 2 * q - 1 - x) else
      if !digit then x else 2 * q - 1 - x) := by
  cases notch <;> cases digit <;> simp <;> omega

private theorem digitCode_bits (d : Digit) :
    let k : ℤ := (digitCode d).val
    (k % 2 = 0 ↔ d 0 = false) ∧
    ((k / 2) % 2 = 0 ↔ d 1 = false) ∧
    (k / 4 = 0 ↔ d 2 = false) := by
  cases h0 : d 0 <;> cases h1 : d 1 <;> cases h2 : d 2 <;>
    simp [digitCode, bitWeight, h0, h1, h2]

private theorem orient_place (q : ℤ) (notch digit : Digit) (u : Point) :
    tuple (orient (4 * q) notch (place q notch digit u)) =
      BareChair.place q (digitCode (relabel notch digit))
        (tuple (orient (2 * q) (step notch digit) u)) := by
  by_cases h : digit = notch
  · have i := (digitCode_center notch digit).mpr h
    simp only [BareChair.place, ite_eq_left i, step, place, ite_eq_left h, tuple, orient]
    apply Prod.ext
    · cases notch 0 <;> simp_all <;> omega
    · apply Prod.ext
      · cases notch 1 <;> simp_all <;> omega
      · cases notch 2 <;> simp_all <;> omega
  · have hi := fun i => h ((digitCode_center notch digit).mp i)
    obtain ⟨b0,b1,b2⟩ := digitCode_bits (relabel notch digit)
    simp only [BareChair.place, ite_eq_right hi, place, step, tuple, orient]
    simp only [ite_eq_right h, b0,b1,b2, relabel, decide_eq_false_iff_not]
    apply Prod.ext
    · rw [ite_not]
      exact relabel_axis (notch 0) (digit 0) q (u 0)
    · apply Prod.ext
      · simpa only [Prod.snd, Prod.fst, ite_not] using relabel_axis (notch 1) (digit 1) q (u 1)
      · simpa only [Prod.snd, ite_not] using relabel_axis (notch 2) (digit 2) q (u 2)

private theorem tuple_injective : Function.Injective tuple := by
  intro p q eq
  funext i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hi with rfl | rfl | rfl
  · exact congrArg Prod.fst eq
  · exact congrArg (fun t => t.2.1) eq
  · exact congrArg (fun t => t.2.2) eq

private def untuple (p : ℤ × ℤ × ℤ) : Point := Fin.cases p.1 (Fin.cases p.2.1 (fun _ => p.2.2))

private theorem tuple_untuple (p : ℤ × ℤ × ℤ) : tuple (untuple p) = p := by
  rcases p with ⟨x,y,z⟩
  rfl

private theorem relabel_involutive (notch digit : Digit) :
    relabel notch (relabel notch digit) = digit := by
  funext i
  unfold relabel
  cases notch i <;> cases digit i <;> rfl

private theorem digitCode_injective : Function.Injective digitCode := by
  intro a b eq
  obtain ⟨ax,ay,az⟩ := digitCode_bits a
  obtain ⟨bx,by₁,bz⟩ := digitCode_bits b
  rw [eq] at ax ay az
  funext i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hi with rfl | rfl | rfl
  · have same := ax.symm.trans bx
    cases ha : a 0 <;> cases hb : b 0 <;> simp [ha, hb] at same ⊢
  · have same := ay.symm.trans by₁
    cases ha : a 1 <;> cases hb : b 1 <;> simp [ha, hb] at same ⊢
  · have same := az.symm.trans bz
    cases ha : a 2 <;> cases hb : b 2 <;> simp [ha, hb] at same ⊢

private def decodeDigit (i : Fin 8) : Digit :=
  Fin.cases (decide (i.val % 2 = 1))
    (Fin.cases (decide (i.val / 2 % 2 = 1)) (fun _ => decide (i.val / 4 = 1)))

private theorem digitCode_decode (i : Fin 8) : digitCode (decodeDigit i) = i := by
  apply Fin.ext
  change (if decide (i.val % 2 = 1) then 1 else 0) +
    (if decide (i.val / 2 % 2 = 1) then 2 else 0) +
    (if decide (i.val / 4 = 1) then 4 else 0) = i.val
  have h := i.isLt
  simp only [decide_eq_true_eq]
  split <;> split <;> split <;> omega

private theorem oriented_tuple_injective (s : ℤ) (d : Digit) :
    Function.Injective (fun u => tuple (orient s d u)) := by
  intro a b h
  have eq := congrArg (orient s d) (tuple_injective h)
  simpa only [orient_involutive] using eq

private def mapOwner (q : ℤ) (notch : Digit) (a : Digit × Point) : Fin 8 × (ℤ × ℤ × ℤ) :=
  (digitCode (relabel notch a.1), tuple (orient (2 * q) (step notch a.1) a.2))

private def inverseOwner (q : ℤ) (notch : Digit) (a : Fin 8 × (ℤ × ℤ × ℤ)) : Digit × Point :=
  let d := relabel notch (decodeDigit a.1)
  (d, orient (2 * q) (step notch d) (untuple a.2))

private theorem mapOwner_right_inv (q : ℤ) (notch : Digit) (a : Fin 8 × (ℤ × ℤ × ℤ)) :
    mapOwner q notch (inverseOwner q notch a) = a := by
  apply Prod.ext
  · simp [mapOwner, inverseOwner, relabel_involutive, digitCode_decode]
  · simp [mapOwner, inverseOwner, orient_involutive, tuple_untuple]

private theorem mapOwner_injective (q : ℤ) (notch : Digit) : Function.Injective (mapOwner q notch) := by
  intro a b eq
  have d := digitCode_injective (congrArg Prod.fst eq)
  have same : a.1 = b.1 := by
    have h := congrArg (relabel notch) d
    simpa only [relabel_involutive] using h
  apply Prod.ext same
  have other := congrArg Prod.snd eq
  change tuple (orient (2 * q) (step notch a.1) a.2) =
    tuple (orient (2 * q) (step notch b.1) b.2) at other
  rw [same] at other
  exact oriented_tuple_injective _ _ other

/-- The frozen bare-chair subdivision transports to each translated notch orientation. -/
private theorem unique_owner {q : ℤ} (notch : Digit) (p : Point) (hp : cell (2 * q) notch p) :
    ∃! a : Digit × Point, cell q (step notch a.1) a.2 ∧ place q notch a.1 a.2 = p := by
  let parent := tuple (orient (4 * q) notch p)
  have parent_mem : BareChair.cell (2 * q) parent := by
    simpa only [parent, show 2 * (2 * q) = 4 * q by omega] using (orient_mem (2 * q) notch p).mp hp
  have bridge (a : Digit × Point) :
      (cell q (step notch a.1) a.2 ∧ place q notch a.1 a.2 = p) ↔
      BareChair.cell q (mapOwner q notch a).2 ∧
        BareChair.place q (mapOwner q notch a).1 (mapOwner q notch a).2 = parent := by
    change (_ ∧ _) ↔ BareChair.cell q (tuple (orient (2 * q) (step notch a.1) a.2)) ∧
      BareChair.place q (digitCode (relabel notch a.1))
        (tuple (orient (2 * q) (step notch a.1) a.2)) = parent
    rw [← orient_mem, ← orient_place]
    exact and_congr_right fun _ => ⟨congrArg (fun u => tuple (orient (4 * q) notch u)),
      fun eq => oriented_tuple_injective (4 * q) notch eq⟩
  obtain ⟨owner, ho, unique⟩ := (BareChair.subdivision q parent).mp parent_mem
  let a := inverseOwner q notch owner
  have aowner : mapOwner q notch a = owner := mapOwner_right_inv q notch owner
  refine ⟨a, (bridge _).mpr (aowner ▸ ho), ?_⟩
  intro other h
  apply mapOwner_injective q notch
  exact (unique _ ((bridge _).mp h)).trans aowner.symm

abbrev Digits (n : ℕ) := Fin (n + 1) → Digit

def tail {n : ℕ} (path : Digits (n + 1)) : Digits n := fun i => path i.succ

def leafPoint (d : Digit) : Point := fun i => if d i then 1 else 0

def valid : (n : ℕ) → Digit → Digits n → Prop
  | 0, notch, path => path 0 ≠ notch
  | n + 1, notch, path => valid n (step notch (path 0)) (tail path)

def decode : (n : ℕ) → Digit → Digits n → Point
  | 0, _, path => leafPoint (path 0)
  | n + 1, notch, path =>
      place (2 ^ n) notch (path 0) (decode n (step notch (path 0)) (tail path))

private theorem leafPoint_box (digit : Digit) : inBox 2 (leafPoint digit) := by
  intro i
  unfold leafPoint
  split <;> omega

private theorem leafPoint_octant (digit : Digit) : octant 1 (leafPoint digit) = digit := by
  funext i
  unfold octant leafPoint
  cases digit i <;> decide

private theorem leafPoint_inverse {p : Point} (hp : inBox 2 p) :
    leafPoint (octant 1 p) = p := by
  funext i
  unfold leafPoint octant
  have hi := hp i
  by_cases h : 1 ≤ p i <;> simp [h] <;> omega

/-- The decoded point stays inside the chair whenever the last digit avoids its local notch. -/
private theorem decode_mem : ∀ (n : ℕ) (notch : Digit) (path : Digits n),
    valid n notch path → cell (2 ^ n) notch (decode n notch path)
  | 0, notch, path, h => by
      change cell 1 notch (leafPoint (path 0))
      constructor
      · exact leafPoint_box _
      · simpa only [leafPoint_octant, valid] using h
  | n + 1, notch, path, h => by
      rw [decode, Int.pow_succ']
      exact (placed_child notch (path 0) _ (decode_mem n _ (tail path) h)).1

/-- The exact translation and local-orientation recursion gives each chair point one valid word. -/
private theorem unique_word : ∀ (n : ℕ) (notch : Digit) (p : Point),
    cell (2 ^ n) notch p → ∃! path : Digits n, valid n notch path ∧ decode n notch path = p
  | 0, notch, p, hp => by
      change inBox 2 p ∧ octant 1 p ≠ notch at hp
      refine ⟨fun _ => octant 1 p, ⟨hp.2, leafPoint_inverse hp.1⟩, ?_⟩
      intro other h
      have mask := congrArg (octant 1) h.2
      change octant 1 (leafPoint (other 0)) = octant 1 p at mask
      rw [leafPoint_octant] at mask
      funext i
      obtain rfl : i = 0 := Fin.eq_zero i
      exact mask
  | n + 1, notch, p, hp => by
      rw [Int.pow_succ'] at hp
      obtain ⟨⟨digit, u⟩, ⟨hu, placed⟩, owns⟩ := unique_owner notch p hp
      obtain ⟨rest, ⟨hr, decoded⟩, suffix⟩ := unique_word n (step notch digit) u hu
      let path : Digits (n + 1) := Fin.cases digit rest
      have hd : path 0 = digit := rfl
      have ht : tail path = rest := by
        funext i
        rfl
      have pathValid : valid (n + 1) notch path := by
        rw [valid, hd, ht]
        exact hr
      refine ⟨path, ⟨pathValid, by rw [decode, hd, ht, decoded, placed]⟩, ?_⟩
      intro other h
      let next := decode n (step notch (other 0)) (tail other)
      have owned : (other 0, next) = (digit, u) := by
        apply owns
        exact ⟨decode_mem n _ _ h.1, h.2⟩
      have hDigit : other 0 = digit := congrArg Prod.fst owned
      have hTail : tail other = rest := by
        apply suffix
        have h2 := congrArg Prod.snd owned
        change decode n (step notch (other 0)) (tail other) = u at h2
        have h1 : valid n (step notch (other 0)) (tail other) := h.1
        rw [hDigit] at h1 h2
        exact ⟨h1, h2⟩
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact hDigit.trans hd.symm
      · change tail other j = tail path j
        rw [hTail, ht]

/-- Update the notch along a prefix read from the most significant digit. -/
def terminalNotch : (n : ℕ) → Digit → (Fin n → Digit) → Digit
  | 0, notch, _ => notch
  | n + 1, notch, path => terminalNotch n (step notch (path 0)) (fun i => path i.succ)

/-- The one excluded leaf digit is determined by the preceding digits. -/
private theorem valid_iff_last : ∀ (n : ℕ) (notch : Digit) (path : Digits n),
    valid n notch path ↔ path (Fin.last n) ≠ terminalNotch n notch (Fin.init path)
  | 0, _, _ => Iff.rfl
  | n + 1, notch, path => by
      change valid n (step notch (path 0)) (tail path) ↔
        path (Fin.last (n+1)) ≠ terminalNotch n (step notch (path 0))
          (fun i => (Fin.init path) i.succ)
      rw [valid_iff_last n]
      rfl

/-- Invalid outer-chair words are uniquely repaired by dropping their forced last digit. -/
def invalidPrefix (n : ℕ) (notch : Digit) :
    {path : Digits n // ¬ valid n notch path} ≃ (Fin n → Digit) where
  toFun path := Fin.init path.val
  invFun wordHead := ⟨Fin.snoc wordHead (terminalNotch n notch wordHead), by
    rw [valid_iff_last, Fin.snoc_last, Fin.init_snoc]
    exact fun h => h rfl⟩
  left_inv path := by
    apply Subtype.ext
    have eq : path.val (Fin.last n) = terminalNotch n notch (Fin.init path.val) :=
      Decidable.not_not.mp (fun h => path.property ((valid_iff_last n notch path.val).mpr h))
    change Fin.snoc (Fin.init path.val) (terminalNotch n notch (Fin.init path.val)) = path.val
    rw [← eq, Fin.snoc_init_self]
  right_inv wordHead := Fin.init_snoc _ _

abbrev topNotch : Digit := fun _ => true

private theorem inBox_corner_split (half : ℤ) (p : Point) (hp : inBox (2 * half) p) :
    cell half topNotch p ↔ ¬ ∀ i, half ≤ p i := by
  show (inBox (2 * half) p ∧ octant half p ≠ fun _ => true) ↔ _
  rw [and_iff_right hp]
  constructor
  · intro different all
    apply different
    funext i
    simp [octant, all]
  · intro notAll same
    apply notAll
    intro i
    have hi := congrFun same i
    simpa [octant] using hi

private theorem translate_corner (half : ℤ) (p : Point) :
    inBox half p → inBox (2 * half) (fun i => half + p i) := by
  intro box i
  have hp := box i
  dsimp
  omega

private theorem untranslate_corner (half : ℤ) (p : Point) :
    inBox (2 * half) p → (∀ i, half ≤ p i) → inBox half (fun i => p i - half) := by
  intro box above i
  have hp := box i
  have hi := above i
  dsimp
  omega

instance instDecidableValid (n : ℕ) (notch : Digit) (path : Digits n) :
    Decidable (valid n notch path) :=
  match n, notch, path with
  | 0, notch, path => inferInstanceAs (Decidable (path 0 ≠ notch))
  | n + 1, notch, path => instDecidableValid n (step notch (path 0)) (tail path)

/-- Full-cube decoding peels the corner exactly when the last digit hits its local notch. -/
def cubeDecode : (n : ℕ) → Digits n → Point
  | 0, path => leafPoint (path 0)
  | n + 1, path =>
      if valid (n + 1) topNotch path then decode (n + 1) topNotch path
      else fun i => 2 ^ (n + 1) + cubeDecode n (Fin.init path) i

/-- At every finite depth, the shell and corner rule maps every word inside the cube. -/
private theorem cubeDecode_mem : ∀ (n : ℕ) (path : Digits n),
    inBox (2 * 2 ^ n) (cubeDecode n path)
  | 0, path => leafPoint_box _
  | n + 1, path => by
      classical
      by_cases h : valid (n+1) topNotch path
      · rw [cubeDecode, ite_eq_left h]
        exact (decode_mem (n+1) topNotch path h).1
      · rw [cubeDecode, ite_eq_right h]
        exact translate_corner _ _ (by rw [Int.pow_succ']; exact cubeDecode_mem n (Fin.init path))

/-- Every voxel in the cube has a unique word under the telescoping shell rule. -/
private theorem cube_unique_word : ∀ (n : ℕ) (p : Point),
    inBox (2 * 2 ^ n) p → ∃! path : Digits n, cubeDecode n path = p
  | 0, p, hp => by
      have hbase : inBox 2 p := hp
      refine ⟨fun _ => octant 1 p, leafPoint_inverse hbase, ?_⟩
      intro other h
      have mask := congrArg (octant 1) h
      change octant 1 (leafPoint (other 0)) = octant 1 p at mask
      rw [leafPoint_octant] at mask
      funext i
      obtain rfl : i = 0 := Fin.eq_zero i
      exact mask
  | n + 1, p, hp => by
      classical
      let half : ℤ := 2 ^ (n + 1)
      by_cases outer : cell half topNotch p
      · obtain ⟨w, ⟨hw, dec⟩, unique⟩ := unique_word (n+1) topNotch p outer
        refine ⟨w, ?_, ?_⟩
        · show cubeDecode (n+1) w = p
          rw [cubeDecode, ite_eq_left hw, dec]
        · intro other hd
          by_cases hv : valid (n+1) topNotch other
          · apply unique
            rw [cubeDecode, ite_eq_left hv] at hd
            exact ⟨hv, hd⟩
          · rw [cubeDecode, ite_eq_right hv] at hd
            have hAbove (i : Fin 3) : half ≤ p i := by
              have b := cubeDecode_mem n (Fin.init other) i
              have hEq := congrFun hd i
              change half + cubeDecode n (Fin.init other) i = p i at hEq
              omega
            exact ((inBox_corner_split half p hp).mp outer hAbove).elim
      · have above : ∀ i, half ≤ p i := Classical.not_not.mp (fun h =>
          outer ((inBox_corner_split half p hp).mpr h))
        let sub : Point := fun i => p i - half
        have subBox : inBox (2 * 2 ^ n) sub := by
          rw [← Int.pow_succ']
          exact untranslate_corner half p hp above
        obtain ⟨wordHead, unplaced, unique⟩ := cube_unique_word n sub subBox
        let w := (invalidPrefix (n+1) topNotch).symm wordHead
        have hPrefix : Fin.init w.val = wordHead := (invalidPrefix (n+1) topNotch).right_inv wordHead
        refine ⟨w.val, ?_, ?_⟩
        · show cubeDecode (n+1) w.val = p
          rw [cubeDecode, ite_eq_right w.property, hPrefix, unplaced]
          funext i
          change half + (p i - half) = p i
          omega
        · intro other hd
          have hv : ¬ valid (n+1) topNotch other := by
            intro validOther
            have hmem := decode_mem (n+1) topNotch other validOther
            rw [cubeDecode, ite_eq_left validOther] at hd
            exact outer (hd ▸ hmem)
          have prefixEq : Fin.init other = wordHead := by
            apply unique
            funext i
            rw [cubeDecode, ite_eq_right hv] at hd
            have hEq := congrFun hd i
            change half + cubeDecode n (Fin.init other) i = p i at hEq
            change cubeDecode n (Fin.init other) i = p i - half
            omega
          have same : (⟨other, hv⟩ : {p : Digits (n+1) // ¬ valid (n+1) topNotch p}) = w :=
            (invalidPrefix (n+1) topNotch).injective (prefixEq.trans hPrefix.symm)
          exact congrArg Subtype.val same

end ChairTelescopingAddresses

namespace ChairTelescopingAddresses.Packing
abbrev Digit := Fin 3 → Bool
abbrev Path := Fin 20 → Digit

def addressBit (k : Fin 20) (i : Fin 3) : Fin 60 :=
  ⟨3 * (19 - k.val) + i.val, by omega⟩

def payloadBit (path : Path) (j : Fin 60) : Bool :=
  path ⟨19 - j.val / 3, by omega⟩ ⟨j.val % 3, by omega⟩

def packPayload (path : Path) : BitVec 60 :=
  (BitVec.ofBoolListLE (List.ofFn (payloadBit path))).cast List.length_ofFn

private theorem get_pack (path : Path) (j : Nat) (hj : j < 60) :
    (packPayload path)[j] = payloadBit path ⟨j,hj⟩ := by
  rw [packPayload, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hj)]
  simp only [Option.getD_some]
  exact List.getElem_ofFn _

def unpackPayload (payload : BitVec 60) : Path :=
  fun k i => payload[(addressBit k i).val]

private theorem get_packPayload (path : Path) (k : Fin 20) (i : Fin 3) :
    (packPayload path)[(addressBit k i).val] = path k i := by
  rw [get_pack]
  unfold payloadBit
  have hk : (⟨19 - (addressBit k i).val / 3, by
      have := (addressBit k i).isLt
      omega⟩ : Fin 20) = k := by
    apply Fin.ext
    dsimp [addressBit]
    omega
  have hi : (⟨(addressBit k i).val % 3, by omega⟩ : Fin 3) = i := by
    apply Fin.ext
    dsimp [addressBit]
    omega
  simp only [hk, hi]

private theorem unpack_pack (path : Path) : unpackPayload (packPayload path) = path := by
  funext k i
  exact get_packPayload path k i

private theorem pack_unpack (payload : BitVec 60) : packPayload (unpackPayload payload) = payload := by
  apply BitVec.eq_of_getElem_eq
  intro j hj
  rw [get_pack]
  unfold payloadBit
  unfold unpackPayload addressBit
  have index : 3 * (19 - (19 - j / 3)) + j % 3 = j := by omega
  simp [index]

def address (header : BitVec 4) (path : Path) : BitVec 64 :=
  header ++ packPayload path

private theorem address_unpack (header : BitVec 4) (path : Path) :
    (address header path).extractLsb' 60 4 = header ∧
      unpackPayload ((address header path).extractLsb' 0 60) = path := by
  unfold address
  rw [BitVec.extractLsb'_append_eq_left, BitVec.extractLsb'_append_eq_right, unpack_pack]
  exact ⟨rfl, rfl⟩

private theorem address_pack (word : BitVec 64) :
    address (word.extractLsb' 60 4) (unpackPayload (word.extractLsb' 0 60)) = word := by
  unfold address
  rw [pack_unpack]
  exact BitVec.extractLsb'_append_extractLsb'

end ChairTelescopingAddresses.Packing

namespace ChairTelescopingAddresses

open Packing (unpackPayload)

def decodeAddress (word : BitVec 64) : Point :=
  cubeDecode 19 (unpackPayload (word.extractLsb' 0 60))

private theorem decodeAddress_mem (word : BitVec 64) : inBox (2 ^ 20) (decodeAddress word) :=
  cubeDecode_mem 19 (unpackPayload (word.extractLsb' 0 60))

theorem unique_address (header : BitVec 4) (p : Point) (hp : inBox (2 ^ 20) p) :
    ∃! word : BitVec 64, word.extractLsb' 60 4 = header ∧ decodeAddress word = p := by
  obtain ⟨path, hpath, unique⟩ := cube_unique_word 19 p hp
  let word := ChairTelescopingAddresses.Packing.address header path
  obtain ⟨header_eq, payload_eq⟩ := ChairTelescopingAddresses.Packing.address_unpack header path
  refine ⟨word, ⟨header_eq, ?_⟩, ?_⟩
  · exact (congrArg (cubeDecode 19) payload_eq).trans hpath
  · rintro other ⟨hh, hd⟩
    have he := unique _ hd
    calc
      other = ChairTelescopingAddresses.Packing.address (other.extractLsb' 60 4)
          (unpackPayload (other.extractLsb' 0 60)) :=
        (ChairTelescopingAddresses.Packing.address_pack other).symm
      _ = word := by rw [hh, he]

end ChairTelescopingAddresses
