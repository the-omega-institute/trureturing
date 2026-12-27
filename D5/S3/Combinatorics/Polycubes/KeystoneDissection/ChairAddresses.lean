/- GID: D5/S3/Combinatorics/Polycubes/KeystoneDissection/ChairAddresses
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/KeystoneDissection/ChairAddresses
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The eight pieces and the octal addresses of a three-dimensional chair are forced. -/

/-
admission_basis: escape-witness
isTiling_cell_iff: content.  escape_witness: the address classes are unit chairs, by induction on
  the number of digits; uniqueness is the theorem on scaled chairs.
isTiling_bareChair_iff: content.  escape_witness: the eight placed chairs of
  `BareChair.subdivision` are unit chairs and form a tiling.
-/

import D5.S3.Combinatorics.Polycubes.BareChair
import D5.S3.Combinatorics.Polycubes.ChairTelescopingAddresses
import D5.S3.Combinatorics.Polycubes.KeystoneDissection.ForcedTilings

/-!
# Octal addresses of the three-dimensional chair

`ChairTelescopingAddresses` gives every cell of the chair of side `2^(n+1)` in `ℤ^3` a word of
`n + 1` octal digits: the first `n` digits choose a smaller chair at each scale, the last digit
chooses a cell of the unit chair that is reached. `BareChair.subdivision` cuts the chair of side
four into eight unit chairs.

* `isTiling_cell_iff`: the classes of cells with the same first `n` digits are the only tiling of
  the chair of side `2^(n+1)` by unit chairs.
* `isTiling_bareChair_iff`: the eight pieces of `BareChair.subdivision` are the only tiling of the
  chair of side four by unit chairs.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set
open scoped Pointwise

namespace D5.S3.Combinatorics.Polycubes.KeystoneDissection

open ChairTelescopingAddresses (Digit Point Digits inBox octant step place leafPoint valid decode)

private theorem leafPoint_mem_block (notch : Digit) : leafPoint notch ∈ block 3 := by
  intro i
  unfold leafPoint
  cases notch i <;> simp

private theorem leafPoint_injective : Function.Injective leafPoint := by
  intro a b h
  funext i
  have hi := congrFun h i
  unfold leafPoint at hi
  cases ha : a i <;> cases hb : b i <;> simp [ha, hb] at hi ⊢

private theorem mem_notched_leafPoint {notch : Digit} {p : Point} :
    p ∈ notched (leafPoint notch) ↔ ∃ d : Digit, d ≠ notch ∧ leafPoint d = p := by
  constructor
  · rintro ⟨hp, hne⟩
    have h : leafPoint (fun i => decide (p i = 1)) = p := by
      funext i
      unfold leafPoint
      rcases hp i with h | h <;> simp [h]
    exact ⟨_, fun hd => hne (by rw [mem_singleton_iff, ← h, hd]), h⟩
  · rintro ⟨d, hd, rfl⟩
    exact ⟨leafPoint_mem_block d, fun h => hd (leafPoint_injective h)⟩

/-- The chair of side `2^(n+1)` with a missing octant is the scaled unit chair. -/
private theorem setOf_cell (n : ℕ) (notch : Digit) :
    {p : Point | ChairTelescopingAddresses.cell (2 ^ n) notch p} =
      double^[n] (notched (leafPoint notch)) := by
  have hq : (0 : ℤ) < 2 ^ n := by positivity
  have hbit : ∀ x : ℤ, (x / 2 ^ n = 0 ∨ x / 2 ^ n = 1) ↔ 0 ≤ x ∧ x < 2 * 2 ^ n := by
    intro x
    rw [Int.ediv_eq_iff_of_pos hq, Int.ediv_eq_iff_of_pos hq]
    omega
  have hone : ∀ x : ℤ, 0 ≤ x → x < 2 * 2 ^ n → (x / 2 ^ n = 1 ↔ 2 ^ n ≤ x) := by
    intro x h1 h2
    rw [Int.ediv_eq_iff_of_pos hq]
    omega
  ext p
  rw [mem_iterate_double_iff]
  have hbox : inBox (2 * 2 ^ n) p ↔ (fun i => p i / 2 ^ n) ∈ block 3 :=
    forall_congr' fun i => (hbit (p i)).symm
  refine and_congr_right_iff.2 (fun hp => ?_) |>.trans (and_congr_left' hbox)
  have hoct : (fun i => p i / 2 ^ n) = leafPoint (octant (2 ^ n) p) := by
    funext i
    have h1 := hp i
    unfold leafPoint octant
    by_cases h : 2 ^ n ≤ p i
    · simp only [h, decide_true, ite_true]
      exact (hone _ h1.1 h1.2).2 h
    · simp only [h, decide_false]
      exact ((hbit (p i)).2 h1).resolve_right fun h2 => h ((hone _ h1.1 h1.2).1 h2)
  rw [hoct]
  exact not_congr leafPoint_injective.eq_iff.symm

/-- The eight smaller chairs of a chair have disjoint cells. -/
private theorem digit_unique {q : ℤ} {notch a b : Digit} {u v : Point}
    (hu : ChairTelescopingAddresses.cell q (step notch a) u)
    (hv : ChairTelescopingAddresses.cell q (step notch b) v)
    (h : place q notch a u = place q notch b v) : a = b := by
  have key : ∀ {c : Digit} {x y : Point}, c ≠ notch →
      ChairTelescopingAddresses.cell q (step notch c) y → inBox (2 * q) x →
      place q notch notch x ≠ place q notch c y := by
    intro c x y hc hy hx he
    refine hy.2 (funext fun i => ?_)
    have h1 := congrFun he i
    have h2 := hx i
    have h3 := hy.1 i
    simp only [place, step, octant, ite_eq_right hc, ite_true] at h1 ⊢
    cases hci : c i
    · simp only [hci, Bool.false_eq_true, ite_false] at h1
      simp only [Bool.not_false, decide_eq_true_eq]
      omega
    · simp only [hci, ite_true] at h1
      simp only [Bool.not_true, decide_eq_false_iff_not]
      omega
  by_cases ha : a = notch
  · by_cases hb : b = notch
    · rw [ha, hb]
    · subst ha
      exact absurd h (key hb hv hu.1)
  · by_cases hb : b = notch
    · subst hb
      exact absurd h.symm (key ha hu hv.1)
    · funext i
      have h1 := congrFun h i
      have h2 := hu.1 i
      have h3 := hv.1 i
      simp only [place, ite_eq_right ha, ite_eq_right hb] at h1
      cases hai : a i <;> cases hbi : b i <;> simp only [hai, hbi, ite_true, Bool.false_eq_true,
        ite_false] at h1 ⊢ <;> omega

/-- The eight smaller chairs of a chair fill it. -/
private theorem cell_two_mul_iff {q : ℤ} {notch : Digit} {p : Point} :
    ChairTelescopingAddresses.cell (2 * q) notch p ↔
      ∃ a u, ChairTelescopingAddresses.cell q (step notch a) u ∧ place q notch a u = p := by
  constructor
  · rintro ⟨hbox, hoct⟩
    by_cases hc : ∀ i, q ≤ p i ∧ p i < 3 * q
    · refine ⟨notch, fun i => p i - q, ⟨fun i => ?_, fun h => hoct ?_⟩, ?_⟩
      · have := hc i
        dsimp only
        omega
      · funext i
        have h1 := congrFun h i
        simp only [step, ite_true, octant] at h1 ⊢
        rw [← h1]
        exact decide_eq_decide.2 (by omega)
      · funext i
        simp only [place, ite_true]
        omega
    · push Not at hc
      obtain ⟨j, hj⟩ := hc
      refine ⟨octant (2 * q) p, fun i => p i - if octant (2 * q) p i then 2 * q else 0,
        ⟨fun i => ?_, fun h => ?_⟩, ?_⟩
      · have := hbox i
        simp only [octant, decide_eq_true_eq]
        split_ifs <;> omega
      · have h1 := congrFun h j
        have h2 := hbox j
        simp only [step, ite_eq_right hoct, octant, decide_eq_true_eq] at h1
        by_cases h3 : 2 * q ≤ p j
        · simp only [h3, ite_true, decide_true, Bool.not_true, decide_eq_false_iff_not] at h1
          omega
        · simp only [h3, ite_false, decide_false, Bool.not_false, decide_eq_true_eq] at h1
          omega
      · funext i
        simp only [place, ite_eq_right hoct]
        omega
  · rintro ⟨a, u, ⟨hbox, hoct⟩, rfl⟩
    by_cases ha : a = notch
    · subst ha
      refine ⟨fun i => ?_, fun h => hoct ?_⟩
      · have := hbox i
        simp only [place, ite_true]
        omega
      · funext i
        have h1 := congrFun h i
        simp only [step, place, ite_true, octant] at h1 ⊢
        rw [← h1]
        exact decide_eq_decide.2 (by omega)
    · refine ⟨fun i => ?_, fun h => ha ?_⟩
      · have := hbox i
        simp only [place, ite_eq_right ha]
        split_ifs <;> omega
      · rw [← h]
        funext i
        have := hbox i
        simp only [place, ite_eq_right ha, octant]
        cases hai : a i
        · simp only [Bool.false_eq_true, ite_false]
          exact (decide_eq_false (by omega)).symm
        · simp only [ite_true]
          exact (decide_eq_true (by omega)).symm

/-- The cells whose address begins with the word `w`. -/
private def piece (n : ℕ) (notch : Digit) (w : Fin n → Digit) : Set (Cell 3) :=
  {p | ∃ path : Digits n, valid n notch path ∧ Fin.init path = w ∧ decode n notch path = p}

private theorem piece_zero (notch : Digit) (w : Fin 0 → Digit) :
    piece 0 notch w = notched (leafPoint notch) := by
  ext p
  rw [mem_notched_leafPoint]
  constructor
  · rintro ⟨path, h1, -, h2⟩
    exact ⟨path 0, h1, h2⟩
  · rintro ⟨d, h1, h2⟩
    exact ⟨fun _ => d, h1, funext fun i => i.elim0, h2⟩

private theorem piece_succ (n : ℕ) (notch : Digit) (w : Fin (n + 1) → Digit) :
    piece (n + 1) notch w =
      place (2 ^ n) notch (w 0) '' piece n (step notch (w 0)) (Fin.tail w) := by
  ext p
  constructor
  · rintro ⟨path, h1, rfl, h2⟩
    exact ⟨_, ⟨ChairTelescopingAddresses.tail path, h1, rfl, rfl⟩, h2⟩
  · rintro ⟨_, ⟨path, h1, h2, rfl⟩, rfl⟩
    refine ⟨(Fin.cons (w 0) path : Fin (n + 2) → Digit), h1, ?_, rfl⟩
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    exact congrFun h2 j

private theorem place_image (q : ℤ) (notch a : Digit) (S : Set (Cell 3)) :
    place q notch a '' S =
      (fun i => if a = notch then q else if a i then 2 * q else 0 : Cell 3) +ᵥ S := by
  refine image_congr fun u _ => funext fun i => ?_
  by_cases ha : a = notch
  · simp only [place, ite_eq_left ha, vadd_eq_add, Pi.add_apply]
  · simp only [place, ite_eq_right ha, vadd_eq_add, Pi.add_apply]

private theorem isChair_piece (n : ℕ) (notch : Digit) (w : Fin n → Digit) :
    IsChair (piece n notch w) := by
  induction n generalizing notch with
  | zero =>
    rw [piece_zero]
    exact ⟨0, leafPoint notch, leafPoint_mem_block notch, (zero_vadd _ _).symm⟩
  | succ n ih =>
    obtain ⟨c, o, ho, h⟩ := ih (step notch (w 0)) (Fin.tail w)
    rw [piece_succ, h, place_image, ← add_vadd]
    exact ⟨_, o, ho, rfl⟩

private theorem nonempty_of_isChair {T : Set (Cell 3)} (h : IsChair T) : T.Nonempty := by
  obtain ⟨c, o, ho, rfl⟩ := h
  refine Set.Nonempty.vadd_set ⟨fun i => 1 - o i, fun i => ?_, fun h => ?_⟩
  · have := ho i
    dsimp only
    omega
  · have h1 := congrFun h 0
    omega

private theorem isTiling_pieces (n : ℕ) (notch : Digit) :
    IsTiling (range (piece n notch)) {p | ChairTelescopingAddresses.cell (2 ^ n) notch p} ∧
      Function.Injective (piece n notch) := by
  induction n generalizing notch with
  | zero =>
    have h : range (piece 0 notch) = {notched (leafPoint notch)} := by
      ext T
      constructor
      · rintro ⟨w, rfl⟩
        exact piece_zero notch w
      · rintro rfl
        exact ⟨fun i => i.elim0, piece_zero notch _⟩
    refine ⟨⟨?_, ?_, ?_⟩, fun _ _ _ => funext fun i => i.elim0⟩
    · rintro _ ⟨w, rfl⟩
      exact isChair_piece 0 notch w
    · rw [h]
      exact pairwiseDisjoint_singleton _ _
    · rw [h, sUnion_singleton, setOf_cell]
      rfl
  | succ n ih =>
    have hsub : ∀ (a : Digit) (w : Fin n → Digit), ∀ u ∈ piece n (step notch a) w,
        ChairTelescopingAddresses.cell (2 ^ n) (step notch a) u := fun a w u hu =>
      (Set.ext_iff.1 (ih (step notch a)).1.cover u).1 ⟨_, ⟨w, rfl⟩, hu⟩
    have hplace : ∀ a : Digit, Function.Injective (place (2 ^ n) notch a) := by
      intro a u v h
      funext i
      have h1 := congrFun h i
      by_cases ha : a = notch
      · simp only [place, ite_eq_left ha] at h1
        omega
      · simp only [place, ite_eq_right ha] at h1
        omega
    have hmeet : ∀ w w' : Fin (n + 1) → Digit, ∀ p, p ∈ piece (n + 1) notch w →
        p ∈ piece (n + 1) notch w' → w = w' := by
      intro w w' p hp hp'
      rw [piece_succ] at hp hp'
      obtain ⟨u, hu, rfl⟩ := hp
      obtain ⟨v, hv, h⟩ := hp'
      have h0 : w' 0 = w 0 := digit_unique (hsub _ _ v hv) (hsub _ _ u hu) h
      rw [h0] at h hv
      obtain rfl := hplace _ h
      have h1 : Fin.tail w = Fin.tail w' := by
        by_contra hne
        exact Set.disjoint_left.1 ((ih (step notch (w 0))).1.disjoint ⟨_, rfl⟩ ⟨_, rfl⟩
          ((ih (step notch (w 0))).2.ne hne)) hu hv
      rw [← Fin.cons_self_tail w, ← Fin.cons_self_tail w', h0, h1]
    refine ⟨⟨?_, ?_, ?_⟩, fun w w' h => ?_⟩
    · rintro _ ⟨w, rfl⟩
      exact isChair_piece (n + 1) notch w
    · rintro _ ⟨w, rfl⟩ _ ⟨w', rfl⟩ h
      exact Set.disjoint_left.2 fun p hp hp' => h (by rw [hmeet w w' p hp hp'])
    · ext p
      rw [mem_ofPred_eq, pow_succ', cell_two_mul_iff]
      constructor
      · rintro ⟨_, ⟨w, rfl⟩, hp⟩
        rw [piece_succ] at hp
        obtain ⟨u, hu, rfl⟩ := hp
        exact ⟨_, u, hsub _ _ u hu, rfl⟩
      · rintro ⟨a, u, hu, rfl⟩
        obtain ⟨_, ⟨w, rfl⟩, hw⟩ := (Set.ext_iff.1 (ih (step notch a)).1.cover u).2 hu
        refine ⟨_, ⟨Fin.cons a w, rfl⟩, ?_⟩
        rw [piece_succ]
        exact ⟨u, hw, rfl⟩
    · obtain ⟨p, hp⟩ := nonempty_of_isChair (isChair_piece (n + 1) notch w)
      exact hmeet w w' p hp (h ▸ hp)

/-- **The address classes are the only tiling.** Let `n ≥ 0` and let `notch` be an octant. For a
word `w` of `n` octal digits take the cells whose address in the chair of side `2^(n+1)` begins with
`w`. These `8^n` sets are a tiling of the chair by unit chairs, and there is no other tiling. -/
theorem isTiling_cell_iff (n : ℕ) (notch : Digit) {τ : Set (Set (Cell 3))} :
    IsTiling τ {p : Point | ChairTelescopingAddresses.cell (2 ^ n) notch p} ↔
      τ = range fun w : Fin n → Digit =>
        {p : Point | ∃ path : Digits n,
          valid n notch path ∧ Fin.init path = w ∧ decode n notch path = p} := by
  have h := (isTiling_pieces n notch).1
  rw [setOf_cell] at h ⊢
  have hu := fun τ => isTiling_iterate_double_notched_iff (τ := τ) (show 0 < 3 by decide) (k := n)
    (Or.inl (by decide)) (leafPoint_mem_block notch)
  constructor
  · exact fun hτ => ((hu τ).1 hτ).trans ((hu _).1 h).symm
  · rintro rfl
    exact h

private theorem mem_vadd_notched {c o p : Cell 3} : p ∈ c +ᵥ notched o ↔
    ((p 0 = c 0 ∨ p 0 = c 0 + 1) ∧ (p 1 = c 1 ∨ p 1 = c 1 + 1) ∧ (p 2 = c 2 ∨ p 2 = c 2 + 1)) ∧
      ¬ (p 0 = c 0 + o 0 ∧ p 1 = c 1 + o 1 ∧ p 2 = c 2 + o 2) := by
  have hj : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  have hv : ∀ j, (-c +ᵥ p) j = p j - c j := fun j => by
    simp only [vadd_eq_add, Pi.add_apply, Pi.neg_apply]
    omega
  rw [mem_vadd_set_iff_neg_vadd_mem]
  constructor
  · rintro ⟨h1, h2⟩
    have h0 := h1 0
    have h3 := h1 1
    have h4 := h1 2
    rw [hv] at h0 h3 h4
    refine ⟨by omega, fun h => h2 (funext fun j => ?_)⟩
    rw [hv]
    rcases hj j with rfl | rfl | rfl <;> omega
  · rintro ⟨h1, h2⟩
    refine ⟨fun j => ?_, fun h => h2 ?_⟩
    · rw [hv]
      rcases hj j with rfl | rfl | rfl <;> omega
    · have h0 := congrFun h 0
      have h3 := congrFun h 1
      have h4 := congrFun h 2
      rw [hv] at h0 h3 h4
      omega

private theorem isChair_bare (i : Fin 8) :
    IsChair {p : Cell 3 | ∃ u, BareChair.cell 1 u ∧
      BareChair.place 1 i u = ChairTelescopingAddresses.tuple p} := by
  have hi8 := i.isLt
  by_cases hi : i.val = 7
  · refine ⟨1, 1, fun _ => Or.inr rfl, ?_⟩
    ext p
    rw [mem_vadd_notched]
    simp only [Pi.one_apply]
    constructor
    · rintro ⟨⟨x, y, z⟩, ⟨h1, h2, h3, h4⟩, h⟩
      simp only [BareChair.place, ite_eq_left hi, ChairTelescopingAddresses.tuple,
        Prod.mk.injEq] at h
      dsimp only at h1 h2 h3 h4
      omega
    · intro h
      refine ⟨(p 0 - 1, p 1 - 1, p 2 - 1), ?_, ?_⟩
      · refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only <;> omega
      · simp only [BareChair.place, ite_eq_left hi, ChairTelescopingAddresses.tuple,
          Prod.mk.injEq]
        omega
  · obtain ⟨k, hk⟩ : ∃ k : ℤ, k = i.val := ⟨_, rfl⟩
    refine ⟨![2 * (k % 2), 2 * (k / 2 % 2), 2 * (k / 4)],
      ![1 - k % 2, 1 - k / 2 % 2, 1 - k / 4], ?_, ?_⟩
    · intro j
      obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      · simp only [Matrix.cons_val]
        omega
      · simp only [Matrix.cons_val]
        omega
      · simp only [Matrix.cons_val]
        omega
    ext p
    rw [mem_vadd_notched]
    simp only [Matrix.cons_val]
    constructor
    · rintro ⟨⟨x, y, z⟩, ⟨h1, h2, h3, h4⟩, h⟩
      simp only [BareChair.place, ite_eq_right hi, ChairTelescopingAddresses.tuple,
        Prod.mk.injEq, ← hk] at h
      dsimp only at h1 h2 h3 h4
      obtain ⟨h5, h6, h7⟩ := h
      split_ifs at h5 h6 h7 <;> omega
    · intro h
      refine ⟨(if k % 2 = 0 then p 0 else 3 - p 0, if k / 2 % 2 = 0 then p 1 else 3 - p 1,
        if k / 4 = 0 then p 2 else 3 - p 2), ?_, ?_⟩
      · refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only <;> split_ifs <;> omega
      · simp only [BareChair.place, ite_eq_right hi, ChairTelescopingAddresses.tuple,
          Prod.mk.injEq, ← hk]
        refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> omega

/-- **The eight pieces are forced.** The eight chairs into which `BareChair.subdivision` cuts the
chair of side four are its only tiling by unit chairs. -/
theorem isTiling_bareChair_iff {τ : Set (Set (Cell 3))} :
    IsTiling τ {p : Cell 3 | BareChair.cell 2 (ChairTelescopingAddresses.tuple p)} ↔
      τ = range fun i : Fin 8 => {p : Cell 3 | ∃ u, BareChair.cell 1 u ∧
        BareChair.place 1 i u = ChairTelescopingAddresses.tuple p} := by
  have hR : {p : Cell 3 | BareChair.cell 2 (ChairTelescopingAddresses.tuple p)} =
      double^[1] (notched 1) := by
    ext p
    rw [mem_iterate_double_iff]
    constructor
    · rintro ⟨h0, h1, h2, h3⟩
      dsimp only [ChairTelescopingAddresses.tuple] at h0 h1 h2 h3
      refine ⟨fun j => ?_, fun h => h3 ?_⟩
      · obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
        all_goals dsimp only; omega
      · have h4 := congrFun h 0
        have h5 := congrFun h 1
        have h6 := congrFun h 2
        simp only [Pi.one_apply] at h4 h5 h6
        omega
    · rintro ⟨h1, h2⟩
      have h3 := h1 0
      have h4 := h1 1
      have h5 := h1 2
      dsimp only at h3 h4 h5
      refine ⟨?_, ?_, ?_, fun h => h2 (funext fun j => ?_)⟩
      · dsimp only [ChairTelescopingAddresses.tuple]
        omega
      · dsimp only [ChairTelescopingAddresses.tuple]
        omega
      · dsimp only [ChairTelescopingAddresses.tuple]
        omega
      · dsimp only [ChairTelescopingAddresses.tuple] at h
        simp only [Pi.one_apply]
        obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
        all_goals omega
  have h : IsTiling (range fun i : Fin 8 => {p : Cell 3 | ∃ u, BareChair.cell 1 u ∧
      BareChair.place 1 i u = ChairTelescopingAddresses.tuple p})
      {p : Cell 3 | BareChair.cell 2 (ChairTelescopingAddresses.tuple p)} := by
    have hs := fun p : Cell 3 => BareChair.subdivision 1 (ChairTelescopingAddresses.tuple p)
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨i, rfl⟩
      exact isChair_bare i
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
      refine Set.disjoint_left.2 ?_
      rintro p ⟨u, hu, hp⟩ ⟨v, hv, hp'⟩
      obtain ⟨a, -, ha⟩ := (hs p).1 (hp ▸ BareChair.child_contained 1 (i, u) hu)
      have h := (ha (i, u) ⟨hu, hp⟩).trans (ha (j, v) ⟨hv, hp'⟩).symm
      have hij : i = j := congrArg Prod.fst h
      exact hne (by rw [hij])
    · ext p
      constructor
      · rintro ⟨_, ⟨i, rfl⟩, u, hu, hp⟩
        rw [mem_ofPred_eq, ← hp]
        exact BareChair.child_contained 1 (i, u) hu
      · intro hp
        obtain ⟨a, ⟨h1, h2⟩, -⟩ := (hs p).1 hp
        exact ⟨_, ⟨a.1, rfl⟩, a.2, h1, h2⟩
  have hu := fun τ => isTiling_iterate_double_notched_iff (τ := τ) (show 0 < 3 by decide) (k := 1)
    (Or.inl (by decide)) (show (1 : Cell 3) ∈ block 3 from fun _ => Or.inr rfl)
  rw [hR] at h ⊢
  constructor
  · exact fun hτ => ((hu τ).1 hτ).trans ((hu _).1 h).symm
  · rintro rfl
    exact h

end D5.S3.Combinatorics.Polycubes.KeystoneDissection
