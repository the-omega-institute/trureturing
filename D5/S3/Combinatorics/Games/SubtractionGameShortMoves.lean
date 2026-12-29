/- GID: D5/S3/Combinatorics/Games/SubtractionGameShortMoves
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Games/SubtractionGameShortMoves
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Payoff profiles for two moves and for a near middle move. -/

import D5.S3.Combinatorics.Games.SubtractionGameRecurrence

namespace D5.S3.Combinatorics.Games.SubtractionGameConjectureSixteen


namespace FarArithmetic

/-- The mover's payoff when the only move removes `a` stones from a heap of size `r`. -/
def U (a r : Nat) : Nat := a * ((r / a + 1) / 2)

/-- The opponent's payoff in the same one-move game. -/
def V (a r : Nat) : Nat := a * (r / a / 2)

theorem forced_identity (a r : Nat) : U a r + V a r + r % a = r := by
  have split : (r / a + 1) / 2 + r / a / 2 = r / a := by omega
  unfold U V
  rw [← Nat.mul_add, split]
  exact Nat.div_add_mod r a

private theorem multiple_gap {a left right : Nat} (strict : a * left < a * right) :
    a * left + a ≤ a * right := by
  have coefficients : left < right := by
    by_cases ordered : left < right
    · exact ordered
    · have bound := Nat.mul_le_mul_left a (show right ≤ left by omega)
      omega
  have bound := Nat.mul_le_mul_left a coefficients
  simpa [Nat.mul_add] using bound

private theorem candidate_difference {a b r j d w : Nat} (crossing : r + j * d = b + w) :
    (b : Int) + (V a w : Int) - (j * d : Nat) - (U a r : Int) =
      (V a r : Int) - (U a w : Int) + (r % a : Nat) - (w % a : Nat) := by
  have identity_r := forced_identity a r
  have identity_w := forced_identity a w
  omega

/-- The original and crossed payoff pairs are comparable by maximizing the first
coordinate and minimizing the second. -/
theorem candidates_comparable {a b r j d w : Nat} (positive : 0 < a)
    (crossing : r + j * d = b + w) :
    ((U a r : Int) ≤ (b : Int) + (V a w : Int) - (j * d : Nat) ∧
      U a w ≤ V a r) ∨
    ((b : Int) + (V a w : Int) - (j * d : Nat) ≤ (U a r : Int) ∧
      V a r ≤ U a w) := by
  have difference := candidate_difference (a := a) crossing
  have rem_r := Nat.mod_lt r positive
  have rem_w := Nat.mod_lt w positive
  by_cases smaller : U a w < V a r
  · have gap : U a w + a ≤ V a r := multiple_gap smaller
    left
    omega
  · by_cases larger : V a r < U a w
    · have gap : V a r + a ≤ U a w := multiple_gap larger
      right
      omega
    · have equal : U a w = V a r := by omega
      by_cases first : (U a r : Int) ≤ (b : Int) + (V a w : Int) - (j * d : Nat)
      · exact Or.inl ⟨first, Nat.le_of_eq equal⟩
      · right
        omega

theorem U_monotone {a r s : Nat} (ordered : r ≤ s) : U a r ≤ U a s := by
  exact Nat.mul_le_mul_left a (Nat.div_le_div_right (Nat.add_le_add_right
    (Nat.div_le_div_right ordered) 1))

theorem V_monotone {a r s : Nat} (ordered : r ≤ s) : V a r ≤ V a s := by
  exact Nat.mul_le_mul_left a (Nat.div_le_div_right (Nat.div_le_div_right ordered))

private theorem scaled_half_stride {a r d : Nat} (positive : 0 < a) (stride : a ≤ d)
    (offset : Nat) :
    a * (((r + d) / a + offset) / 2) ≤ a * ((r / a + offset) / 2) + d := by
  have quotient_positive : 1 ≤ d / a :=
    (Nat.le_div_iff_mul_le positive).2 (by simpa using stride)
  have expansion := Nat.add_div (a := r) (b := d) (c := a) positive
  have quotient_bound : (r + d) / a ≤ r / a + 2 * (d / a) := by
    split at expansion <;> omega
  have half_bound : ((r + d) / a + offset) / 2 ≤
      (r / a + offset) / 2 + d / a := by omega
  have scaled := Nat.mul_le_mul_left a half_bound
  rw [Nat.mul_add] at scaled
  exact Nat.le_trans scaled (Nat.add_le_add_left (Nat.mul_div_le d a) _)

theorem U_stride {a r d : Nat} (positive : 0 < a) (stride : a ≤ d) :
    U a (r + d) ≤ U a r + d := by
  exact scaled_half_stride positive stride 1

theorem V_stride {a r d : Nat} (positive : 0 < a) (stride : a ≤ d) :
    V a (r + d) ≤ V a r + d := by
  simpa [V] using scaled_half_stride (r := r) positive stride 0


end FarArithmetic


namespace ShortMove.FarTwoMove

private theorem terminal {a b n : Nat} {A B : Nat → Nat}
    (game : AvA (fun s => s ∈ [a,b]) A B) (hab : a ≤ b) (hn : n < a) :
    A n = 0 ∧ B n = 0 := by
  apply game.terminal
  rintro ⟨s, hs, hle⟩
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl <;> omega

private theorem below_recursion {a b n : Nat} {A B : Nat → Nat}
    (game : AvA (fun s => s ∈ [a,b]) A B) (han : a ≤ n) (hnb : n < b) :
    A n = a + B (n-a) ∧ B n = A (n-a) := by
  obtain ⟨s, ⟨hs, hle⟩, first, second⟩ := game.selected n ⟨a, by simp [Legal, han]⟩
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl
  · exact ⟨first, second⟩
  · omega

private theorem below_bounds {a b : Nat} {A B : Nat → Nat}
    (game : AvA (fun s => s ∈ [a,b]) A B) (ha : 0 < a) (hab : a ≤ b) :
    ∀ n, n < b → B n ≤ A n ∧ A n ≤ B n+a ∧ A n+B n ≤ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hnb
    by_cases hn : n < a
    · have zero := terminal game hab hn
      omega
    · have step := below_recursion game (by omega : a ≤ n) hnb
      have prev := ih (n-a) (by omega) (by omega)
      omega

private theorem big_of_stride {a b : Nat} {A B : Nat → Nat}
    (game : AvA (fun s => s ∈ [a,b]) A B) (hab : a ≤ b) (n : Nat)
    (stride : A n ≤ A (n+(b-a)) ∧ A (n+(b-a)) ≤ A n+(b-a) ∧
      B n ≤ B (n+(b-a)) ∧ B (n+(b-a)) ≤ B n+(b-a)) :
    A (n+b) = b+B n ∧ B (n+b) = A n := by
  have best := game.preferred (n+b) b (by simp [Legal])
  simp only [Nat.add_sub_cancel] at best
  obtain ⟨s, ⟨hs, hle⟩, first, second⟩ :=
    game.selected (n+b) ⟨b, by simp [Legal]⟩
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with hsa | hsb
  · subst s
    have eq : n+b-a = n+(b-a) := by omega
    rw [eq] at first second
    have firstEq : A (n+b) = b+B n := by omega
    have tie := best.2 (by omega)
    exact ⟨firstEq, by omega⟩
  · subst s
    simpa only [Nat.add_sub_cancel] using And.intro first second

private theorem stride_bounds {a b : Nat} {A B : Nat → Nat}
    (game : AvA (fun s => s ∈ [a,b]) A B) (ha : 0 < a) (hfar : 2*a ≤ b) :
    ∀ n, A n ≤ A (n+(b-a)) ∧ A (n+(b-a)) ≤ A n+(b-a) ∧
      B n ≤ B (n+(b-a)) ∧ B (n+(b-a)) ≤ B n+(b-a) := by
  have hab : a ≤ b := by omega
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n < a
    · have zero := terminal game hab hn
      have upper := below_bounds game ha hab (n+(b-a)) (by omega)
      have lower := below_bounds game ha hab (n+(b-a)-a) (by omega)
      have secondBound : B (n+(b-a)-a) ≤ b-a-a := by
        by_cases small : n+(b-a)-a < a
        · have term := terminal game hab small
          omega
        · have step := below_recursion game (by omega : a ≤ n+(b-a)-a)
            (by omega : n+(b-a)-a < b)
          have previous := below_bounds game ha hab (n+(b-a)-a-a) (by omega)
          omega
      have step := below_recursion game (by omega : a ≤ n+(b-a))
        (by omega : n+(b-a) < b)
      omega
    · have hi := ih (n-a) (by omega)
      have shifted := big_of_stride game hab (n-a) hi
      have eq : n-a+b = n+(b-a) := by omega
      rw [eq] at shifted
      by_cases hnb : n < b
      · have step := below_recursion game (by omega : a ≤ n) hnb
        omega
      · have hj := ih (n-b) (by omega)
        have current := big_of_stride game hab (n-b) hj
        rw [Nat.sub_add_cancel (by omega : b ≤ n)] at current
        rw [show n-b+(b-a) = n-a by omega] at hj
        omega

private theorem large_recursion {a b n : Nat} {A B : Nat → Nat}
    (game : AvA (fun s => s ∈ [a,b]) A B) (ha : 0 < a)
    (hfar : 2*a ≤ b) (hbn : b ≤ n) :
    A n = b+B (n-b) ∧ B n = A (n-b) := by
  have result := big_of_stride game (by omega : a ≤ b) (n-b)
    (stride_bounds game ha hfar (n-b))
  simpa only [Nat.sub_add_cancel hbn] using result

private theorem b_attains_both_extrema {a b n : Nat} {A B : Nat → Nat}
    (game : AvA (fun s => s ∈ [a,b]) A B) (ha : 0 < a)
    (hfar : 2*a ≤ b) (hbn : b ≤ n) :
    Legal (fun s => s ∈ [a,b]) n b ∧
    A n = b+B (n-b) ∧ B n = A (n-b) ∧
    ∀ s, Legal (fun s => s ∈ [a,b]) n s →
      s+B (n-s) ≤ b+B (n-b) ∧ A (n-b) ≤ A (n-s) := by
  have step := large_recursion game ha hfar hbn
  refine ⟨by simp [Legal, hbn], step.1, step.2, ?_⟩
  intro s hs
  have stride := stride_bounds game ha hfar (n-b)
  rw [show n-b+(b-a) = n-a by omega] at stride
  have member := hs.1
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
  rcases member with rfl | rfl <;> omega

end ShortMove.FarTwoMove



namespace ShortMove.TwoMoveBridge

private theorem U_add_a {a r : Nat} (positive : 0 < a) :
    FarArithmetic.U a (r+a) = a + FarArithmetic.V a r := by
  unfold FarArithmetic.U FarArithmetic.V
  rw [Nat.add_div_right r positive]
  have half : (r / a + 1 + 1) / 2 = r / a / 2 + 1 := by omega
  rw [half, Nat.mul_add, Nat.mul_one, Nat.add_comm]

theorem V_add_a {a r : Nat} (positive : 0 < a) :
    FarArithmetic.V a (r+a) = FarArithmetic.U a r := by
  unfold FarArithmetic.V FarArithmetic.U
  rw [Nat.add_div_right r positive]

theorem below_bridge {a b : Nat} {A B : Nat → Nat}
    (game : AvA (fun s => s ∈ [a,b]) A B) (positive : 0 < a)
    (ordered : a ≤ b) :
    ∀ r, r < b → A r = FarArithmetic.U a r ∧ B r = FarArithmetic.V a r := by
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro below
    by_cases terminal : r < a
    · have zero := game.terminal r (by
        rintro ⟨s, member, legal⟩
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
        rcases member with rfl | rfl <;> omega)
      simpa [FarArithmetic.U, FarArithmetic.V, Nat.div_eq_of_lt terminal] using zero
    · have step := FarTwoMove.below_recursion game (by omega : a ≤ r) below
      have child := ih (r-a) (by omega) (by omega)
      have shift : r-a+a = r := by omega
      have first := U_add_a (r := r-a) positive
      have second := V_add_a (r := r-a) positive
      rw [shift] at first second
      omega

private theorem short_bounds {a b : Nat} (positive : 0 < a)
    (ordered : a ≤ b) (short : b ≤ 2*a) :
    ∀ s, s ∈ [a,b] → 0 < s ∧ s ≤ b ∧ b ≤ 2*s := by
  intro s member
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
  rcases member with rfl | rfl <;> omega

theorem next_bridge {a b v : Nat} {A B : Nat → Nat}
    (game : AvA (fun s => s ∈ [a,b]) A B) (positive : 0 < a)
    (ordered : a ≤ b) (below : v < b) :
    A (b+v) = b + FarArithmetic.V a v ∧ B (b+v) = FarArithmetic.U a v := by
  have child := below_bridge game positive ordered v below
  by_cases far : 2*a ≤ b
  · have step := FarTwoMove.large_recursion game positive far (by omega : b ≤ b+v)
    simpa only [Nat.add_sub_cancel_left, child.1, child.2] using step
  · have invariants := short_move_invariants game (M := b) (by simp)
      (short_bounds positive ordered (by omega)) (b+v)
    have high := (invariants.1 0 (Nat.dvd_zero b) (by omega) (by omega)).2 (by omega)
    have anchor := invariants.2.2.2 (by omega : b ≤ b+v)
    rw [Nat.add_sub_cancel_left] at anchor
    have quotient : v / a < 2 := (Nat.div_lt_iff_lt_mul positive).2 (by omega)
    have vanish : FarArithmetic.V a v = 0 := by
      simp [FarArithmetic.V, Nat.div_eq_of_lt quotient]
    constructor <;> omega

theorem second_minimal {a b n : Nat} {A B : Nat → Nat}
    (game : AvA (fun s => s ∈ [a,b]) A B) (positive : 0 < a)
    (ordered : a ≤ b) :
    ∀ s, Legal (fun s => s ∈ [a,b]) n s → B n ≤ A (n-s) := by
  intro s legal
  by_cases large : b ≤ n
  · by_cases far : 2*a ≤ b
    · have extrema := FarTwoMove.b_attains_both_extrema game positive far large
      rw [extrema.2.2.1]
      exact (extrema.2.2.2 s legal).2
    · have bounds := short_bounds positive ordered (show b ≤ 2*a by omega)
      have anchor := (short_move_invariants game (M := b) (by simp) bounds n).2.2.2 large
      have shift := (short_move_invariants game (M := b) (by simp) bounds (n-s)).2.1
        s legal.1 (by have := (bounds s legal.1).2.1; omega)
      rw [show n-s-(b-s) = n-b by have := (bounds s legal.1).2.1; omega] at shift
      omega
  · have member := legal.1
    have allowed := legal.2
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
    rcases member with rfl | rfl
    · exact Nat.le_of_eq (FarTwoMove.below_recursion game allowed (by omega)).2
    · omega

/-- With two positive moves, the zero-sum score equals the difference of the
antagonistic payoffs at every heap. -/
theorem score_agreement {a b : Nat} {A B : Nat → Nat} {z : Nat → Int}
    (game : AvA (fun s => s ∈ [a,b]) A B)
    (score : Score (fun s => s ∈ [a,b]) z) (positive : 0 < a)
    (ordered : a ≤ b) : ∀ n, z n = Margin A B n := by
  apply margin_eq_score (fun s member => by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
    rcases member with rfl | rfl <;> omega) game score
  intro n s legal
  have first := (game.preferred n s legal).1
  have second := second_minimal game positive ordered s legal
  unfold Margin
  omega

private theorem score_bounds {a b : Nat} {z : Nat → Int}
    (score : Score (fun s => s ∈ [a,b]) z) (positive : 0 < a)
    (ordered : a ≤ b) : ∀ n, 0 ≤ z n ∧ z n ≤ b ∧ (n < b → z n ≤ a) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases available : ∃ s, Legal (fun s => s ∈ [a,b]) n s
    · obtain ⟨s, legal, value⟩ := score.selected n available
      have member := legal.1
      have allowed := legal.2
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
      have pos : 0 < s := by rcases member with rfl | rfl <;> omega
      have bound : s ≤ b := by rcases member with rfl | rfl <;> omega
      have child := ih (n-s) (by omega)
      have nonnegative : 0 ≤ z n := by
        by_cases large : b ≤ n
        · have prev := ih (n-b) (by omega)
          have best := score.upper n b ⟨by simp, large⟩
          omega
        · have smallmove : s = a := by rcases member with equal | equal <;> omega
          have prev := child.2.2 (by omega)
          omega
      refine ⟨nonnegative, by omega, ?_⟩
      intro small
      have smallmove : s = a := by rcases member with equal | equal <;> omega
      omega
    · have zero := score.terminal n available
      constructor
      · omega
      constructor
      · omega
      · intro _; omega

theorem margin_bounds {a b : Nat} {A B : Nat → Nat}
    (game : AvA (fun s => s ∈ [a,b]) A B) (positive : 0 < a)
    (ordered : a ≤ b) (n : Nat) : 0 ≤ Margin A B n ∧ Margin A B n ≤ b := by
  have moves_positive : ∀ s ∈ [a,b], 0 < s := by
    intro s member
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
    rcases member with rfl | rfl <;> omega
  have score := actual_score [a,b] moves_positive
  have agreement := score_agreement game score positive ordered n
  have bounds := score_bounds score positive ordered n
  omega


end ShortMove.TwoMoveBridge


namespace ShortMove.NearMiddle

private def g (a b c k r : Nat) : Nat :=
  if b ≤ r then b else if a ≤ r then a else if k > 0 ∧ 2*b-c ≤ r then 2*b-c else 0

private def v (a b r : Nat) : Nat := if a+b ≤ r then a else 0

/-- A legal move that attains both the maximal mover payoff and the minimal opponent
payoff determines the antagonistic payoff pair. -/
theorem dominant_selected {S A B} (game : AvA S A B) (h P Q : Nat)
    (bounds : ∀ s, Legal S h s → s + B (h-s) ≤ P ∧ Q ≤ A (h-s))
    (attains : ∃ s, Legal S h s ∧ s + B (h-s) = P ∧ A (h-s) = Q) :
    A h = P ∧ B h = Q ∧ ∀ s, Legal S h s → B h ≤ A (h-s) := by
  obtain ⟨best, legal, first, second⟩ := attains
  obtain ⟨chosen, chosenLegal, chosenFirst, chosenSecond⟩ :=
    game.selected h ⟨best, legal⟩
  have bestBound := game.preferred h best legal
  have chosenBound := bounds chosen chosenLegal
  have firstEq : A h = P := by omega
  have secondEq : B h = Q := by
    have := bestBound.2 (by omega)
    omega
  exact ⟨firstEq, secondEq, fun s hs => by have := (bounds s hs).2; omega⟩

private theorem g_bounds {a b c k r : Nat} (hab : a < b) (_hba : b ≤ 2*a)
    (_hca : a+b ≤ c) : g a b c k r ≤ r ∧ g a b c k r ≤ b := by
  unfold g
  repeat (any_goals split)
  all_goals omega

private theorem g_mono {a b c k r t : Nat} (hab : a < b) (_hba : b ≤ 2*a)
    (_hca : a+b ≤ c) (hrt : r ≤ t) : g a b c k r ≤ g a b c k t := by
  unfold g
  repeat (any_goals split)
  all_goals omega

private theorem phases {a b c : Nat} {A B : Nat → Nat}
    (game : AvA (fun s => s ∈ [a,b,c]) A B)
    (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hba : b ≤ 2*a) (hca : a+b ≤ c) (hcb : c < 2*b) :
    ∀ h k r (high : Bool), r < c →
      h = 2*(k*c) + (if high then c else 0) + r →
      A h = k*c + (if high then c + v a b r else g a b c k r) ∧
      B h = k*c + (if high then g a b c k r else v a b r) ∧
      ∀ s, Legal (fun s => s ∈ [a,b,c]) h s → B h ≤ A (h-s) := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro k r high hr heq
    have low (j t : Nat) (ht : t < c) (hlt : 2*(j*c)+t < h) :=
      ih (2*(j*c)+t) hlt j t false ht (by simp)
    have upper (j t : Nat) (ht : t < c) (hlt : 2*(j*c)+c+t < h) :=
      ih (2*(j*c)+c+t) hlt j t true ht (by simp)
    simp only [Bool.false_eq_true, ↓reduceIte] at low
    simp only [↓reduceIte] at upper
    have pos (s : Nat) (hs : s ∈ [a,b,c]) : 0 < s := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
      rcases hs with rfl | rfl | rfl <;> omega
    cases high
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at heq ⊢
      have same (s : Nat) (hs : s ∈ [a,b]) (hsr : s ≤ r) :
          A (h-s) = k*c + g a b c k (r-s) ∧ B (h-s) = k*c + v a b (r-s) := by
        have hspos : 0 < s := by simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs; rcases hs with rfl | rfl <;> omega
        have eq : h-s = 2*(k*c)+(r-s) := by omega
        rw [eq]
        exact ⟨(low k (r-s) (by omega) (by omega)).1,
          (low k (r-s) (by omega) (by omega)).2.1⟩
      cases k with
      | zero =>
        simp only [Nat.zero_mul, Nat.zero_add] at heq ⊢
        by_cases hterminal : r < a
        · have none : ¬ ∃ s, Legal (fun s => s ∈ [a,b,c]) h s := by
            rintro ⟨s, hs, hle⟩
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
            rcases hs with rfl | rfl | rfl <;> omega
          have term := game.terminal h none
          simp [g, v, show ¬ b ≤ r by omega, show ¬ a ≤ r by omega,
            show ¬ a+b ≤ r by omega, term.1, term.2]
        · apply dominant_selected game
          · intro s hs
            obtain ⟨mem, le⟩ := hs
            have small : s ∈ [a,b] := by
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at mem ⊢
              omega
            have child := same s small (by omega)
            simp only [Nat.zero_mul, Nat.zero_add] at child
            rw [child.1, child.2]
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at mem
            rcases mem with mem | mem | mem <;> subst s
            all_goals try omega
            all_goals unfold g v
            all_goals repeat (any_goals split)
            all_goals omega
          · by_cases hbr : b ≤ r
            · refine ⟨b, ⟨by simp, by omega⟩, ?_, ?_⟩
              all_goals have child := same b (by simp) hbr
              all_goals simp only [Nat.zero_mul, Nat.zero_add] at child
              · rw [child.2]; simp [g, v, hbr, show ¬ a+b ≤ r-b by omega]
              · rw [child.1]; unfold g v; repeat (any_goals split)
                all_goals omega
            · refine ⟨a, ⟨by simp, by omega⟩, ?_, ?_⟩
              all_goals have child := same a (by simp) (by omega)
              all_goals simp only [Nat.zero_mul, Nat.zero_add] at child
              all_goals simp only [child.1, child.2]; unfold g v
              all_goals repeat (any_goals split)
              all_goals omega
      | succ j =>
        have block : (j+1)*c = j*c+c := Nat.succ_mul j c
        have heapEq : h = 2*(j*c+c)+r := by simpa only [block] using heq
        have cross (s : Nat) (hs : s ∈ [a,b,c]) (hrs : r < s) :
            A (h-s) = j*c+c+v a b (c+r-s) ∧
            B (h-s) = j*c+g a b c j (c+r-s) := by
          have hsc : s ≤ c := by simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs; rcases hs with rfl | rfl | rfl <;> omega
          have eq : h-s = 2*(j*c)+c+(c+r-s) := by omega
          rw [eq]
          have child := upper j (c+r-s) (by omega) (by have := pos s hs; omega)
          exact ⟨by omega, child.2.1⟩
        apply dominant_selected game
        · intro s hs
          obtain ⟨mem, le⟩ := hs
          by_cases hsr : s ≤ r
          · have sm : s ∈ [a,b] := by
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at mem ⊢
              omega
            have child := same s sm hsr
            rw [child.1, child.2]
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at sm
            rcases sm with rfl | rfl
            all_goals unfold g v
            all_goals repeat (any_goals split)
            all_goals omega
          · have child := cross s mem (by omega)
            rw [child.1, child.2, block]
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at mem
            rcases mem with rfl | rfl | rfl
            all_goals unfold g v
            all_goals repeat (any_goals split)
            all_goals omega
        · by_cases exceptional : j = 0 ∧ 2*b-c ≤ r ∧ r < a
          · obtain ⟨hj, her, hra⟩ := exceptional
            subst j
            have child := cross b (by simp) (by omega)
            refine ⟨b, ⟨by simp, by omega⟩, ?_, ?_⟩
            all_goals simp only [Nat.zero_mul, Nat.zero_add] at child
            all_goals simp only [child.1, child.2]
            all_goals simp only [g, v]
            all_goals repeat (any_goals split)
            all_goals omega
          · have child := cross c (by simp) hr
            have offset : c+r-c = r := by omega
            rw [offset] at child
            refine ⟨c, ⟨by simp, by omega⟩, ?_, ?_⟩
            all_goals simp only [child.1, child.2, block]
            all_goals simp only [g]
            all_goals repeat (any_goals split)
            all_goals omega
    · simp only [↓reduceIte] at heq ⊢
      have big := low k r hr (by omega)
      have ceq : h-c = 2*(k*c)+r := by omega
      apply dominant_selected game
      · intro s hs
        obtain ⟨mem, le⟩ := hs
        by_cases sc : s = c
        · subst s; rw [ceq, big.1, big.2.1]; omega
        · have sb : s ≤ b := by
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at mem
            omega
          have sp := pos s mem
          by_cases hsr : s ≤ r
          · have eq : h-s = 2*(k*c)+c+(r-s) := by omega
            have child := upper k (r-s) (by omega) (by omega)
            rw [eq, child.1, child.2.1]
            have gb := g_bounds (k := k) (r := r-s) hab hba hca
            have gr := g_bounds (k := k) (r := r) hab hba hca
            unfold v; repeat (any_goals split)
            all_goals omega
          · have eq : h-s = 2*(k*c)+(c+r-s) := by omega
            have child := low k (c+r-s) (by omega) (by omega)
            rw [eq, child.1, child.2.1]
            have gm := g_mono (k := k) (r := r) (t := c+r-s) hab hba hca (by omega)
            unfold v; repeat (any_goals split)
            all_goals omega
      · refine ⟨c, ⟨by simp, by omega⟩, ?_, ?_⟩
        · simp only [ceq, big.2.1]
          omega
        · simp only [ceq, big.1]

/-- Score agreement in the range `b ≤ 2*a` and `a+b ≤ c < 2*b`. -/
theorem agreement {a b c : Nat} (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hba : b ≤ 2*a) (hca : a+b ≤ c) (hcb : c < 2*b) (h : Nat) :
    scoreAt [a,b,c] h = Margin (firstAt [a,b,c]) (secondAt [a,b,c]) h := by
  have positive (s : Nat) (hs : s ∈ [a,b,c]) : 0 < s := by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
    rcases hs with rfl | rfl | rfl <;> omega
  have game := actual_avA [a,b,c] positive
  apply margin_eq_score positive game (actual_score [a,b,c] positive) _ h
  intro heap s hs
  have remainder := Nat.mod_lt heap (show 0 < 2*c by omega)
  have decomposition := Nat.mod_add_div heap (2*c)
  have normalize : 2*c*(heap/(2*c)) = 2*((heap/(2*c))*c) := by rw [Nat.mul_assoc, Nat.mul_comm c]
  rw [normalize] at decomposition
  have second : secondAt [a,b,c] heap ≤ firstAt [a,b,c] (heap-s) := by
    by_cases low : heap % (2*c) < c
    · exact (phases game ha hab hbc hba hca hcb heap (heap/(2*c))
        (heap%(2*c)) false low (by simp; omega)).2.2 s hs
    · exact (phases game ha hab hbc hba hca hcb heap (heap/(2*c))
        (heap%(2*c)-c) true (by omega) (by simp; omega)).2.2 s hs
  have first := (game.preferred heap s hs).1
  unfold Margin
  omega

end ShortMove.NearMiddle

end D5.S3.Combinatorics.Games.SubtractionGameConjectureSixteen
