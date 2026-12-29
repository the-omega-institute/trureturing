/- GID: D5/S3/Combinatorics/Games/SubtractionGameTransitions
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Games/SubtractionGameTransitions
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Payoff profiles across the boundaries of the largest-move blocks. -/

import D5.S3.Combinatorics.Games.SubtractionGameShortMoves

namespace D5.S3.Combinatorics.Games.SubtractionGameConjectureSixteen


namespace ShortMove.LargeMove

private def ShiftBounds (a b c : Nat) (A0 B0 : Nat → Nat) : Prop :=
  ∀ r s, r < c → s ∈ [a,b] → r < s →
    A0 (r+(c-s)) ≤ (c-s)+A0 r ∧ B0 r ≤ B0 (r+(c-s)) ∧
    A0 r ≤ A0 (r+(c-s)) ∧ s+B0 (r+(c-s)) ≤ c+B0 r

private theorem shift_of_old_facts {a b c : Nat} {A0 B0 U V : Nat → Nat}
    (ha : 0 < a) (hab : a < b) (hbc : 2*b ≤ c)
    (old : AvA (fun s => s ∈ [a,b]) A0 B0)
    (margin : ∀ n, B0 n ≤ A0 n)
    (firstFloor : ∀ n, b ≤ n → b ≤ A0 n)
    (secondFloor : ∀ n, 2*b ≤ n → b ≤ B0 n)
    (forced : ∀ n, n < b → A0 n = U n ∧ B0 n = V n)
    (band : ∀ v, v < b → A0 (b+v) = b+V v ∧ B0 (b+v) = U v)
    (mono : ∀ r t, r ≤ t → U r ≤ U t)
    (ordered : ∀ r, V r ≤ U r)
    (shift : ∀ r e, V (r+e) ≤ U r+e) : ShiftBounds a b c A0 B0 := by
  have total (n : Nat) : A0 n+B0 n ≤ n := total_payoff (by
    intro s hs
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
    rcases hs with rfl | rfl <;> omega) old n
  intro r s _hr hs hrs
  have sb : s ≤ b := by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
    rcases hs with rfl | rfl <;> omega
  have rb : r < b := by omega
  have eb : b ≤ c-s := by omega
  have ub : b ≤ r+(c-s) := by omega
  have tr := total r
  have tu := total (r+(c-s))
  have mu := margin (r+(c-s))
  have fu := firstFloor (r+(c-s)) ub
  have high : A0 r ≤ A0 (r+(c-s)) ∧ s+B0 (r+(c-s)) ≤ c+B0 r := by omega
  refine ⟨?_, ?_, high⟩
  · by_cases big : 2*b ≤ r+(c-s)
    · have := secondFloor (r+(c-s)) big; omega
    · have eq : r+(c-s) = b+(r+(c-s-b)) := by omega
      have vals := band (r+(c-s-b)) (by omega)
      rw [← eq] at vals
      have fr := forced r rb
      have sh := shift r (c-s-b)
      omega
  · by_cases big : 2*b ≤ r+(c-s)
    · have := secondFloor (r+(c-s)) big; omega
    · have eq : r+(c-s) = b+(r+(c-s-b)) := by omega
      have vals := band (r+(c-s-b)) (by omega)
      rw [← eq] at vals
      have fr := forced r rb
      have mo := mono r (r+(c-s-b)) (by omega)
      have ord := ordered r
      omega

private theorem phases {a b c : Nat} {A0 B0 A B : Nat → Nat}
    (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (old : AvA (fun s => s ∈ [a,b]) A0 B0)
    (pareto : ∀ n s, Legal (fun s => s ∈ [a,b]) n s → B0 n ≤ A0 (n-s))
    (shifts : ShiftBounds a b c A0 B0)
    (game : AvA (fun s => s ∈ [a,b,c]) A B) :
    ∀ h k r (high : Bool), r < c →
      h = 2*(k*c)+(if high then c else 0)+r →
      A h = k*c+(if high then c+B0 r else A0 r) ∧
      B h = k*c+(if high then A0 r else B0 r) ∧
      ∀ s, Legal (fun s => s ∈ [a,b,c]) h s → B h ≤ A (h-s) := by
  have positive (s : Nat) (hs : s ∈ [a,b,c]) : 0 < s := by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
    rcases hs with rfl | rfl | rfl <;> omega
  have total (n : Nat) : A0 n+B0 n ≤ n := total_payoff (by
    intro s hs
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
    rcases hs with rfl | rfl <;> omega) old n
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
    cases high
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at heq ⊢
      have same (s : Nat) (hs : s ∈ [a,b]) (hsr : s ≤ r) :
          A (h-s) = k*c+A0 (r-s) ∧ B (h-s) = k*c+B0 (r-s) := by
        have sp : 0 < s := positive s (by
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs ⊢
          rcases hs with hs | hs
          · exact Or.inl hs
          · exact Or.inr (Or.inl hs))
        have eq : h-s = 2*(k*c)+(r-s) := by omega
        rw [eq]
        exact ⟨(low k (r-s) (by omega) (by omega)).1,
          (low k (r-s) (by omega) (by omega)).2.1⟩
      cases k with
      | zero =>
        simp only [Nat.zero_mul, Nat.zero_add] at heq ⊢ same
        by_cases available : ∃ s, Legal (fun s => s ∈ [a,b]) r s
        · apply NearMiddle.dominant_selected game
          · intro s hs
            have small : s ∈ [a,b] := by
              have := hs.1
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at this ⊢
              have := hs.2
              omega
            have legal : Legal (fun s => s ∈ [a,b]) r s := ⟨small, by have := hs.2; omega⟩
            have child := same s small legal.2
            rw [child.1, child.2]
            exact ⟨(old.preferred r s legal).1, pareto r s legal⟩
          · obtain ⟨s, hs, first, second⟩ := old.selected r available
            have child := same s hs.1 hs.2
            exact ⟨s, ⟨by
                have mem := hs.1
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at mem ⊢
                rcases mem with mem | mem
                · exact Or.inl mem
                · exact Or.inr (Or.inl mem), by have := hs.2; omega⟩,
              by rw [child.2]; omega, by rw [child.1]; omega⟩
        · have none : ¬ ∃ s, Legal (fun s => s ∈ [a,b,c]) h s := by
            rintro ⟨s, hs, le⟩
            apply available
            refine ⟨s, ?_, by omega⟩
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs ⊢
            omega
          have term := game.terminal h none
          have oldterm := old.terminal r available
          exact ⟨by omega, by omega, fun s hs => False.elim (none ⟨s, hs⟩)⟩
      | succ j =>
        have block : (j+1)*c = j*c+c := Nat.succ_mul j c
        have cross (s : Nat) (hs : s ∈ [a,b,c]) (hrs : r < s) :
            A (h-s) = j*c+c+B0 (r+(c-s)) ∧
            B (h-s) = j*c+A0 (r+(c-s)) := by
          have sc : s ≤ c := by
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
            rcases hs with rfl | rfl | rfl <;> omega
          have sp := positive s hs
          have eq : h-s = 2*(j*c)+c+(r+(c-s)) := by omega
          have child := upper j (r+(c-s)) (by omega) (by omega)
          rw [eq]
          exact ⟨by have := child.1; omega, child.2.1⟩
        apply NearMiddle.dominant_selected game
        · intro s hs
          by_cases sc : s = c
          · subst s
            have child := cross c (by simp) hr
            simp only [Nat.sub_self, Nat.add_zero] at child
            rw [child.1, child.2, block]; omega
          · have small : s ∈ [a,b] := by
              have := hs.1
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at this ⊢
              omega
            by_cases sr : s ≤ r
            · have child := same s small sr
              have first := (old.preferred r s ⟨small, sr⟩).1
              have second := pareto r s ⟨small, sr⟩
              rw [child.1, child.2]; omega
            · have child := cross s hs.1 (by omega)
              have bounds := shifts r s hr small (by omega)
              have sb : s ≤ c := by
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at small
                rcases small with rfl | rfl <;> omega
              rw [child.1, child.2, block]; omega
        · have child := cross c (by simp) hr
          simp only [Nat.sub_self, Nat.add_zero] at child
          refine ⟨c, ⟨by simp, by omega⟩, ?_, ?_⟩
          all_goals omega
    · simp only [↓reduceIte] at heq ⊢
      have big := low k r hr (by omega)
      have ceq : h-c = 2*(k*c)+r := by omega
      apply NearMiddle.dominant_selected game
      · intro s hs
        by_cases sc : s = c
        · subst s; rw [ceq, big.1, big.2.1]; omega
        · have small : s ∈ [a,b] := by
            have := hs.1
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at this ⊢
            omega
          have sb : s ≤ b := by
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at small
            rcases small with rfl | rfl <;> omega
          have sp := positive s hs.1
          by_cases sr : s ≤ r
          · have eq : h-s = 2*(k*c)+c+(r-s) := by omega
            have child := upper k (r-s) (by omega) (by omega)
            have tr := total r
            have tc := total (r-s)
            rw [eq, child.1, child.2.1]; omega
          · have eq : h-s = 2*(k*c)+(r+(c-s)) := by omega
            have child := low k (r+(c-s)) (by omega) (by omega)
            have bounds := shifts r s hr small (by omega)
            rw [eq, child.1, child.2.1]; omega
      · refine ⟨c, ⟨by simp, by omega⟩, ?_, ?_⟩
        · simp only [ceq, big.2.1]
          omega
        · simp only [ceq, big.1]

private theorem agreement {a b c : Nat} {A0 B0 : Nat → Nat}
    (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (old : AvA (fun s => s ∈ [a,b]) A0 B0)
    (pareto : ∀ n s, Legal (fun s => s ∈ [a,b]) n s → B0 n ≤ A0 (n-s))
    (shifts : ShiftBounds a b c A0 B0) (h : Nat) :
    scoreAt [a,b,c] h = Margin (firstAt [a,b,c]) (secondAt [a,b,c]) h := by
  have positive (s : Nat) (hs : s ∈ [a,b,c]) : 0 < s := by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
    rcases hs with rfl | rfl | rfl <;> omega
  have game := actual_avA [a,b,c] positive
  apply margin_eq_score positive game (actual_score [a,b,c] positive) _ h
  intro heap s hs
  have rem := Nat.mod_lt heap (show 0 < 2*c by omega)
  have dec := Nat.mod_add_div heap (2*c)
  have norm : 2*c*(heap/(2*c)) = 2*((heap/(2*c))*c) := by
    rw [Nat.mul_assoc, Nat.mul_comm c]
  rw [norm] at dec
  have second : secondAt [a,b,c] heap ≤ firstAt [a,b,c] (heap-s) := by
    by_cases lo : heap%(2*c) < c
    · exact (phases ha hab hbc old pareto shifts game heap (heap/(2*c))
        (heap%(2*c)) false lo (by simp; omega)).2.2 s hs
    · exact (phases ha hab hbc old pareto shifts game heap (heap/(2*c))
        (heap%(2*c)-c) true (by omega) (by simp; omega)).2.2 s hs
  have first := (game.preferred heap s hs).1
  unfold Margin
  omega

end ShortMove.LargeMove


namespace ShortMove.LargeMove

private theorem move_bounds {a b s : Nat} (ha : 0 < a) (hab : a < b)
    (hm : s ∈ [a,b]) : 0 < s ∧ s ≤ b := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
  rcases hm with rfl | rfl <;> omega

private theorem forced_order {a r : Nat} (ha : 0 < a) :
    FarArithmetic.V a r ≤ FarArithmetic.U a r := by
  rw [← TwoMoveBridge.V_add_a (r := r) ha]
  exact FarArithmetic.V_monotone (by omega)

private theorem forced_shift {a : Nat} (ha : 0 < a) (r e : Nat) :
    FarArithmetic.V a (r+e) ≤ FarArithmetic.U a r+e := by
  by_cases he : a ≤ e
  · have step := FarArithmetic.V_stride (r := r) ha he
    have order := forced_order (r := r) ha
    omega
  · have step := FarArithmetic.V_monotone (a := a) (r := r+e) (s := r+a) (by omega)
    rw [TwoMoveBridge.V_add_a ha] at step
    omega

/-- The two-move remainder profiles give score agreement at every heap when `2*b ≤ c`. -/
theorem all_heaps {a b c : Nat} (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (large : 2*b ≤ c) (h : Nat) :
    scoreAt [a,b,c] h = Margin (firstAt [a,b,c]) (secondAt [a,b,c]) h := by
  have positive (s : Nat) (hs : s ∈ [a,b]) : 0 < s := (move_bounds ha hab hs).1
  let A0 := firstAt [a,b]
  let B0 := secondAt [a,b]
  have old : AvA (fun s => s ∈ [a,b]) A0 B0 := actual_avA _ positive
  have minimal (n s : Nat) (hs : Legal (fun s => s ∈ [a,b]) n s) :
      B0 n ≤ A0 (n-s) := TwoMoveBridge.second_minimal old ha (by omega) s hs
  have old_margin (n : Nat) : B0 n ≤ A0 n := by
    have nonnegative := (TwoMoveBridge.margin_bounds old ha (by omega) n).1
    unfold Margin at nonnegative
    omega
  have firstFloor (n : Nat) (hn : b ≤ n) : b ≤ A0 n := by
    have bound := (old.preferred n b ⟨by simp, hn⟩).1
    omega
  have secondFloor (n : Nat) (hn : 2*b ≤ n) : b ≤ B0 n := by
    obtain ⟨s, hs, _, second⟩ := old.selected n ⟨b, by simp, by omega⟩
    have sb := (move_bounds ha hab hs.1).2
    rw [second]
    exact firstFloor (n-s) (by omega)
  have shifts : ShiftBounds a b c A0 B0 :=
    shift_of_old_facts ha hab large old old_margin firstFloor secondFloor
      (TwoMoveBridge.below_bridge old ha (by omega))
      (fun v hv => TwoMoveBridge.next_bridge old ha (by omega) hv)
      (fun _ _ hle => FarArithmetic.U_monotone hle)
      (fun _ => forced_order ha)
      (forced_shift ha)
  exact agreement ha hab hbc old minimal shifts h

end ShortMove.LargeMove


/-- Score agreement at every heap when `b ≤ 2*a`. -/
theorem df16_first_branch {a b c : Nat} (ha : 0 < a) (hab : a < b)
    (hbc : b < c) (hnear : b ≤ 2*a) (h : Nat) :
    ShortMove.scoreAt [a,b,c] h =
      ShortMove.Margin (ShortMove.firstAt [a,b,c]) (ShortMove.secondAt [a,b,c]) h := by
  by_cases large : 2*b ≤ c
  · exact ShortMove.LargeMove.all_heaps ha hab hbc large h
  · by_cases close : c ≤ a+b
    · exact ShortMove.three_move_sum_bound_agreement ha hab hbc hnear close h
    · exact ShortMove.NearMiddle.agreement ha hab hbc hnear (by omega) (by omega) h



namespace ShortMove.MiddleRange

/-- Starting below `b` at `r`, the first crossing in strides of `d` occurs after
`index` strides and lands at `b + residual`. -/
def Cross (b d r index residual : Nat) : Prop :=
  0 < index ∧ r < b ∧ r + index*d = b + residual ∧ residual < d

theorem cross_unique {b d r index₁ residual₁ index₂ residual₂ : Nat}
    (_positive : 0 < d)
    (first : Cross b d r index₁ residual₁)
    (second : Cross b d r index₂ residual₂) :
    index₁ = index₂ ∧ residual₁ = residual₂ := by
  obtain ⟨_, _, eq₁, bound₁⟩ := first
  obtain ⟨_, _, eq₂, bound₂⟩ := second
  have indexEq : index₁ = index₂ := by
    by_cases less : index₁ < index₂
    · have scaled := Nat.mul_le_mul_right d less
      rw [Nat.succ_mul] at scaled
      omega
    · by_cases greater : index₂ < index₁
      · have scaled := Nat.mul_le_mul_right d greater
        rw [Nat.succ_mul] at scaled
        omega
      · omega
  subst index₂
  exact ⟨rfl, by omega⟩

private theorem cross_shift {b d r index residual : Nat}
    (crossing : Cross b d r index residual) (below : r+d < b) :
    Cross b d (r+d) (index-1) residual := by
  obtain ⟨positive, _, equation, bound⟩ := crossing
  have more : 1 < index := by
    by_cases one : index = 1
    · simp only [one, Nat.one_mul] at equation
      omega
    · omega
  have product : index*d = (index-1)*d+d := by
    calc
      index*d = ((index-1)+1)*d := congrArg (fun value => value*d) (by omega)
      _ = (index-1)*d+d := by rw [Nat.add_mul, Nat.one_mul]
  exact ⟨by omega, below, by omega, bound⟩

theorem cross_boundary {b d r : Nat} (below : r < b) (crossing : b ≤ r+d) :
    Cross b d r 1 (r+d-b) := by
  exact ⟨by omega, below, by omega, by omega⟩

theorem schedule_shift {b d : Nat} {index residual : Nat → Nat}
    (positive : 0 < d)
    (schedule : ∀ r, r < b → Cross b d r (index r) (residual r))
    {r : Nat} (below : r+d < b) :
    index r = index (r+d)+1 ∧ residual r = residual (r+d) := by
  have original := schedule r (by omega)
  have shifted := cross_shift original below
  have unique := cross_unique positive shifted (schedule (r+d) below)
  have indexPositive := original.1
  omega

def crossedFirst (b d : Nat) (V index residual : Nat → Nat) (r : Nat) : Int :=
  (b : Int) + V (residual r) - (index r*d : Nat)

def first (b d : Nat) (U V index residual : Nat → Nat) (block r : Nat) : Int :=
  if index r ≤ block then max (U r : Int) (crossedFirst b d V index residual r)
  else U r

def second (U V index residual : Nat → Nat) (block r : Nat) : Nat :=
  if index r ≤ block then min (V r) (U (residual r)) else V r

theorem first_nonnegative (b d : Nat) (U V index residual : Nat → Nat)
    (block r : Nat) : 0 ≤ first b d U V index residual block r := by
  unfold first
  split
  · have lower := Int.le_max_left (U r : Int) (crossedFirst b d V index residual r)
    omega
  · omega

theorem crossedFirst_shift {b d : Nat} {V index residual : Nat → Nat}
    (positive : 0 < d)
    (schedule : ∀ r, r < b → Cross b d r (index r) (residual r))
    {r : Nat} (below : r+d < b) :
    crossedFirst b d V index residual (r+d) =
      crossedFirst b d V index residual r + d := by
  obtain ⟨indices, residuals⟩ := schedule_shift positive schedule below
  unfold crossedFirst
  rw [indices, residuals, Nat.add_mul, Nat.one_mul]
  omega

theorem high_b_shift {b d : Nat} {U V index residual : Nat → Nat}
    (positive : 0 < d)
    (schedule : ∀ r, r < b → Cross b d r (index r) (residual r))
    {block r : Nat} (below : r+d < b)
    (first_mono : U r ≤ U (r+d))
    (second_stride : V (r+d) ≤ V r+d) :
    first b d U V index residual block r ≤ first b d U V index residual block (r+d) ∧
    second U V index residual block (r+d) ≤ second U V index residual block r+d := by
  obtain ⟨indices, residuals⟩ := schedule_shift positive schedule below
  have shifted := crossedFirst_shift (V := V) positive schedule below
  unfold first second
  rw [residuals]
  by_cases current : index r ≤ block
  · have next : index (r+d) ≤ block := by omega
    simp only [current, next, ↓reduceIte]
    rw [Int.max_def, Int.max_def, Nat.min_def, Nat.min_def]
    repeat (any_goals split)
    all_goals omega
  · simp only [current, ↓reduceIte]
    by_cases next : index (r+d) ≤ block
    · simp only [next, ↓reduceIte]
      rw [Int.max_def, Nat.min_def]
      repeat (any_goals split)
      all_goals omega
    · simp only [next, ↓reduceIte]
      omega

theorem selected_attains {b d : Nat} {U V index residual : Nat → Nat}
    {block r : Nat}
    (comparable : ((U r : Int) ≤ crossedFirst b d V index residual r ∧
        U (residual r) ≤ V r) ∨
      (crossedFirst b d V index residual r ≤ (U r : Int) ∧
        V r ≤ U (residual r))) :
    (first b d U V index residual block r = U r ∧
      second U V index residual block r = V r) ∨
    (index r ≤ block ∧
      first b d U V index residual block r = crossedFirst b d V index residual r ∧
      second U V index residual block r = U (residual r)) := by
  unfold first second
  by_cases available : index r ≤ block
  · simp only [available, ↓reduceIte, true_and]
    rw [Int.max_def, Nat.min_def]
    repeat (any_goals split)
    all_goals omega
  · simp [available]


end ShortMove.MiddleRange


namespace ShortMove.MiddleRange

def index (b d r : Nat) : Nat := (b-r-1)/d+1

def residual (b d r : Nat) : Nat := d - 1 - (b-r-1)%d

theorem actual_schedule {b d : Nat} (positive : 0 < d) :
    ∀ r, r < b → Cross b d r (index b d r) (residual b d r) := by
  intro r below
  have div := Nat.mod_add_div (b-r-1) d
  have rem := Nat.mod_lt (b-r-1) positive
  have mul : (b-r-1)/d*d = d*((b-r-1)/d) := Nat.mul_comm _ _
  unfold Cross index residual
  refine ⟨Nat.succ_pos _, below, ?_, by omega⟩
  rw [Nat.add_mul, Nat.one_mul, mul]
  omega

end ShortMove.MiddleRange


namespace ShortMove.PhaseTransport

/-- Initial values and move comparisons for transporting two payoff profiles through
alternating blocks of width `c`. -/
structure ProfileSteps (a b c : Nat) (A0 B0 : Nat → Nat)
    (P Q : Nat → Nat → Nat) : Prop where
  initial : ∀ r, r < c → P 0 r = A0 r ∧ Q 0 r = B0 r
  profile_bound : ∀ k r, r < c → P k r ≤ r
  odd_crossover : ∀ k r s, r < c → s ∈ [a,b] → r < s →
    P k r ≤ P k (r+c-s) ∧ s+Q k (r+c-s) ≤ c+Q k r
  even_same : ∀ k r s, r < c → s ∈ [a,b] → s ≤ r →
    s+Q (k+1) (r-s) ≤ P (k+1) r ∧ Q (k+1) r ≤ P (k+1) (r-s)
  even_wrap : ∀ k r s, r < c → s ∈ [a,b] → r < s →
    (s+P k (r+c-s) : Int)-c ≤ (P (k+1) r : Int) ∧
      Q (k+1) r ≤ Q k (r+c-s)
  even_c : ∀ k r, r < c →
    P k r ≤ P (k+1) r ∧ Q (k+1) r ≤ Q k r
  even_attains : ∀ k r, r < c →
    (P (k+1) r = P k r ∧ Q (k+1) r = Q k r) ∨
    (r < b ∧ (P (k+1) r : Int) = (b+P k (r+c-b) : Int)-c ∧
      Q (k+1) r = Q k (r+c-b))

private theorem phases {a b c : Nat} {A0 B0 A B : Nat → Nat} {P Q : Nat → Nat → Nat}
    (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (old : AvA (fun s => s ∈ [a,b]) A0 B0)
    (steps : ProfileSteps a b c A0 B0 P Q)
    (game : AvA (fun s => s ∈ [a,b,c]) A B) :
    ∀ h k r (high : Bool), r < c →
      h = 2*(k*c)+(if high then c else 0)+r →
      A h = k*c+(if high then c+Q k r else P k r) ∧
      B h = k*c+(if high then P k r else Q k r) ∧
      ∀ s, Legal (fun s => s ∈ [a,b,c]) h s → B h ≤ A (h-s) := by
  have positive (s : Nat) (hs : s ∈ [a,b,c]) : 0 < s := by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
    rcases hs with rfl | rfl | rfl <;> omega
  have embed (s : Nat) (hs : s ∈ [a,b]) : s ∈ [a,b,c] := by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs ⊢
    rcases hs with hs | hs
    · exact Or.inl hs
    · exact Or.inr (Or.inl hs)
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
    cases high
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at heq ⊢
      have same (s : Nat) (hs : s ∈ [a,b]) (hsr : s ≤ r) :
          A (h-s) = k*c+P k (r-s) ∧ B (h-s) = k*c+Q k (r-s) := by
        have sp := positive s (embed s hs)
        have eq : h-s = 2*(k*c)+(r-s) := by omega
        have child := low k (r-s) (by omega) (by omega)
        rw [eq]
        exact ⟨child.1, child.2.1⟩
      cases k with
      | zero =>
        simp only [Nat.zero_mul, Nat.zero_add] at heq ⊢ same
        have initial := steps.initial r hr
        rw [initial.1, initial.2]
        by_cases available : ∃ s, Legal (fun s => s ∈ [a,b]) r s
        · apply NearMiddle.dominant_selected game
          · intro s hs
            have small : s ∈ [a,b] := by
              have := hs.1
              have := hs.2
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at *
              omega
            have legal : Legal (fun s => s ∈ [a,b]) r s := ⟨small, by have := hs.2; omega⟩
            have child := same s small legal.2
            have initChild := steps.initial (r-s) (by omega)
            rw [child.1, child.2, initChild.1, initChild.2]
            exact ⟨(old.preferred r s legal).1,
              TwoMoveBridge.second_minimal old ha (by omega) s legal⟩
          · obtain ⟨s, hs, first, second⟩ := old.selected r available
            have child := same s hs.1 hs.2
            have initChild := steps.initial (r-s) (by omega)
            refine ⟨s, ⟨embed s hs.1, by have := hs.2; omega⟩, ?_, ?_⟩
            · rw [child.2, initChild.2]; omega
            · rw [child.1, initChild.1]; omega
        · have none : ¬ ∃ s, Legal (fun s => s ∈ [a,b,c]) h s := by
            rintro ⟨s, hs, le⟩
            apply available
            refine ⟨s, ?_, by omega⟩
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs ⊢
            omega
          have term := game.terminal h none
          have oldterm := old.terminal r available
          exact ⟨by omega, by omega, fun s hs => False.elim (none ⟨s, hs⟩)⟩
      | succ j =>
        have block : (j+1)*c = j*c+c := Nat.succ_mul j c
        have cross (s : Nat) (hs : s ∈ [a,b,c]) (hrs : r < s) :
            A (h-s) = j*c+c+Q j (r+c-s) ∧
            B (h-s) = j*c+P j (r+c-s) := by
          have sc : s ≤ c := by
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
            rcases hs with rfl | rfl | rfl <;> omega
          have sp := positive s hs
          have eq : h-s = 2*(j*c)+c+(r+c-s) := by omega
          have child := upper j (r+c-s) (by omega) (by omega)
          rw [eq]
          exact ⟨by have := child.1; omega, child.2.1⟩
        apply NearMiddle.dominant_selected game
        · intro s hs
          by_cases sc : s = c
          · subst s
            have child := cross c (by simp) hr
            simp only [Nat.add_sub_cancel] at child
            have bounds := steps.even_c j r hr
            rw [child.1, child.2, block]; omega
          · have small : s ∈ [a,b] := by
              have := hs.1
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at this ⊢
              omega
            by_cases sr : s ≤ r
            · have child := same s small sr
              have bounds := steps.even_same j r s hr small sr
              rw [child.1, child.2]; omega
            · have child := cross s hs.1 (by omega)
              have bounds := steps.even_wrap j r s hr small (by omega)
              rw [child.1, child.2, block]; omega
        · rcases steps.even_attains j r hr with unchanged | wrap
          · have child := cross c (by simp) hr
            simp only [Nat.add_sub_cancel] at child
            refine ⟨c, ⟨by simp, by omega⟩, ?_, ?_⟩
            all_goals omega
          · have child := cross b (by simp) wrap.1
            refine ⟨b, ⟨by simp, by omega⟩, ?_, ?_⟩
            all_goals omega
    · simp only [↓reduceIte] at heq ⊢
      have big := low k r hr (by omega)
      have ceq : h-c = 2*(k*c)+r := by omega
      apply NearMiddle.dominant_selected game
      · intro s hs
        by_cases sc : s = c
        · subst s; rw [ceq, big.1, big.2.1]; omega
        · have small : s ∈ [a,b] := by
            have := hs.1
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at this ⊢
            omega
          have sb : s ≤ b := by
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at small
            rcases small with rfl | rfl <;> omega
          have sp := positive s hs.1
          by_cases sr : s ≤ r
          · have eq : h-s = 2*(k*c)+c+(r-s) := by omega
            have child := upper k (r-s) (by omega) (by omega)
            have bound := steps.profile_bound k r hr
            have childBound := steps.profile_bound k (r-s) (by omega)
            rw [eq, child.1, child.2.1]; omega
          · have eq : h-s = 2*(k*c)+(r+c-s) := by omega
            have child := low k (r+c-s) (by omega) (by omega)
            have bounds := steps.odd_crossover k r s hr small (by omega)
            rw [eq, child.1, child.2.1]; omega
      · refine ⟨c, ⟨by simp, by omega⟩, ?_, ?_⟩
        · simp only [ceq, big.2.1]
          omega
        · simp only [ceq, big.1]

/-- The profile comparisons give a common optimum for the score and payoff recurrences. -/
theorem agreement {a b c : Nat} {A0 B0 : Nat → Nat} {P Q : Nat → Nat → Nat}
    (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (old : AvA (fun s => s ∈ [a,b]) A0 B0)
    (steps : ProfileSteps a b c A0 B0 P Q) (h : Nat) :
    scoreAt [a,b,c] h = Margin (firstAt [a,b,c]) (secondAt [a,b,c]) h := by
  have positive (s : Nat) (hs : s ∈ [a,b,c]) : 0 < s := by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
    rcases hs with rfl | rfl | rfl <;> omega
  have game := actual_avA [a,b,c] positive
  apply margin_eq_score positive game (actual_score [a,b,c] positive) _ h
  intro heap s hs
  have remainder := Nat.mod_lt heap (show 0 < 2*c by omega)
  have decomposition := Nat.mod_add_div heap (2*c)
  have normalize : 2*c*(heap/(2*c)) = 2*((heap/(2*c))*c) := by
    rw [Nat.mul_assoc, Nat.mul_comm c]
  rw [normalize] at decomposition
  have second : secondAt [a,b,c] heap ≤ firstAt [a,b,c] (heap-s) := by
    by_cases low : heap%(2*c) < c
    · exact (phases ha hab hbc old steps game heap (heap/(2*c))
        (heap%(2*c)) false low (by simp; omega)).2.2 s hs
    · exact (phases ha hab hbc old steps game heap (heap/(2*c))
        (heap%(2*c)-c) true (by omega) (by simp; omega)).2.2 s hs
  have first := (game.preferred heap s hs).1
  unfold Margin
  omega


end ShortMove.PhaseTransport

end D5.S3.Combinatorics.Games.SubtractionGameConjectureSixteen
