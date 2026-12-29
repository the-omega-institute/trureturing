/- GID: D5/S3/Combinatorics/Games/SubtractionGameConjectureSixteen
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Games/SubtractionGameConjectureSixteen
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Both spacing conditions in Conjecture 16 give score agreement at every heap. -/

import D5.S3.Combinatorics.Games.SubtractionGameTransitions

namespace D5.S3.Combinatorics.Games.SubtractionGameConjectureSixteen


namespace ShortMove.FarProfile

/-- Two-move payoffs and the first crossing of `b` in strides of `d = c - b`. -/
private structure Data where
  a : Nat
  b : Nat
  d : Nat
  A : Nat → Nat
  B : Nat → Nat
  index : Nat → Nat
  residual : Nat → Nat
  positive : 0 < a
  far : 2*a < b
  stride : a ≤ d
  short : d < b
  game : AvA (fun s => s ∈ [a,b]) A B
  schedule : ∀ r, r < b → MiddleRange.Cross b d r (index r) (residual r)

private def P (data : Data) (k r : Nat) : Nat :=
  if r < data.b then
    (MiddleRange.first data.b data.d (FarArithmetic.U data.a)
      (FarArithmetic.V data.a) data.index data.residual k r).toNat
  else data.A r

private def Q (data : Data) (k r : Nat) : Nat :=
  if r < data.b then
    MiddleRange.second (FarArithmetic.U data.a) (FarArithmetic.V data.a)
      data.index data.residual k r
  else data.B r

variable (data : Data)

private theorem P_low {k r : Nat} (below : r < data.b) :
    (P data k r : Int) = MiddleRange.first data.b data.d
      (FarArithmetic.U data.a) (FarArithmetic.V data.a) data.index data.residual k r := by
  simp only [P, below, ↓reduceIte]
  exact Int.toNat_of_nonneg (MiddleRange.first_nonnegative _ _ _ _ _ _ _ _)

private theorem zero (r : Nat) : P data 0 r = data.A r ∧ Q data 0 r = data.B r := by
  by_cases below : r < data.b
  · have crossing := data.schedule r below
    have old := TwoMoveBridge.below_bridge data.game data.positive (by have := data.far; omega) r below
    have unavailable : ¬ data.index r ≤ 0 := by have := crossing.1; omega
    simp [P, Q, below, MiddleRange.first, MiddleRange.second, unavailable, old]
  · simp [P, Q, below]

private theorem pareto (k r : Nat) : data.A r ≤ P data k r ∧ Q data k r ≤ data.B r := by
  by_cases below : r < data.b
  · have old := TwoMoveBridge.below_bridge data.game data.positive (by have := data.far; omega) r below
    have first := P_low data (k := k) below
    simp only [Q, below, ↓reduceIte]
    unfold MiddleRange.first at first
    unfold MiddleRange.second
    split <;> rename_i available
    · simp only [available, ↓reduceIte] at first
      have lower := Int.le_max_left (FarArithmetic.U data.a r : Int)
        (MiddleRange.crossedFirst data.b data.d (FarArithmetic.V data.a) data.index data.residual r)
      have upper := Nat.min_le_left (FarArithmetic.V data.a r) (FarArithmetic.U data.a (data.residual r))
      omega
    · simp only [available, ↓reduceIte] at first
      omega
  · simp [P, Q, below]

private theorem bounds (k r : Nat) : P data k r ≤ r ∧ 0 ≤ Q data k r := by
  by_cases below : r < data.b
  · have crossing := data.schedule r below
    have identity := FarArithmetic.forced_identity data.a r
    have residualIdentity := FarArithmetic.forced_identity data.a (data.residual r)
    have equation := crossing.2.2.1
    have first := P_low data (k := k) below
    unfold MiddleRange.first MiddleRange.crossedFirst at first
    split at first
    · rw [Int.max_def] at first
      split at first <;> omega
    · omega
  · have total := total_payoff (fun s member => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
      rcases member with rfl | rfl <;> have := data.positive <;> have := data.far <;> omega) data.game r
    simp only [P, below, ↓reduceIte]
    omega

private theorem monotone {k next r : Nat} (ordered : k ≤ next) :
    P data k r ≤ P data next r ∧ Q data next r ≤ Q data k r := by
  by_cases below : r < data.b
  · have first := P_low data (k := k) below
    have nextFirst := P_low data (k := next) below
    simp only [Q, below, ↓reduceIte]
    unfold MiddleRange.first at first nextFirst
    unfold MiddleRange.second
    by_cases available : data.index r ≤ k
    · have later : data.index r ≤ next := by omega
      simp only [available, later, ↓reduceIte] at *
      omega
    · simp only [available, ↓reduceIte] at *
      by_cases later : data.index r ≤ next
      · simp only [later, ↓reduceIte] at *
        have lower := Int.le_max_left (FarArithmetic.U data.a r : Int)
          (MiddleRange.crossedFirst data.b data.d (FarArithmetic.V data.a) data.index data.residual r)
        have upper := Nat.min_le_left (FarArithmetic.V data.a r) (FarArithmetic.U data.a (data.residual r))
        omega
      · simp only [later, ↓reduceIte] at *
        omega
  · simp [P, Q, below]

private theorem even_small (k r s : Nat) (member : s ∈ [data.a,data.b]) (legal : s ≤ r) :
    s + Q data (k+1) (r-s) ≤ P data (k+1) r ∧
    Q data (k+1) r ≤ P data (k+1) (r-s) := by
  have parent := pareto data (k+1) r
  have child := pareto data (k+1) (r-s)
  have preferred := (data.game.preferred r s ⟨member, legal⟩).1
  have minimal := TwoMoveBridge.second_minimal data.game data.positive
    (by have := data.far; omega) s ⟨member, legal⟩
  omega

private theorem c_candidate (k r : Nat) :
    P data k r ≤ P data (k+1) r ∧ Q data (k+1) r ≤ Q data k r :=
  monotone data (by omega)

private theorem selected (k r : Nat) (below : r < data.b) :
    (P data k r = FarArithmetic.U data.a r ∧ Q data k r = FarArithmetic.V data.a r) ∨
    (data.index r ≤ k ∧
      (P data k r : Int) = MiddleRange.crossedFirst data.b data.d
        (FarArithmetic.V data.a) data.index data.residual r ∧
      Q data k r = FarArithmetic.U data.a (data.residual r)) := by
  have crossing := data.schedule r below
  have comparable := FarArithmetic.candidates_comparable data.positive crossing.2.2.1
  have choice := MiddleRange.selected_attains (block := k)
    (show ((FarArithmetic.U data.a r : Int) ≤ MiddleRange.crossedFirst data.b data.d
        (FarArithmetic.V data.a) data.index data.residual r ∧
        FarArithmetic.U data.a (data.residual r) ≤ FarArithmetic.V data.a r) ∨
      (MiddleRange.crossedFirst data.b data.d (FarArithmetic.V data.a) data.index data.residual r ≤
        (FarArithmetic.U data.a r : Int) ∧
        FarArithmetic.V data.a r ≤ FarArithmetic.U data.a (data.residual r)) from comparable)
  have first := P_low data (k := k) below
  simp only [Q, below, ↓reduceIte]
  rcases choice with old | crossed
  · left; constructor <;> omega
  · right; exact ⟨crossed.1, by omega, crossed.2.2⟩

private theorem odd_b_low (k r : Nat) (below : r+data.d < data.b) :
    P data k r ≤ P data k (r+data.d) ∧
    Q data k (r+data.d) ≤ Q data k r + data.d := by
  have first := P_low data (k := k) (r := r) (by omega)
  have nextFirst := P_low data (k := k) below
  have shift := MiddleRange.high_b_shift (by have := data.positive; have := data.stride; omega)
    data.schedule (block := k) below (FarArithmetic.U_monotone (a := data.a) (by omega))
    (FarArithmetic.V_stride data.positive data.stride)
  simp only [Q, show r < data.b by omega, below, ↓reduceIte]
  omega

private theorem unchanged_unless_crossing (k r : Nat) (notNew : data.index r ≠ k+1) :
    P data (k+1) r = P data k r ∧ Q data (k+1) r = Q data k r := by
  have same : (data.index r ≤ k+1) = (data.index r ≤ k) := propext (by omega)
  simp only [P, Q, MiddleRange.first, MiddleRange.second, same]
  exact ⟨trivial, trivial⟩

private theorem high (k r : Nat) (above : data.b ≤ r) :
    P data k r = data.A r ∧ Q data k r = data.B r := by
  simp [P, Q, show ¬ r < data.b by omega]

private theorem odd_crossover (k r s : Nat) (member : s ∈ [data.a,data.b])
    (wrap : r < s) (_range : r < data.b+data.d) :
    P data k r ≤ P data k (r+data.b+data.d-s) ∧
    s + Q data k (r+data.b+data.d-s) ≤ data.b+data.d+Q data k r := by
  have pos := data.positive
  have far := data.far
  have stride := data.stride
  have short := data.short
  have bound := bounds data k r
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
  have highCase : ∀ u, data.b ≤ u → u < data.b+data.d →
      P data k r ≤ P data k u ∧ Q data k u ≤ u-data.b := by
    intro u above upper
    have old := TwoMoveBridge.next_bridge data.game pos (by omega) (v := u-data.b) (by omega)
    have identity := FarArithmetic.forced_identity data.a (u-data.b)
    have eq : data.b+(u-data.b) = u := by omega
    rw [eq] at old
    have prof := high data k u above
    have rb : r < data.b := by rcases member with member | member <;> omega
    omega
  rcases member with rfl | rfl
  · have comparison := highCase (r+data.b+data.d-data.a) (by omega) (by omega)
    omega
  · by_cases above : data.b ≤ r+data.d
    · have comparison := highCase (r+data.d) above (by omega)
      have eq : r+data.b+data.d-data.b = r+data.d := by omega
      rw [eq]
      omega
    · have comparison := odd_b_low data k r (by omega)
      have eq : r+data.b+data.d-data.b = r+data.d := by omega
      rw [eq]
      omega

private theorem even_b_low (k r : Nat) (below : r+data.d < data.b) :
    (P data k (r+data.d) : Int)-data.d ≤ P data (k+1) r ∧
    Q data (k+1) r ≤ Q data k (r+data.d) := by
  have positive : 0 < data.d := by have := data.positive; have := data.stride; omega
  obtain ⟨indices, residuals⟩ := MiddleRange.schedule_shift positive data.schedule below
  have shifted := MiddleRange.crossedFirst_shift (V := FarArithmetic.V data.a) positive data.schedule below
  have parent := P_low data (k := k+1) (r := r) (by omega)
  have child := P_low data (k := k) below
  have firstStride := FarArithmetic.U_stride (r := r) data.positive data.stride
  have secondMono := FarArithmetic.V_monotone (a := data.a) (show r ≤ r+data.d by omega)
  have available : (data.index r ≤ k+1) = (data.index (r+data.d) ≤ k) := propext (by omega)
  simp only [Q, show r < data.b by omega, below, ↓reduceIte]
  unfold MiddleRange.first at parent child
  unfold MiddleRange.second
  simp only [available] at parent ⊢
  rw [residuals]
  by_cases active : data.index (r+data.d) ≤ k
  · simp only [active, ↓reduceIte] at parent child ⊢
    rw [Int.max_def] at parent child
    rw [Nat.min_def, Nat.min_def]
    repeat (any_goals split)
    all_goals split at parent <;> split at child <;> omega
  · simp only [active, ↓reduceIte] at parent child ⊢
    omega

private theorem even_b_high (k r : Nat) (below : r < data.b) (above : data.b ≤ r+data.d) :
    (P data k (r+data.d) : Int)-data.d ≤ P data (k+1) r ∧
    Q data (k+1) r ≤ Q data k (r+data.d) := by
  have positive : 0 < data.d := by have := data.positive; have := data.stride; omega
  have boundary := MiddleRange.cross_boundary (d := data.d) below above
  obtain ⟨indices, residuals⟩ := MiddleRange.cross_unique positive (data.schedule r below) boundary
  have old := TwoMoveBridge.next_bridge data.game data.positive (by have := data.far; omega)
    (v := r+data.d-data.b) (by have := data.short; omega)
  rw [show data.b+(r+data.d-data.b) = r+data.d by omega] at old
  have child := high data k (r+data.d) above
  have parent := P_low data (k := k+1) below
  rw [child.1, child.2]
  simp only [Q, below, ↓reduceIte]
  unfold MiddleRange.first MiddleRange.crossedFirst at parent
  unfold MiddleRange.second
  simp only [indices, residuals, show 1 ≤ k+1 by omega, ↓reduceIte, Nat.one_mul] at parent ⊢
  have lower := Int.le_max_right (FarArithmetic.U data.a r : Int)
    ((data.b : Int)+FarArithmetic.V data.a (r+data.d-data.b)-data.d)
  have upper := Nat.min_le_right (FarArithmetic.V data.a r)
    (FarArithmetic.U data.a (r+data.d-data.b))
  omega

private theorem even_b (k r : Nat) (below : r < data.b) :
    (data.b + (P data k (r+data.d) : Int))-(data.b+data.d) ≤ P data (k+1) r ∧
    Q data (k+1) r ≤ Q data k (r+data.d) := by
  by_cases above : data.b ≤ r+data.d
  · have result := even_b_high data k r below above; omega
  · have result := even_b_low data k r (by omega); omega


end ShortMove.FarProfile


namespace ShortMove.FarProfile

private theorem even_a (data : Data) (k r : Nat) (wrap : r < data.a) :
    (data.a + (P data k (r+data.b+data.d-data.a) : Int))-(data.b+data.d) ≤
      P data (k+1) r ∧
    Q data (k+1) r ≤ Q data k (r+data.b+data.d-data.a) := by
  have positive := data.positive
  have far := data.far
  have stride := data.stride
  have short := data.short
  let v := r+data.d-data.a
  have vlt : v < data.d := by dsimp [v]; omega
  have old := TwoMoveBridge.next_bridge data.game positive (by omega) (v := v) (by omega)
  have low := TwoMoveBridge.below_bridge data.game positive (by omega) r (by omega)
  have vr : FarArithmetic.V data.a r = 0 := by
    simp [FarArithmetic.V, Nat.div_eq_of_lt wrap]
  have qzero : Q data (k+1) r = 0 := by
    have bound := (pareto data (k+1) r).2
    omega
  have boundV : FarArithmetic.V data.a v ≤ data.d-data.a := by
    by_cases small : data.d < 2*data.a
    · have quotient : v/data.a < 2 := (Nat.div_lt_iff_lt_mul positive).2 (by omega)
      simp [FarArithmetic.V, Nat.div_eq_of_lt quotient]
    · have identity := FarArithmetic.forced_identity data.a v
      have order : FarArithmetic.V data.a v ≤ FarArithmetic.U data.a v := by
        rw [← TwoMoveBridge.V_add_a positive]
        exact FarArithmetic.V_monotone (by omega)
      omega
  have eq : r+data.b+data.d-data.a = data.b+v := by dsimp [v]; omega
  rw [eq]
  have child := high data k (data.b+v) (by omega)
  omega

private theorem attains (data : Data) (k r : Nat) :
    (P data (k+1) r = P data k r ∧ Q data (k+1) r = Q data k r) ∨
    (r < data.b ∧
      (P data (k+1) r : Int) = (data.b + (P data k (r+data.d) : Int))-(data.b+data.d) ∧
      Q data (k+1) r = Q data k (r+data.d)) := by
  by_cases below : r < data.b
  · by_cases new : data.index r = k+1
    · have previous : P data k r = FarArithmetic.U data.a r ∧ Q data k r = FarArithmetic.V data.a r := by
        rcases selected data k r below with old | crossing
        · exact old
        · have := crossing.1
          omega
      rcases selected data (k+1) r below with old | crossing
      · left
        omega
      · right
        refine ⟨below, ?_⟩
        have positive : 0 < data.d := by
          have := data.positive
          have := data.stride
          omega
        by_cases childBelow : r+data.d < data.b
        · obtain ⟨indices, residuals⟩ := MiddleRange.schedule_shift positive data.schedule childBelow
          have available : data.index (r+data.d) ≤ k := by omega
          have shifted := MiddleRange.crossedFirst_shift (V := FarArithmetic.V data.a)
            positive data.schedule childBelow
          have childFirst := P_low data (k := k) childBelow
          unfold MiddleRange.first at childFirst
          rw [ite_eq_left available] at childFirst
          have childLower := Int.le_max_right (FarArithmetic.U data.a (r+data.d) : Int)
            (MiddleRange.crossedFirst data.b data.d (FarArithmetic.V data.a)
              data.index data.residual (r+data.d))
          have childSecond : Q data k (r+data.d) ≤ FarArithmetic.U data.a (data.residual r) := by
            simp only [Q, childBelow, ↓reduceIte, MiddleRange.second, available, residuals]
            exact Nat.min_le_right _ _
          have limit := even_b_low data k r childBelow
          omega
        · have above : data.b ≤ r+data.d := by omega
          have boundary := MiddleRange.cross_boundary (d := data.d) below above
          obtain ⟨indices, residuals⟩ := MiddleRange.cross_unique positive (data.schedule r below) boundary
          have old := TwoMoveBridge.next_bridge data.game data.positive (by have := data.far; omega)
            (v := r+data.d-data.b) (by have := data.short; omega)
          rw [show data.b+(r+data.d-data.b) = r+data.d by omega] at old
          have child := high data k (r+data.d) above
          unfold MiddleRange.crossedFirst at crossing
          rw [indices, residuals, Nat.one_mul] at crossing
          omega
    · exact Or.inl (unchanged_unless_crossing data k r new)
  · left
    have parent := high data (k+1) r (by omega)
    have child := high data k r (by omega)
    omega

end ShortMove.FarProfile


namespace ShortMove

/-- First-crossing profiles give score agreement for `[a,b,b+d]` when
`2*a < b` and `a ≤ d < b`. -/
private theorem far_middle_agreement {a b d : Nat} (ha : 0 < a) (far : 2*a < b)
    (stride : a ≤ d) (short : d < b) (h : Nat) :
    scoreAt [a,b,b+d] h = Margin (firstAt [a,b,b+d]) (secondAt [a,b,b+d]) h := by
  have positive (s : Nat) (hs : s ∈ [a,b]) : 0 < s := by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
    rcases hs with rfl | rfl <;> omega
  let A0 := firstAt [a,b]
  let B0 := secondAt [a,b]
  have old : AvA (fun s => s ∈ [a,b]) A0 B0 := actual_avA _ positive
  let data : FarProfile.Data :=
    { a := a
      b := b
      d := d
      A := A0
      B := B0
      index := MiddleRange.index b d
      residual := MiddleRange.residual b d
      positive := ha
      far := far
      stride := stride
      short := short
      game := old
      schedule := MiddleRange.actual_schedule (by omega) }
  have steps : PhaseTransport.ProfileSteps a b (b+d) A0 B0
      (FarProfile.P data) (FarProfile.Q data) := by
    constructor
    · intro r _
      exact FarProfile.zero data r
    · intro k r _
      exact (FarProfile.bounds data k r).1
    · intro k r s hr hs wrap
      simpa only [Nat.add_assoc] using FarProfile.odd_crossover data k r s hs wrap hr
    · intro k r s _ hs legal
      exact FarProfile.even_small data k r s hs legal
    · intro k r s _ hs wrap
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
      rcases hs with member | member

      · subst s
        have comparison := FarProfile.even_a data k r wrap
        change ((a : Int) + FarProfile.P data k (r+b+d-a)) - ((b : Int)+d) ≤
          FarProfile.P data (k+1) r ∧
          FarProfile.Q data (k+1) r ≤ FarProfile.Q data k (r+b+d-a) at comparison
        rw [Nat.add_assoc r b d] at comparison
        omega


      · subst s
        rw [show r+(b+d)-b = r+d by omega]

        exact FarProfile.even_b data k r wrap
    · intro k r _
      exact FarProfile.c_candidate data k r
    · intro k r _
      rw [show r+(b+d)-b = r+d by omega]
      exact FarProfile.attains data k r
  exact PhaseTransport.agreement ha (by omega) (by omega) old steps h

end ShortMove



private theorem score_agreement (a b c : Nat) (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hypothesis : b ≤ 2*a ∨ c ≥ b+a) (h : Nat) :
    ShortMove.scoreAt [a,b,c] h =
      ShortMove.Margin (ShortMove.firstAt [a,b,c]) (ShortMove.secondAt [a,b,c]) h := by
  by_cases large : 2*b ≤ c
  · exact ShortMove.LargeMove.all_heaps ha hab hbc large h
  · by_cases near : b ≤ 2*a
    · by_cases close : c ≤ a+b
      · exact ShortMove.three_move_sum_bound_agreement ha hab hbc near close h
      · exact ShortMove.NearMiddle.agreement ha hab hbc near (by omega) (by omega) h
    · have separated := hypothesis.resolve_left near
      have equation : b+(c-b) = c := by omega
      let claim (m : Nat) : Prop := ShortMove.scoreAt [a,b,m] h =
        ShortMove.Margin (ShortMove.firstAt [a,b,m]) (ShortMove.secondAt [a,b,m]) h
      have checked : claim (b+(c-b)) :=
        ShortMove.far_middle_agreement (d := c-b) ha (by omega) (by omega) (by omega) h
      exact Eq.mp (congrArg claim equation) checked


/-- Conjecture 16 of Bhagat, Kulkarni, Larsson, and Murali. For positive moves
`a < b < c` with `b ≤ 2*a` or `a+b ≤ c`, the zero-sum score equals the mover's
antagonistic payoff minus the opponent's at every heap.

The block induction follows [AlyciaBHZ's hand proof](https://github.com/the-omega-institute/trureturing-research/issues/331).
-/
theorem conjecture16 (small middle large : Nat)
    (positive : 0 < small) (ordered : small < middle) (ordered' : middle < large)
    (condition : middle ≤ 2 * small ∨ large ≥ middle + small) (heap : Nat) :
    ShortMove.scoreAt [small, middle, large] heap =
      ((D5.S0.Certificates.SelfInterestConventionDeviationGain.outcome
        [small, middle, large]
        D5.S0.Certificates.SelfInterestConventionDeviationGain.AvA heap).1 : Int) -
      ((D5.S0.Certificates.SelfInterestConventionDeviationGain.outcome
        [small, middle, large]
        D5.S0.Certificates.SelfInterestConventionDeviationGain.AvA heap).2 : Int) := by
  simpa [ShortMove.Margin, ShortMove.firstAt, ShortMove.secondAt] using
    score_agreement small middle large positive ordered ordered' condition heap


end D5.S3.Combinatorics.Games.SubtractionGameConjectureSixteen
