/- GID: D5/S1/Words/ThueMorseLikeCofiniteSumsets
   generality: G
   mirror-B: D5/B/S1/Words/ThueMorseLikeCofiniteSumsets
   mirror-E: none(waiver:pure-word-combinatorics)
   anchors: []
   utility: none
   digest: Both colour classes of the delayed Thue-Morse-like word have cofinite sumsets. -/

import Mathlib.Tactic

namespace D5.S1.Words.ThueMorseLikeCofiniteSumsets

/-- Prefixes of the projected generalized Thue–Morse word. -/
private def word (k : ℕ) : ℕ → List Bool
  | 0 => [false]
  | n + 1 =>
    if 0 < k ∧ k ≤ n + 1 then
      word k n ++ (word k (n + 1 - k)).map Bool.not
    else word k n ++ [true]
termination_by n => n
decreasing_by all_goals omega

/-- The numeration weights are the lengths of the projected prefixes. -/
def U (k n : ℕ) : ℕ := (word k n).length

private theorem word_small (h : n < k) : word k n = false :: List.replicate n true := by
  induction n with
  | zero => rw [word]; rfl
  | succ n ih =>
    rw [word, ite_eq_right (by omega), ih (by omega)]
    rw [List.cons_append, List.replicate_add, List.replicate_one]

private theorem word_step (hk : 0 < k) (h : k ≤ n + 1) :
    word k (n + 1) = word k n ++ (word k (n + 1 - k)).map Bool.not := by
  rw [word, ite_eq_left ⟨hk, h⟩]

private theorem U_small (h : n < k) : U k n = n + 1 := by
  simp [U, word_small h]

@[simp] private theorem U_zero : U k 0 = 1 := by simp [U, word]

private theorem U_step (hk : 0 < k) (h : k ≤ n + 1) :
    U k (n + 1) = U k n + U k (n + 1 - k) := by
  simp [U, word_step hk h]

private theorem U_pos (k n : ℕ) : 0 < U k n := by
  induction n with
  | zero => simp
  | succ n ih =>
    unfold U at *
    rw [word]
    split <;> simp only [List.length_append, List.length_map, List.length_cons,
      List.length_nil] <;> omega

private theorem U_strict (k : ℕ) : StrictMono (U k) := by
  apply strictMono_nat_of_lt_succ
  intro n
  by_cases h : 0 < k ∧ k ≤ n + 1
  · rw [U_step h.1 h.2]
    have := U_pos k (n + 1 - k)
    omega
  · unfold U
    rw [word, ite_eq_right h]
    simp

private theorem index_lt_U (k n : ℕ) : n < U k n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs : U k n < U k (n + 1) := U_strict k (Nat.lt_succ_self n)
    change n + 1 < U k (n + 1)
    omega

private theorem word_prefix (h : a ≤ b) : word k a <+: word k b := by
  have step (n : ℕ) : word k n <+: word k (n + 1) := by
    rw [word]
    split <;> exact ⟨_, rfl⟩
  induction h with
  | refl => exact ⟨[], by simp⟩
  | step _ ih => exact ih.trans (step _)

/-- The infinite word read from the increasing finite prefixes. -/
private def colour (k i : ℕ) : Bool := (word k i)[i]'(index_lt_U k i)

private theorem word_get (hi : i < U k n) : (word k n)[i] = colour k i := by
  unfold colour
  rcases le_total i n with h | h
  · exact ((word_prefix (k := k) h).getElem (index_lt_U k i)).symm
  · exact (word_prefix (k := k) h).getElem hi

@[simp] private theorem colour_zero : colour k 0 = false := by simp [colour, word]

private theorem colour_suffix (hk : 0 < k) (hj : k ≤ j + 1) (hr : r < U k (j + 1 - k)) :
    colour k (U k j + r) = !(colour k r) := by
  have hi : U k j + r < U k (j + 1) := by rw [U_step hk hj]; omega
  apply Option.some.inj
  rw [← word_get hi, ← word_get hr, ← List.getElem?_eq_getElem hi]
  rw [word_step hk hj, List.getElem?_append_right (by exact Nat.le_add_right _ _)]
  simp [U, List.getElem?_eq_getElem (show r < (word k (j + 1 - k)).length from hr)]; rfl

private theorem colour_small (hj : j + 1 < k) : colour k (U k j) = true := by
  rw [U_small (show j < k by omega)]
  have hi : j + 1 < U k (j + 1) := index_lt_U k _
  apply Option.some.inj
  rw [← word_get hi, ← List.getElem?_eq_getElem hi]
  rw [word_small hj]
  simp

end D5.S1.Words.ThueMorseLikeCofiniteSumsets

/-!
# Same-colour sumsets from delayed weight recurrence

For every delay `k ≥ 2`, the abstract weight and colour rules imply that
every `n ≥ U (3*k)` splits into two positions of either prescribed colour.
-/

namespace D5.S1.Words.ThueMorseLikeCofiniteSumsets

/-- The low weights, delayed recurrence, singleton colours and complement
suffix rule. Positivity, strict increase and unboundedness follow from
the weight rules when `2 ≤ k`. -/
private structure WeightColourSpec (k : Nat) (U : Nat → Nat) (colour : Nat → Bool) : Prop where
  low : ∀ j, j < k → U j = j + 1
  step : ∀ j, k ≤ j + 1 → U (j + 1) = U j + U (j + 1 - k)
  singleton : ∀ j, colour (U j) = true
  flip : ∀ j r, k ≤ j + 1 → r < U (j + 1 - k) →
    colour (U j + r) = !colour r

namespace WeightColourSpec

variable {k : Nat} {U : Nat → Nat} {colour : Nat → Bool}
variable (S : WeightColourSpec k U colour)

include S

private theorem split (hm : k ≤ m) (hk : 2 ≤ k) :
    U m = U (m - 1) + U (m - k) := by
  have h : m - 1 + 1 = m := by omega
  simpa only [h] using S.step (m - 1) (by omega)

private theorem pos (hk : 2 ≤ k) (j : Nat) : 0 < U j := by
  induction j with
  | zero => rw [S.low 0 (by omega)]; omega
  | succ j ih =>
    by_cases h : j + 1 < k
    · rw [S.low _ h]; omega
    · rw [S.step j (by omega)]; omega

private theorem lt_succ (hk : 2 ≤ k) (j : Nat) : U j < U (j+1) := by
  by_cases h : j + 1 < k
  · rw [S.low j (by omega), S.low (j+1) h]
    omega
  · rw [S.step j (by omega)]
    have hp := S.pos hk (j+1-k)
    omega

private theorem mono (hk : 2 ≤ k) {i j : Nat} (h : i ≤ j) : U i ≤ U j := by
  induction j with
  | zero =>
    have he : i = 0 := by omega
    simp only [he, Nat.le_refl]
  | succ j ih =>
    by_cases hi : i ≤ j
    · have hl := S.lt_succ hk j
      have hm := ih hi
      omega
    · have he : i = j+1 := by omega
      simp only [he, Nat.le_refl]

private theorem strict (hk : 2 ≤ k) {i j : Nat} (h : i < j) : U i < U j := by
  have h₁ := S.lt_succ hk i
  have h₂ := S.mono hk (i := i+1) (j := j) (by omega)
  omega

private theorem index_lt_weight (hk : 2 ≤ k) (j : Nat) : j < U j := by
  induction j with
  | zero => exact S.pos hk 0
  | succ j ih =>
    have hs := S.lt_succ hk j
    omega

private theorem zero_colour (hk : 2 ≤ k) : colour 0 = false := by
  have hf := S.flip (k-1) 0 (by omega) (S.pos hk _)
  rw [Nat.add_zero, S.singleton] at hf
  cases h : colour 0 <;> simp_all

/-- Each positive position lies in a greedy interval. -/
private theorem interval (hk : 2 ≤ k) {n : Nat} (hn : 0 < n) :
    ∃ m r, n = U m + r ∧ U m + r < U (m+1) := by
  have bounded : ∀ b, n < U b → ∃ m, U m ≤ n ∧ n < U (m+1) := by
    intro b
    induction b with
    | zero =>
      rw [S.low 0 (by omega)]
      omega
    | succ b ih =>
      intro h
      by_cases hb : U b ≤ n
      · exact ⟨b, hb, h⟩
      · exact ih (by omega)
  obtain ⟨m, hm, hnext⟩ := bounded n (S.index_lt_weight hk n)
  exact ⟨m, n - U m, by omega, by omega⟩

private theorem interval_flip (hk : 2 ≤ k) {m r : Nat}
    (hr : U m+r < U (m+1)) : colour (U m+r) = !colour r := by
  by_cases hm : k ≤ m+1
  · apply S.flip m r hm
    rw [S.step m hm] at hr
    omega
  · rw [S.low m (by omega), S.low (m+1) (by omega)] at hr
    have hz : r = 0 := by omega
    simp [hz, S.singleton, S.zero_colour hk]

/-- A separated two-weight sum lies below the next weight. -/
private theorem two_bound (hk : 2 ≤ k) {i j : Nat} (hij : j+k ≤ i) :
    U i + U j < U (i+1) := by
  rw [S.step i (by omega)]
  have h := S.strict hk (i := j) (j := i+1-k) (by omega)
  omega

private theorem two_colour (hk : 2 ≤ k) {i j : Nat} (hij : j+k ≤ i) :
    colour (U i + U j) = false := by
  rw [S.interval_flip hk (S.two_bound hk hij), S.singleton]
  rfl

private theorem three_colour (hk : 2 ≤ k) {i j l : Nat}
    (hij : j+k ≤ i) (hjl : l+k ≤ j) :
    colour (U i + (U j + U l)) = true := by
  have hb := S.two_bound hk hjl
  have hm := S.mono hk (i := j+1) (j := i+1-k) (by omega)
  rw [S.flip i (U j+U l) (by omega) (by omega), S.two_colour hk hjl]
  rfl

/-- The position `n` has a pair of summands with distinct colours. -/
private def MixedPair (U : Nat → Nat) (colour : Nat → Bool) (n : Nat) : Prop :=
  ∃ a b, a+b = n ∧ colour a ≠ colour b ∧
    ((∃ j, n = U j) ∨ (0 < a ∧ 0 < b))

/-- The position `n` has a pair of summands of the same colour. -/
private def SamePair (colour : Nat → Bool) (n : Nat) : Prop :=
  ∃ a b, a+b = n ∧ colour a = colour b ∧ (n = 0 ∨ (0 < a ∧ 0 < b))

/-- The position `n` splits into two summands both of prescribed colour. -/
private def ColourPair (colour : Nat → Bool) (c : Bool) (n : Nat) : Prop :=
  ∃ a b, a+b = n ∧ colour a = c ∧ colour b = c

private def PositiveColourPair (colour : Nat → Bool) (c : Bool) (n : Nat) : Prop :=
  ∃ a b, a+b = n ∧ colour a = c ∧ colour b = c ∧ 0 < a ∧ 0 < b

omit S in
private theorem PositiveColourPair.forget {n : Nat} {c : Bool}
    (h : PositiveColourPair colour c n) : ColourPair colour c n := by
  obtain ⟨a, b, hab, ha, hb, _, _⟩ := h
  exact ⟨a, b, hab, ha, hb⟩

private theorem lift_same (hk : 2 ≤ k) {m r : Nat}
    (hr : U m+r < U (m+1)) (hs : SamePair colour r) :
    MixedPair U colour (U m+r) := by
  obtain ⟨a,b,hab,hc,hpos⟩ := hs
  refine ⟨U m+a,b,by omega,?_,?_⟩
  · rw [S.interval_flip hk (by omega : U m+a < U (m+1)), hc]
    cases colour b <;> decide
  · rcases hpos with rfl | ⟨_, hb⟩
    · exact Or.inl ⟨m, Nat.add_zero _⟩
    · have hU := S.pos hk m
      exact Or.inr ⟨by omega, hb⟩

private theorem lift_mixed (hk : 2 ≤ k) {m r : Nat}
    (hr : U m+r < U (m+1)) (hm : MixedPair U colour r) (c : Bool) :
    ∃ a b, a+b = U m+r ∧ colour a = c ∧ colour b = c ∧
      ((∀ j, r ≠ U j) → 0 < a ∧ 0 < b) := by
  obtain ⟨a,b,hab,hc,hpos⟩ := hm
  have hpositive (h : ∀ j, r ≠ U j) : 0 < a ∧ 0 < b :=
    hpos.resolve_left (fun ⟨j, hj⟩ => h j hj)
  have hU := S.pos hk m
  have ha := S.interval_flip hk (by omega : U m+a < U (m+1))
  have hb := S.interval_flip hk (by omega : U m+b < U (m+1))
  by_cases h : colour a = c
  · refine ⟨a,U m+b,by omega,h,?_,fun h => ⟨(hpositive h).1, by omega⟩⟩
    rw [hb, Bool.eq_not_of_ne (Ne.symm hc), Bool.not_not, h]
  · refine ⟨U m+a,b,by omega,?_,?_,fun h => ⟨by omega, (hpositive h).2⟩⟩
    · rw [ha, Bool.eq_not_of_ne h, Bool.not_not]
    · exact Bool.eq_not_of_ne (Ne.symm hc) |>.trans (by rw [Bool.eq_not_of_ne h, Bool.not_not])

private theorem k_weight (hk : 2 ≤ k) : U k = k+1 := by
  rw [S.split (m := k) (by omega) hk, Nat.sub_self,
    S.low (k-1) (by omega), S.low 0 (by omega)]
  omega

private theorem next_k_weight (hk : 2 ≤ k) : U (k+1) = k+3 := by
  rw [S.step k (by omega), S.k_weight hk]
  have he : k+1-k = 1 := by omega
  rw [he, S.low 1 (by omega)]

private theorem pos_remainder_index (hk : 2 ≤ k) {m r : Nat}
    (hr : U m+r < U (m+1)) (hp : 0 < r) : k ≤ m := by
  apply Classical.byContradiction
  intro h
  have hm : m < k := by omega
  rw [S.low m hm] at hr
  by_cases hnext : m+1 < k
  · rw [S.low (m+1) hnext] at hr
    omega
  · have he : m+1 = k := by omega
    rw [he, S.k_weight hk] at hr
    omega

private theorem exceptional_remainder_index (hk : 2 ≤ k) {m : Nat}
    (hr : U m+(k+2) < U (m+1)) : 2*k ≤ m := by
  have hm := S.pos_remainder_index hk hr (by omega : 0 < k+2)
  rw [S.step m (by omega)] at hr
  apply Classical.byContradiction
  intro h
  have hle := S.mono hk (i := m+1-k) (j := k) (by omega)
  rw [S.k_weight hk] at hle
  omega

private theorem mixed_one (hk : 2 ≤ k) {m : Nat}
    (hr : U m+1 < U (m+1)) (hne : U m+1 ≠ k+2) :
    MixedPair U colour (U m+1) := by
  have hm := S.pos_remainder_index hk hr (by omega : 0 < 1)
  have hlarge : k+1 ≤ m := by
    apply Classical.byContradiction
    intro h
    have he : m = k := by omega
    rw [he, S.k_weight hk] at hne
    omega
  refine ⟨U (m-1)+U 0,U (m-k),?_,?_,Or.inr ⟨?_, S.pos hk _⟩⟩
  · have hs := S.split hm hk
    have h0 := S.low 0 (by omega)
    omega
  · rw [S.two_colour hk (by omega : 0+k ≤ m-1), S.singleton]
    decide
  · have h := S.pos hk 0
    omega

private theorem zero_remainder_true (hk : 2 ≤ k) {m : Nat} (hm : 1 ≤ m) :
    ColourPair colour true (U m) := by
  by_cases h : m < k
  · refine ⟨U 0,U (m-1),?_,S.singleton _,S.singleton _⟩
    rw [S.low 0 (by omega), S.low (m-1) (by omega), S.low m h]
    omega
  · exact ⟨U (m-1),U (m-k),(S.split (by omega) hk).symm,
      S.singleton _, S.singleton _⟩

private theorem exceptional_true (hk : 2 ≤ k) {m : Nat} (hm : 2*k+1 ≤ m) :
    ColourPair colour true (U m+(k+2)) := by
  refine ⟨U (m-1)+(U k+U 0),U (m-k),?_,?_,S.singleton _⟩
  · have hs := S.split (m := m) (by omega) hk
    have h₀ := S.low 0 (by omega)
    have hₖ := S.k_weight hk
    omega
  · exact S.three_colour hk (by omega : k+k ≤ m-1) (by omega : 0+k ≤ k)

private theorem exceptional_base_false (hk : 2 ≤ k) :
    PositiveColourPair colour false (U (2*k)+(k+2)) := by
  refine ⟨U (2*k-1)+U (k-2), U (k+1)+U 0, ?_, ?_, ?_, ?_, ?_⟩
  · have hs := S.split (m := 2*k) (by omega) hk
    have he : 2*k-k = k := by omega
    rw [he,S.k_weight hk] at hs
    have h₁ := S.low (k-2) (by omega)
    have h₂ := S.next_k_weight hk
    have h₀ := S.low 0 (by omega)
    omega
  · exact S.two_colour hk (by omega : k-2+k ≤ 2*k-1)
  · exact S.two_colour hk (by omega : 0+k ≤ k+1)
  · have h := S.pos hk (k-2)
    omega
  · have h := S.pos hk 0
    omega

private theorem true_pair_positive (hk : 2 ≤ k) {n : Nat} (h : ColourPair colour true n) :
    PositiveColourPair colour true n := by
  obtain ⟨a, b, hab, ha, hb⟩ := h
  have hne {x : Nat} (hx : colour x = true) : x ≠ 0 := by
    rintro rfl
    simp [S.zero_colour hk] at hx
  exact ⟨a, b, hab, ha, hb, Nat.pos_of_ne_zero (hne ha), Nat.pos_of_ne_zero (hne hb)⟩

omit S in
private theorem colour_to_same {n : Nat} {c : Bool} (h : PositiveColourPair colour c n) :
    SamePair colour n := by
  obtain ⟨a,b,hab,ha,hb,hpa,hpb⟩ := h
  exact ⟨a,b,hab,ha.trans hb.symm,Or.inr ⟨hpa,hpb⟩⟩

/-- Simultaneous strong induction for the mixed and same-colour pairs,
with exceptional inputs `0, k+2` and `1` respectively. -/
private theorem mixed_same_induction (hk : 2 ≤ k) (n : Nat) :
    (n ≠ 0 → n ≠ k+2 → MixedPair U colour n) ∧
    (n ≠ 1 → SamePair colour n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      exact ⟨fun h => False.elim (h rfl), fun _ => ⟨0,0,rfl,rfl,Or.inl rfl⟩⟩
    obtain ⟨m,r,he,hr⟩ := S.interval hk (by omega : 0 < n)
    have hp := S.pos hk m
    have hlt : r < n := by omega
    obtain ⟨ihMixed,ihSame⟩ := ih r hlt
    constructor
    · intro _ hne
      rw [he]
      by_cases h : r = 1
      · subst r
        exact S.mixed_one hk hr (by omega)
      · exact S.lift_same hk hr (ihSame h)
    · intro hne
      rw [he]
      by_cases h0 : r = 0
      · subst r
        have hm : 1 ≤ m := by
          apply Classical.byContradiction
          intro h
          have hm0 : m = 0 := by omega
          rw [hm0,S.low 0 (by omega)] at he
          omega
        simpa using colour_to_same (S.true_pair_positive hk (S.zero_remainder_true hk hm))
      · by_cases hex : r = k+2
        · subst r
          have hm := S.exceptional_remainder_index hk hr
          by_cases h : m = 2*k
          · subst m
            exact colour_to_same (S.exceptional_base_false hk)
          · exact colour_to_same
              (S.true_pair_positive hk (S.exceptional_true hk (by omega)))
        · obtain ⟨a, b, hab, ha, hb, _⟩ := S.lift_mixed hk hr (ihMixed h0 hex) true
          exact colour_to_same (S.true_pair_positive hk ⟨a,b,hab,ha,hb⟩)

private theorem zero_remainder_false (hk : 2 ≤ k) {m : Nat} (hm : 3*k ≤ m) :
    PositiveColourPair colour false (U m) := by
  refine ⟨U (m-1)+U (m-2*k-1), U (m-k-1)+U (m-3*k),?_,?_,?_,?_,?_⟩
  · have hs := S.split (m := m) (by omega) hk
    have ht := S.split (m := m-k) (by omega) hk
    have hu := S.split (m := m-2*k) (by omega) hk
    have he : m-k-k = m-2*k := by omega
    have he' : m-2*k-k = m-3*k := by omega
    rw [he] at ht
    rw [he'] at hu
    omega
  · exact S.two_colour hk (by omega : m-2*k-1+k ≤ m-1)
  · exact S.two_colour hk (by omega : m-3*k+k ≤ m-k-1)
  · have h := S.pos hk (m-1)
    omega
  · have h := S.pos hk (m-k-1)
    omega

private theorem exceptional_false (hk : 2 ≤ k) {m : Nat} (hm : 3*k ≤ m) :
    PositiveColourPair colour false (U m+(k+2)) := by
  refine ⟨U (m-1)+U 0, U (m-k)+U k,?_,?_,?_,?_,?_⟩
  · have hs := S.split (m := m) (by omega) hk
    have h₀ := S.low 0 (by omega)
    have hₖ := S.k_weight hk
    omega
  · exact S.two_colour hk (by omega : 0+k ≤ m-1)
  · exact S.two_colour hk (by omega : k+k ≤ m-k)
  · have h := S.pos hk 0
    omega
  · have h := S.pos hk k
    omega

/-- From the abstract recurrence and complement interval law,
every integer at least the weight with index `3*k` has a pair of
summands of each prescribed Boolean colour. -/
private theorem eventual_colour_pair (hk : 2 ≤ k) {n : Nat} (hn : U (3*k) ≤ n)
    (c : Bool) : ColourPair colour c n := by
  have hpos := S.pos hk (3*k)
  obtain ⟨m,r,he,hr⟩ := S.interval hk (by omega : 0 < n)
  have hm : 3*k ≤ m := by
    apply Classical.byContradiction
    intro h
    have hle := S.mono hk (i := m+1) (j := 3*k) (by omega)
    omega
  rw [he]
  by_cases hr0 : r = 0
  · subst r
    rw [Nat.add_zero]
    cases c
    · exact (S.zero_remainder_false hk hm).forget
    · exact S.zero_remainder_true hk (by omega)
  · by_cases hex : r = k+2
    · subst r
      cases c
      · exact (S.exceptional_false hk hm).forget
      · exact S.exceptional_true hk (by omega)
    · obtain ⟨a, b, hab, ha, hb, _⟩ :=
        S.lift_mixed hk hr ((S.mixed_same_induction hk r).1 hr0 hex) c
      exact ⟨a, b, hab, ha, hb⟩

/-- A singleton remainder needs its own split to obtain two positive zero-coloured
positions. Each split places an odd-coloured suffix after each leading weight. -/
private theorem singleton_remainder_false (hk : 2 ≤ k) {m j : Nat}
    (hm : 3*k ≤ m) (hj : j ≤ m-k) : PositiveColourPair colour false (U m + U j) := by
  have hsplit := S.split (m := m) (by omega) hk
  by_cases hhigh : k ≤ j
  · have hjSplit := S.split hhigh hk
    refine ⟨U (m-1) + U (j-1), U (m-k) + U (j-k), by omega, ?_, ?_, ?_, ?_⟩
    · exact S.two_colour hk (by omega : j-1+k ≤ m-1)
    · exact S.two_colour hk (by omega : j-k+k ≤ m-k)
    · have h := S.pos hk (m-1)
      omega
    · have h := S.pos hk (m-k)
      omega
  · by_cases hzero : j = 0
    · subst j
      have hsplitLower := S.split (m := m-k) (by omega) hk
      have hindex : m-k-k = m-2*k := by omega
      rw [hindex] at hsplitLower
      refine ⟨U (m-1) + U (m-k-1), U (m-2*k) + U 0, by omega, ?_, ?_, ?_, ?_⟩
      · exact S.two_colour hk (by omega : m-k-1+k ≤ m-1)
      · exact S.two_colour hk (by omega : 0+k ≤ m-2*k)
      · have h := S.pos hk (m-1)
        omega
      · have h := S.pos hk 0
        omega
    · have hjValue := S.low j (by omega)
      have htail := S.low (j-1) (by omega)
      have htailZero := S.low 0 (by omega)
      have hstep := S.step (m-k) (by omega)
      have hindex : m-k+1-k = m-2*k+1 := by omega
      rw [hindex] at hstep
      have hbound := S.index_lt_weight hk (m-2*k+1)
      have hleft := S.index_lt_weight hk (m-k)
      have hnext : m-1+1 = m := by omega
      refine ⟨U (m-1) + U 0, U (m-k) + U (j-1), by omega, ?_, ?_, ?_, ?_⟩
      · rw [S.interval_flip hk (m := m-1) (by rw [hnext]; omega), S.singleton]
        rfl
      · rw [S.interval_flip hk (m := m-k) (by omega), S.singleton]
        rfl
      · omega
      · have h := S.pos hk (m-k)
        omega

private theorem eventual_positive_colour_pair (hk : 2 ≤ k) {n : Nat} (hn : U (3*k) ≤ n)
    (c : Bool) : PositiveColourPair colour c n := by
  cases c with
  | true => exact S.true_pair_positive hk (S.eventual_colour_pair hk hn true)
  | false =>
    have hpos := S.pos hk (3*k)
    obtain ⟨m, r, he, hr⟩ := S.interval hk (by omega : 0 < n)
    have hm : 3*k ≤ m := by
      by_contra h
      have hle := S.mono hk (i := m+1) (j := 3*k) (by omega)
      omega
    rw [he]
    by_cases hr0 : r = 0
    · subst r
      simpa only [Nat.add_zero] using S.zero_remainder_false hk hm
    by_cases hex : r = k+2
    · subst r
      exact S.exceptional_false hk hm
    by_cases hweight : ∃ j, r = U j
    · obtain ⟨j, rfl⟩ := hweight
      have hs := S.step m (by omega)
      have hind : m+1-k = m-k+1 := by omega
      rw [hind] at hs
      have hj : j ≤ m-k := by
        by_contra h
        have hle := S.mono hk (i := m-k+1) (j := j) (by omega)
        omega
      exact S.singleton_remainder_false hk hm hj
    · obtain ⟨a, b, hab, ha, hb, hpos⟩ :=
        S.lift_mixed hk hr ((S.mixed_same_induction hk r).1 hr0 hex) false
      exact ⟨a, b, hab, ha, hb, hpos (fun j hj => hweight ⟨j, hj⟩)⟩

end WeightColourSpec
end D5.S1.Words.ThueMorseLikeCofiniteSumsets

/-!
# The source morphism and projection

Equations (1.1) and (1.2) of arXiv:2506.04407v1 define the letters
`0, …, k-1, 0′, …, (k-1)′` for `2 ≤ k`. The Boolean tag is true
exactly for primed letters. The projected iterates starting at `0`
give the prefixes used by `D5.S1.Words.ThueMorseLikeCofiniteSumsets.word`.
-/

namespace D5.S1.Words.ThueMorseLikeCofiniteSumsets.Source

abbrev Letter (k : ℕ) := Fin k × Bool

variable {k : ℕ}

private def zeroLetter (hk : 2 ≤ k) : Fin k := ⟨0, by omega⟩
private def oneLetter (hk : 2 ≤ k) : Fin k := ⟨1, by omega⟩

def seed (hk : 2 ≤ k) : Letter k := (zeroLetter hk, false)

private def prime (a : Letter k) : Letter k := (a.1, !a.2)

/-- The image of one letter under the morphism in equation (1.1). -/
def substitute (hk : 2 ≤ k) (a : Letter k) : List (Letter k) :=
  if a.1.val = 0 then [a, (oneLetter hk, a.2)]
  else if h : a.1.val + 1 < k then [(⟨a.1.val + 1, h⟩, a.2)]
  else [(zeroLetter hk, !a.2)]

/-- The binary projection in equation (1.2). -/
def projection (a : Letter k) : Bool :=
  if a.1.val = 0 then a.2 else !a.2

/-- The word morphism induced by equation (1.1). -/
def morphism (hk : 2 ≤ k) (w : List (Letter k)) : List (Letter k) :=
  w.flatMap (substitute hk)

/-- The (n)-th iterate of the morphism applied to a single letter. -/
def iterate (hk : 2 ≤ k) : ℕ → Letter k → List (Letter k)
  | 0, a => [a]
  | n + 1, a => morphism hk (iterate hk n a)

private theorem iterate_succ (hk : 2 ≤ k) (n : ℕ) (a : Letter k) :
    iterate hk (n + 1) a = (substitute hk a).flatMap (iterate hk n) := by
  induction n with
  | zero => simp [iterate, morphism]
  | succ n ih =>
    rw [iterate, ih]
    simp only [morphism, List.flatMap_assoc]
    rfl

private theorem substitute_prime (hk : 2 ≤ k) (a : Letter k) :
    substitute hk (prime a) = (substitute hk a).map prime := by
  by_cases h : a.1.val = 0
  · simp [substitute, prime, h]
  · by_cases h' : a.1.val + 1 < k
    · simp [substitute, prime, h, h']
    · simp [substitute, prime, h, h']

private theorem iterate_prime (hk : 2 ≤ k) (n : ℕ) (a : Letter k) :
    iterate hk n (prime a) = (iterate hk n a).map prime := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [iterate_succ, substitute_prime, List.flatMap_map, List.map_flatMap]
    congr 1
    funext b
    exact ih b

private theorem projection_prime (a : Letter k) :
    projection (prime a) = !(projection a) := by
  by_cases h : a.1.val = 0 <;> simp [projection, prime, h]

private theorem iterate_before_wrap (hk : 2 ≤ k) (n j : ℕ)
    (hj : 0 < j) (h : j + n < k) :
    iterate hk n (⟨j, by omega⟩, false) = [(⟨j + n, h⟩, false)] := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ]
    simp only [substitute, ite_eq_right (Nat.ne_of_gt hj),
      dite_eq_left (show j + 1 < k by omega), List.flatMap_singleton]
    rw [ih (j + 1) (by omega) (by omega)]
    congr 3
    omega

private theorem iterate_after_wrap (hk : 2 ≤ k) (d n j : ℕ)
    (hj : 0 < j) (h : j + (d + 1) = k) :
    iterate hk (d + 1 + n) (⟨j, by omega⟩, false) =
      iterate hk n (prime (seed hk)) := by
  induction d generalizing j with
  | zero =>
    rw [show 0 + 1 + n = n + 1 by omega, iterate_succ]
    simp [substitute, prime, seed, Nat.ne_of_gt hj, show ¬ j + 1 < k by omega]
  | succ d ih =>
    rw [show d + 1 + 1 + n = (d + 1 + n) + 1 by omega, iterate_succ]
    simpa [substitute, Nat.ne_of_gt hj, show j + 1 < k by omega] using
      ih (j + 1) (by omega) (by omega)

private theorem iterate_seed_succ (hk : 2 ≤ k) (n : ℕ) :
    iterate hk (n + 1) (seed hk) =
      iterate hk n (seed hk) ++ iterate hk n (oneLetter hk, false) := by
  rw [iterate_succ]
  simp [substitute, seed, zeroLetter]

/-- Every source iterate projects to the corresponding recurrence prefix. -/
private theorem projected_iterate_eq_word (hk : 2 ≤ k) (n : ℕ) :
    (iterate hk n (seed hk)).map projection = word k n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [word]; rfl
    | succ n =>
      rw [iterate_seed_succ, List.map_append, ih n (by omega)]
      by_cases h : n + 1 < k
      · rw [word, ite_eq_right (by omega)]
        have hb := iterate_before_wrap hk n 1 (by omega) (by omega)
        change iterate hk n (oneLetter hk, false) = _ at hb
        rw [hb]
        simp [projection]
      · have e := iterate_after_wrap hk (k - 2) (n + 1 - k) 1 (by omega) (by omega)
        rw [show k - 2 + 1 + (n + 1 - k) = n by omega] at e
        change iterate hk n (oneLetter hk, false) = _ at e
        rw [word_step (by omega) (by omega), e, iterate_prime]
        rw [← ih (n + 1 - k) (by omega), List.map_map, List.map_map]
        congr 2
        funext a
        exact projection_prime a

/-- The recurrence weight is the length of the unprojected source iterate. -/
private theorem iterate_length_eq_U (hk : 2 ≤ k) (n : ℕ) :
    (iterate hk n (seed hk)).length = U k n := by
  simpa [U] using congrArg List.length (projected_iterate_eq_word hk n)

private theorem iterate_prefix (hk : 2 ≤ k) {m n : ℕ} (h : m ≤ n) :
    iterate hk m (seed hk) <+: iterate hk n (seed hk) := by
  induction h with
  | refl => exact ⟨[], by simp⟩
  | step _ ih =>
    apply ih.trans
    rw [iterate_seed_succ]
    exact List.prefix_append _ _

/-- The zero-based letter at index `i` in the limit of the source iterates. -/
def fixedPoint (hk : 2 ≤ k) (i : ℕ) : Letter k :=
  (iterate hk i (seed hk))[i]'(by rw [iterate_length_eq_U]; exact index_lt_U k i)

private theorem iterate_get_eq_fixedPoint (hk : 2 ≤ k) {n i : ℕ}
    (hi : i < (iterate hk n (seed hk)).length) :
    (iterate hk n (seed hk))[i] = fixedPoint hk i := by
  unfold fixedPoint
  rcases le_total i n with h | h
  · exact ((iterate_prefix hk h).getElem
      (by rw [iterate_length_eq_U]; exact index_lt_U k i)).symm
  · exact (iterate_prefix hk h).getElem hi

/-- The source colour is equation (1.2) applied to the letter of the fixed point. -/
def sourceColour (hk : 2 ≤ k) (i : ℕ) : Bool :=
  projection (fixedPoint hk i)

/-- The paper's projected sequence agrees pointwise with the recurrence. -/
private theorem sourceColour_eq (hk : 2 ≤ k) (i : ℕ) :
    sourceColour hk i = colour k i := by
  have hi : i < U k i := index_lt_U k i
  unfold sourceColour
  apply Option.some.inj
  rw [← word_get hi, ← List.getElem?_eq_getElem hi, ← projected_iterate_eq_word hk i,
    List.getElem?_map, List.getElem?_eq_getElem (by rw [iterate_length_eq_U]; exact hi),
    iterate_get_eq_fixedPoint]
  rfl

end D5.S1.Words.ThueMorseLikeCofiniteSumsets.Source

namespace D5.S1.Words.ThueMorseLikeCofiniteSumsets.Source

/-- The lengths of the source iterates and the colours of the projected
fixed point satisfy the abstract recurrence interface. -/
private theorem weightColourSpec (hk : 2 ≤ k) :
    WeightColourSpec k (fun j => (iterate hk j (seed hk)).length) (sourceColour hk) := by
  have hWeight : (fun j => (iterate hk j (seed hk)).length) = U k :=
    funext (iterate_length_eq_U hk)
  rw [hWeight]
  constructor
  · intro j hj
    exact U_small hj
  · intro j hj
    exact U_step (by omega) hj
  · intro j
    rw [sourceColour_eq]
    by_cases hj : j + 1 < k
    · exact colour_small hj
    · have hzero : 0 < U k (j + 1 - k) := U_pos k (j + 1 - k)
      have hs := colour_suffix (by omega : 0 < k) (by omega : k ≤ j + 1) hzero
      rw [Nat.add_zero, colour_zero] at hs
      exact hs
  · intro j r hj hr
    simp only [sourceColour_eq]
    exact colour_suffix (by omega) hj hr

end D5.S1.Words.ThueMorseLikeCofiniteSumsets.Source

namespace D5.S1.Words.ThueMorseLikeCofiniteSumsets.Source

/-- Every integer from the length of the `3 * k`-th iterate is a sum of two
strictly positive positions of either prescribed colour in the projected fixed point. -/
theorem cofinite_sumsets {k : ℕ} (hk : 2 ≤ k) (n : ℕ)
    (hn : U k (3 * k) ≤ n) (c : Bool) :
    ∃ a b : ℕ, a + b = n ∧ sourceColour hk a = c ∧ sourceColour hk b = c ∧
      0 < a ∧ 0 < b := by
  rw [← iterate_length_eq_U hk] at hn
  exact (weightColourSpec hk).eventual_positive_colour_pair hk hn c

end D5.S1.Words.ThueMorseLikeCofiniteSumsets.Source
