/- GID: D5/S0/Certificates/Combinatorics/ShahBruhatSlideRefutation
   generality: I
   mirror-B: D5/B/S0/Certificates/Combinatorics/ShahBruhatSlideRefutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: [mathlib/module/Mathlib.Data.List.Permutation]
   utility: kind=certified-instance; basis=refutes=gid:D5/S0/Certificates/Combinatorics/ShahBruhatSlideRefutation.claim; result=D5/S0/Certificates/Combinatorics/ShahBruhatSlideRefutation.result; claim=D5/S0/Certificates/Combinatorics/ShahBruhatSlideRefutation.claim
   digest: The interval [12435, 53142] refutes Shah's Open Problem 3 on slides. -/

/-
proof_shape: result: content (finite certificate replay and completeness of cover-path enumeration).
escape_witness: the bad interval [12435, 53142] has no slide between competing chains.
admission_basis: open-problem-resolution (#36304; Refuted)
Direct frozen dependencies: none.
-/

import Mathlib.Data.List.Permutation

set_option autoImplicit false

namespace D5.S0.Certificates.Combinatorics.ShahBruhatSlideRefutation

/-! Shah, arXiv:2611.37903v1, Definitions 1.1–1.4 and 1.6–1.7, Example 4.2,
and Open Problem 3. One-line notation uses values 1 through n and zero-based positions.
A position pair (a,b) indexes the label variables in [a,b), using zero-based variable indices. -/

/-- Transpose the entries at the two positions. -/
def swap (u : List Nat) (p : Nat × Nat) : List Nat :=
  (u.set p.1 (u.getD p.2 0)).set p.2 (u.getD p.1 0)

/-- An upward strong Bruhat cover with position pair p. -/
def Cover (u : List Nat) (p : Nat × Nat) : Prop :=
  p.1 < p.2 ∧ p.2 < u.length ∧ u.getD p.1 0 < u.getD p.2 0 ∧
    ∀ k, p.1 < k → k < p.2 → ¬ (u.getD p.1 0 < u.getD k 0 ∧ u.getD k 0 < u.getD p.2 0)

/-- A saturated chain is determined by its list of position pairs and its start. -/
inductive Chain : List Nat → List Nat → List (Nat × Nat) → Prop where
  | nil (u : List Nat) : Chain u u []
  | cons {u w : List Nat} {p : Nat × Nat} {tail : List (Nat × Nat)} :
      Cover u p → Chain (swap u p) w tail → Chain u w (p :: tail)

/-- Membership in the monomial support of the chain product. Each label chooses
one variable, increasing its exponent by one. All summands have positive coefficients. -/
def HasMonomial (n : Nat) : List (Nat × Nat) → List Nat → Prop
  | [], m => m = List.replicate (n - 1) 0
  | p :: tail, m => ∃ k, p.1 ≤ k ∧ k < p.2 ∧
      ∃ e, HasMonomial n tail e ∧ m = e.modify k (· + 1)

/-- A comparable pair is bad when no chain's support equals the union of all chain supports. -/
def BadPair (n : Nat) (u w : List Nat) : Prop :=
  (∃ c, Chain u w c) ∧
    ¬ ∃ c, Chain u w c ∧ ∀ m, HasMonomial n c m ↔ ∃ d, Chain u w d ∧ HasMonomial n d m

/-- The count of labels contained in the half-open variable window [i,j). -/
def windowCount (c : List (Nat × Nat)) (i j : Nat) : Nat :=
  (c.filter fun p => decide (i ≤ p.1 ∧ p.2 ≤ j)).length

/-- Componentwise comparison over all nonempty contiguous windows. -/
def WindowLE (n : Nat) (c d : List (Nat × Nat)) : Prop :=
  ∀ i j, i < j → j < n → windowCount c i j ≤ windowCount d i j

/-- Both a chain and any other chain below its window vector have the same window vector. -/
def Competing (n : Nat) (u w : List Nat) (c : List (Nat × Nat)) : Prop :=
  Chain u w c ∧ ∀ d, Chain u w d → WindowLE n d c → WindowLE n c d

/-- Move the first value transposition to the end, preserving the intermediate position pairs. -/
def Slide (u : List Nat) (c d : List (Nat × Nat)) : Prop :=
  c ≠ d ∧ ∃ p tail q, c = p :: tail ∧ d = tail ++ [q] ∧
    let v := tail.foldl swap u
    (u.getD p.1 0, u.getD p.2 0) = (v.getD q.1 0, v.getD q.2 0)

/-- Shah's Open Problem 3, with the slide of Example 4.2. -/
def claim : Prop :=
  ∀ (n : Nat) (u w : List Nat), u.Perm (List.range' 1 n) → w.Perm (List.range' 1 n) →
    BadPair n u w → ∃ c d, Competing n u w c ∧ Competing n u w d ∧ Slide u c d

private def positionPairs (n : Nat) : List (Nat × Nat) :=
  (List.range n).flatMap fun i => (List.range' (i + 1) (n - (i + 1))).map fun j => (i, j)

private theorem mem_positionPairs (n : Nat) (p : Nat × Nat) :
    p ∈ positionPairs n ↔ p.1 < p.2 ∧ p.2 < n := by
  rcases p with ⟨a, b⟩
  simp only [positionPairs, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_range'_1,
    Prod.mk.injEq]
  constructor
  · rintro ⟨i, hi, j, ⟨hij, hj⟩, rfl, rfl⟩
    omega
  · rintro ⟨hab, hb⟩
    exact ⟨a, by omega, b, ⟨by omega, by omega⟩, rfl, rfl⟩

private def coverCheck (u : List Nat) (p : Nat × Nat) : Bool :=
  decide (u.getD p.1 0 < u.getD p.2 0) &&
    (List.range' (p.1 + 1) (p.2 - (p.1 + 1))).all fun k =>
      !(decide (u.getD p.1 0 < u.getD k 0 ∧ u.getD k 0 < u.getD p.2 0))

private def covers (u : List Nat) : List (Nat × Nat) :=
  (positionPairs u.length).filter (coverCheck u)

private theorem mem_covers (u : List Nat) (p : Nat × Nat) :
    p ∈ covers u ↔ Cover u p := by
  simp only [covers, List.mem_filter, mem_positionPairs, coverCheck, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, Cover]
  constructor
  · rintro ⟨⟨hab, hb⟩, hval, h⟩
    exact ⟨hab, hb, hval, fun k hak hkb => h k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)⟩
  · rintro ⟨hab, hb, hval, h⟩
    refine ⟨⟨hab, hb⟩, hval, fun k hk => h k ?_ ?_⟩
    all_goals have := List.mem_range'_1.mp hk; omega

private def chains (w : List Nat) : Nat → List Nat → List (List (Nat × Nat))
  | 0, u => if u = w then [[]] else []
  | length + 1, u => (covers u).flatMap fun p =>
      (chains w length (swap u p)).map fun tail => p :: tail

private theorem mem_chains {u w : List Nat} {c : List (Nat × Nat)} {length : Nat} :
    c ∈ chains w length u ↔ Chain u w c ∧ c.length = length := by
  induction length generalizing u c with
  | zero =>
      by_cases h : u = w
      · subst w
        simp only [chains, ite_true, List.mem_singleton, List.length_eq_zero_iff]
        constructor
        · rintro rfl
          exact ⟨.nil u, rfl⟩
        · exact And.right
      · simp only [chains, ite_eq_right h, List.not_mem_nil, false_iff, List.length_eq_zero_iff]
        rintro ⟨hc, rfl⟩
        cases hc
        exact h rfl
  | succ length ih =>
      constructor
      · simp only [chains, List.mem_flatMap, List.mem_map, mem_covers, ih]
        rintro ⟨p, hp, tail, ⟨ht, hlen⟩, rfl⟩
        exact ⟨.cons hp ht, congrArg Nat.succ hlen⟩
      · rintro ⟨hc, hlen⟩
        cases hc with
        | nil => simp at hlen
        | cons hp ht =>
            exact List.mem_flatMap.mpr ⟨_, (mem_covers _ _).mpr hp,
              List.mem_map.mpr ⟨_, ih.mpr ⟨ht, Nat.succ.inj hlen⟩, rfl⟩⟩

private def rank (u : List Nat) : Nat :=
  ((positionPairs u.length).filter fun p => decide (u.getD p.2 0 < u.getD p.1 0)).length

private def states : List (List Nat) := (List.range' 1 5).permutations'

private def start : List Nat := [1, 2, 4, 3, 5]
private def finish : List Nat := [5, 3, 1, 4, 2]

private theorem covers_rank_check :
    states.all (fun u => (covers u).all fun p =>
      let v := swap u p
      states.contains v && decide (rank v = rank u + 1)) = true := by
  decide +kernel

private theorem chain_rank {u w : List Nat} {c : List (Nat × Nat)}
    (hc : Chain u w c) (hu : u ∈ states) : rank w = rank u + c.length := by
  induction hc with
  | nil => simp
  | @cons u w p tail hp _ ih =>
      have step := List.all_eq_true.mp (List.all_eq_true.mp covers_rank_check u hu)
        p ((mem_covers u p).mpr hp)
      have ⟨hv, hrank⟩ := Bool.and_eq_true_iff.mp step
      have htail := ih (List.contains_iff_mem.mp hv)
      have hstep := of_decide_eq_true hrank
      simp only [List.length_cons]
      omega

private def intervalChains : List (List (Nat × Nat)) := chains finish 6 start

private theorem mem_intervalChains (c : List (Nat × Nat)) :
    c ∈ intervalChains ↔ Chain start finish c := by
  rw [intervalChains, mem_chains]
  refine ⟨And.left, fun hc => ⟨hc, ?_⟩⟩
  have hstart : start ∈ states := by decide +kernel
  have h := chain_rank hc hstart
  change 7 = 1 + c.length at h
  omega

private def monomials (n : Nat) : List (Nat × Nat) → List (List Nat)
  | [] => [List.replicate (n - 1) 0]
  | p :: tail =>
      let exponents := monomials n tail
      (List.range' p.1 (p.2 - p.1)).flatMap fun k => exponents.map fun e => e.modify k (· + 1)

private theorem mem_monomials (n : Nat) (c : List (Nat × Nat)) (m : List Nat) :
    m ∈ monomials n c ↔ HasMonomial n c m := by
  induction c generalizing m with
  | nil => simp [monomials, HasMonomial]
  | cons p tail ih =>
      simp only [monomials, HasMonomial, List.mem_flatMap, List.mem_range'_1, List.mem_map]
      constructor
      · rintro ⟨k, ⟨hak, hkb⟩, e, he, rfl⟩
        exact ⟨k, hak, by omega, e, (ih e).mp he, rfl⟩
      · rintro ⟨k, hak, hkb, e, he, rfl⟩
        exact ⟨k, ⟨hak, by omega⟩, e, (ih e).mpr he, rfl⟩

private def windowVector (n : Nat) (c : List (Nat × Nat)) : List Nat :=
  (positionPairs n).map fun p => windowCount c p.1 p.2

private def vectorLE (g h : List Nat) : Bool :=
  (List.zipWith (fun a b => decide (a ≤ b)) g h).all id

private theorem vectorLE_map {α : Type} (windows : List α) (f g : α → Nat) :
    vectorLE (windows.map f) (windows.map g) = true ↔ ∀ p ∈ windows, f p ≤ g p := by
  induction windows with
  | nil => simp [vectorLE]
  | cons p windows ih =>
      simpa only [vectorLE, List.map_cons, List.zipWith_cons_cons, List.all_cons, id_eq,
        Bool.and_eq_true, decide_eq_true_eq, List.forall_mem_cons] using
        and_congr_right (fun (_ : f p ≤ g p) => ih)

private theorem vectorLE_iff (n : Nat) (c d : List (Nat × Nat)) :
    vectorLE (windowVector n c) (windowVector n d) = true ↔ WindowLE n c d := by
  rw [windowVector, windowVector, vectorLE_map]
  constructor
  · intro h i j hij hj
    exact h (i, j) ((mem_positionPairs n (i, j)).mpr ⟨hij, hj⟩)
  · intro h p hp
    have ⟨hij, hj⟩ := (mem_positionPairs n p).mp hp
    exact h p.1 p.2 hij hj

private theorem windowVector_eq {n : Nat} {c d : List (Nat × Nat)}
    (hcd : WindowLE n c d) (hdc : WindowLE n d c) : windowVector n c = windowVector n d := by
  apply List.map_congr_left
  intro p hp
  have ⟨hij, hj⟩ := (mem_positionPairs n p).mp hp
  exact Nat.le_antisymm (hcd p.1 p.2 hij hj) (hdc p.1 p.2 hij hj)

private def intervalVectors : List (List Nat) :=
  (intervalChains.map (windowVector 5)).eraseDups

private theorem mem_intervalVectors (g : List Nat) :
    g ∈ intervalVectors ↔ ∃ c, Chain start finish c ∧ windowVector 5 c = g := by
  simp only [intervalVectors, List.mem_eraseDups, List.mem_map, mem_intervalChains]

private def minimalVectors : List (List Nat) :=
  intervalVectors.filter fun g => intervalVectors.all fun h => h == g || !(vectorLE h g)

private def competingChains : List (List (Nat × Nat)) :=
  intervalChains.filter fun c => minimalVectors.contains (windowVector 5 c)

private theorem mem_competingChains (c : List (Nat × Nat)) :
    c ∈ competingChains ↔ Competing 5 start finish c := by
  simp only [competingChains, List.mem_filter, List.contains_iff_mem, minimalVectors,
    List.all_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', mem_intervalChains,
    Competing]
  constructor
  · rintro ⟨hc, _, hmin⟩
    refine ⟨hc, fun d hd hdc => ?_⟩
    have hm := (mem_intervalVectors _).mpr ⟨d, hd, rfl⟩
    rcases hmin _ hm with heq | hn
    · apply (vectorLE_iff 5 c d).mp
      simpa only [heq] using (vectorLE_iff 5 d c).mpr hdc
    · exact False.elim (Bool.noConfusion (hn.symm.trans ((vectorLE_iff 5 d c).mpr hdc)))
  · rintro ⟨hc, hmin⟩
    refine ⟨hc, (mem_intervalVectors _).mpr ⟨c, hc, rfl⟩, fun g hg => ?_⟩
    rcases (mem_intervalVectors _).mp hg with ⟨d, hd, rfl⟩
    cases hle : vectorLE (windowVector 5 d) (windowVector 5 c)
    · exact Or.inr rfl
    · have hdc := (vectorLE_iff 5 d c).mp hle
      exact Or.inl (windowVector_eq hdc (hmin d hd hdc))

private def monomialA : List Nat := [1, 2, 0, 3]
private def monomialB : List Nat := [4, 1, 0, 1]

private def chainA : List (Nat × Nat) := [(0, 1), (0, 2), (0, 4), (1, 2), (3, 4), (1, 4)]
private def chainB : List (Nat × Nat) := [(0, 1), (0, 3), (0, 2), (0, 4), (1, 2), (3, 4)]

set_option maxHeartbeats 5000000 in
private theorem supportCheck :
    intervalChains.all (fun c =>
      let support := monomials 5 c
      !(support.contains monomialA && support.contains monomialB)) = true := by
  decide +kernel

private theorem bad : BadPair 5 start finish := by
  have hA : Chain start finish chainA ∧ HasMonomial 5 chainA monomialA :=
    ⟨(mem_intervalChains _).mp (by decide +kernel), (mem_monomials _ _ _).mp (by decide +kernel)⟩
  have hB : Chain start finish chainB ∧ HasMonomial 5 chainB monomialB :=
    ⟨(mem_intervalChains _).mp (by decide +kernel), (mem_monomials _ _ _).mp (by decide +kernel)⟩
  refine ⟨⟨chainA, hA.1⟩, ?_⟩
  rintro ⟨c, hc, h⟩
  have ha := (h monomialA).mpr ⟨chainA, hA⟩
  have hb := (h monomialB).mpr ⟨chainB, hB⟩
  have impossible := List.all_eq_true.mp supportCheck c ((mem_intervalChains _).mpr hc)
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, List.contains_eq_mem, decide_eq_false_iff_not,
    mem_monomials] at impossible
  exact impossible.elim (fun noA => noA ha) (fun noB => noB hb)

set_option maxHeartbeats 8000000 in
private theorem rotationCheck :
    let initials := competingChains.map List.dropLast
    (competingChains.map List.tail).all (fun tail => !(initials.contains tail)) = true := by
  decide +kernel

private theorem no_slide {c d : List (Nat × Nat)}
    (hc : Competing 5 start finish c) (hd : Competing 5 start finish d) : ¬ Slide start c d := by
  rintro ⟨_, p, tail, q, rfl, rfl, _⟩
  have ht : tail ∈ competingChains.map List.tail :=
    List.mem_map.mpr ⟨p :: tail, (mem_competingChains _).mpr hc, rfl⟩
  have hi : tail ∈ competingChains.map List.dropLast :=
    List.mem_map.mpr ⟨tail ++ [q], (mem_competingChains _).mpr hd, by simp⟩
  have h := List.all_eq_true.mp rotationCheck tail ht
  simp only [Bool.not_eq_true'] at h
  exact Bool.noConfusion (h.symm.trans (List.contains_iff_mem.mpr hi))

theorem result : ¬ claim := by
  intro h
  have hu : start.Perm (List.range' 1 5) :=
    List.mem_permutations'.mp (show start ∈ states by decide +kernel)
  have hw : finish.Perm (List.range' 1 5) :=
    List.mem_permutations'.mp (show finish ∈ states by decide +kernel)
  obtain ⟨c, d, hc, hd, hslide⟩ := h 5 start finish hu hw bad
  exact no_slide hc hd hslide

end D5.S0.Certificates.Combinatorics.ShahBruhatSlideRefutation
