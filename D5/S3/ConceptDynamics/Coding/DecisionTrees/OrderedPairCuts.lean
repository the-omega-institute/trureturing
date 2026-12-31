/- GID: D5/S3/ConceptDynamics/Coding/DecisionTrees/OrderedPairCuts
   generality: G
   mirror-B: D5/B/S3/ConceptDynamics/Coding/DecisionTrees/OrderedPairCuts
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact fixed and adaptive search by prefix counts for two ordered positions. -/

import D5.S3.ConceptDynamics.Experiment.PassiveAdaptiveTranscriptUpperBound
import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.NormNum

/-! Omega original.

The fixed and adaptive prefix-query budgets for an unordered pair
of ordered positions, with repetitions allowed. -/

namespace D5.S3.ConceptDynamics.Coding.DecisionTrees.OrderedPairCuts

open D5.S3.ConceptDynamics.Experiment.PassiveAdaptiveTranscriptUpperBound
  (PassiveProtocol runPassiveProtocol)

/-- An unordered pair represented in increasing order, allowing equality. -/
structure Pair (n : ℕ) where
  left : Fin n
  right : Fin n
  sorted : left ≤ right

/-- Number of entries strictly below the given cut. -/
def answer {n : ℕ} (c : ℕ) (p : Pair n) : ℕ :=
  (if p.left.val < c then 1 else 0) + (if p.right.val < c then 1 else 0)

private theorem pair_ext {n : ℕ} {p q : Pair n}
    (hl : p.left = q.left) (hr : p.right = q.right) : p = q := by
  cases p
  cases q
  cases hl
  cases hr
  rfl

private theorem answer_cases {n : ℕ} {p : Pair n} {c : ℕ} :
    (answer c p = 0 ↔ c ≤ p.left.val) ∧
    (answer c p = 1 ↔ p.left.val < c ∧ c ≤ p.right.val) ∧
    (answer c p = 2 ↔ p.right.val < c) := by
  have hs : p.left.val ≤ p.right.val := p.sorted
  unfold answer
  split <;> split <;> omega

/-- Every internal cut is necessary and sufficient for a fixed query set. -/
theorem fixed_iff (n : ℕ) (S : Finset ℕ) :
    (∀ p q : Pair n, (∀ c ∈ S, answer c p = answer c q) → p = q) ↔
      ∀ c, 0 < c → c < n → c ∈ S := by
  constructor
  · intro h c hc hcn
    by_contra hnot
    let l : Fin n := ⟨c-1, by omega⟩
    let r : Fin n := ⟨c, hcn⟩
    let p : Pair n := ⟨l,l,Nat.le_refl _⟩
    let q : Pair n := ⟨r,r,Nat.le_refl _⟩
    have hh := h p q (by
      intro j hj
      have hjc : j ≠ c := fun he => hnot (he ▸ hj)
      unfold answer
      dsimp [p,q,l,r]
      split <;> split <;> simp_all <;> omega)
    have he := congrArg (fun t : Pair n => t.left.val) hh
    change c-1 = c at he
    omega
  · intro h p q hagree
    apply pair_ext <;> apply Fin.ext
    · by_contra! he
      rcases lt_or_gt_of_ne he with hlt | hgt
      · let c := q.left.val
        have hc : c ∈ S := h c (by omega) q.left.isLt
        have e := hagree c hc
        have z := (answer_cases (p := q) (c := c)).1.mpr le_rfl
        have w := (answer_cases (p := p) (c := c)).1.mp (e.trans z)
        omega
      · let c := p.left.val
        have hc : c ∈ S := h c (by omega) p.left.isLt
        have e := hagree c hc
        have z := (answer_cases (p := p) (c := c)).1.mpr le_rfl
        have w := (answer_cases (p := q) (c := c)).1.mp (e.symm.trans z)
        omega
    · by_contra! he
      rcases lt_or_gt_of_ne he with hlt | hgt
      · let c := q.right.val
        have hc : c ∈ S := h c (by omega) q.right.isLt
        have e := hagree c hc
        have z := (answer_cases (p := p) (c := c)).2.2.mpr hlt
        have w := (answer_cases (p := q) (c := c)).2.2.mp (e.symm.trans z)
        omega
      · let c := p.right.val
        have hc : c ∈ S := h c (by omega) p.right.isLt
        have e := hagree c hc
        have z := (answer_cases (p := q) (c := c)).2.2.mpr hgt
        have w := (answer_cases (p := p) (c := c)).2.2.mp (e.trans z)
        omega

private abbrev Protocol := PassiveProtocol ℕ (fun _ => ℕ)

private abbrev Run {n : ℕ} (P : Protocol) := runPassiveProtocol (@answer n) P

/-- Success and the budget are required only on actual pairs in the region. -/
def Solves {n : ℕ} (P : Protocol) (d : ℕ) (S : Pair n → Prop) : Prop :=
  (∀ p, S p → (Run P p).length ≤ d) ∧
  ∀ p q, S p → S q → Run P p = Run P q → p = q

private def Triangle {n : ℕ} (l r : ℕ) (p : Pair n) : Prop :=
  l ≤ p.left.val ∧ p.right.val < r

private def Rectangle {n : ℕ} (l a b r : ℕ) (p : Pair n) : Prop :=
  l ≤ p.left.val ∧ p.left.val < a ∧ b ≤ p.right.val ∧ p.right.val < r

private theorem stop_solves {n : ℕ} {S : Pair n → Prop} (d : ℕ)
    (hS : ∀ p q, S p → S q → p = q) : Solves .stop d S := by
  exact ⟨fun p _ => Nat.zero_le d, fun p q hp hq _ => hS p q hp hq⟩

private theorem branch_solves {n d c k : ℕ} {S : Pair n → Prop}
    {next : ℕ → Protocol} (h : Solves (.query c next) d S)
    {T : Pair n → Prop} (sub : ∀ p, T p → S p)
    (ans : ∀ p, T p → answer c p = k) :
    Solves (next k) (d-1) T := by
  constructor
  · intro p hp
    have hl := h.1 p (sub p hp)
    simp only [Run, runPassiveProtocol, ans p hp, List.length_cons] at hl
    unfold Run
    omega
  · intro p q hp hq heq
    apply h.2 p q (sub p hp) (sub q hq)
    simp only [Run, runPassiveProtocol, ans p hp, ans q hq,
      heq]

private theorem query_solves {n d c : ℕ} {S : Pair n → Prop} {next : ℕ → Protocol}
    (h : ∀ k, Solves (next k) d (fun p => S p ∧ answer c p = k)) :
    Solves (.query c next) (d+1) S := by
  constructor
  · intro p hp
    exact Nat.succ_le_succ ((h (answer c p)).1 p ⟨hp,rfl⟩)
  · intro p q hp hq he
    change (⟨c,answer c p⟩ : Sigma (fun _ : ℕ => ℕ)) :: Run (next (answer c p)) p =
      ⟨c,answer c q⟩ :: Run (next (answer c q)) q at he
    have e : answer c p = answer c q := by
      have hh := (List.cons.inj he).1
      exact congrArg (fun v : Sigma (fun _ : ℕ => ℕ) => v.2) hh
    have et := (List.cons.inj he).2
    rw [← e] at et
    exact (h (answer c p)).2 p q ⟨hp,rfl⟩ ⟨hq,e.symm⟩ et

private theorem solves_mono {n d : ℕ} {P : Protocol} {S T : Pair n → Prop}
    (h : Solves P d S) (sub : ∀ p, T p → S p) : Solves P d T :=
  ⟨fun p hp => h.1 p (sub p hp), fun p q hp hq e => h.2 p q (sub p hp) (sub q hq) e⟩

private theorem triangle_diagonal {n l r : ℕ} (hr : r ≤ n) (hl : l < r) :
    ∃ p : Pair n, Triangle l r p := by
  let i : Fin n := ⟨l,by omega⟩
  exact ⟨⟨i,i,Nat.le_refl _⟩, Nat.le_refl _, hl⟩

private theorem rectangle_point {n l a b r : ℕ} (hla : l < a)
    (hab : a ≤ b) (hbr : b < r) (hr : r ≤ n) :
    ∃ p : Pair n, Rectangle l a b r p :=
  ⟨⟨⟨l,by omega⟩, ⟨b,by omega⟩, show l ≤ b by omega⟩, le_rfl,hla,le_rfl,hbr⟩

private theorem small_rectangle {n l a b r : ℕ} (hl : a-l ≤ 1)
    (hr : r-b ≤ 1) (p q : Pair n) (hp : Rectangle l a b r p)
    (hq : Rectangle l a b r q) : p = q := by
  obtain ⟨pl,pa,pb,pr⟩ := hp
  obtain ⟨ql,qa,qb,qr⟩ := hq
  apply pair_ext <;> apply Fin.ext <;> omega

private theorem small_triangle {n l r : ℕ} (h : r-l ≤ 1) (p q : Pair n)
    (hp : Triangle l r p) (hq : Triangle l r q) : p = q := by
  have hs : p.left.val ≤ p.right.val := p.sorted
  have hs' : q.left.val ≤ q.right.val := q.sorted
  obtain ⟨pl,pr⟩ := hp
  obtain ⟨ql,qr⟩ := hq
  apply pair_ext <;> apply Fin.ext <;> omega

private theorem clog_bound {x d : ℕ} : Nat.clog 2 x ≤ d ↔ x ≤ 2^d :=
  Nat.clog_le_iff_le_pow (by decide)

private theorem pow_mono {a b : ℕ} (h : a ≤ b) : 2^a ≤ (2 : ℕ)^b :=
  Nat.pow_le_pow_right (by decide) h

private theorem max_half_clog {x a b : ℕ} (h : a+b=x) :
    Nat.clog 2 x ≤ max (Nat.clog 2 a) (Nat.clog 2 b)+1 := by
  apply clog_bound.mpr
  rw [Nat.pow_succ]
  have ha := clog_bound.mp (le_max_left (Nat.clog 2 a) (Nat.clog 2 b))
  have hb := clog_bound.mp (le_max_right (Nat.clog 2 a) (Nat.clog 2 b))
  omega


private def atPair {n : ℕ} (x y : ℕ) (h : x ≤ y) (hy : y < n) : Pair n :=
  ⟨⟨x,by omega⟩,⟨y,hy⟩,h⟩

private theorem positive_budget_of_query {n c d : ℕ} {S : Pair n → Prop}
    {next : ℕ → Protocol} (h : Solves (.query c next) d S)
    (p : Pair n) (hp : S p) : 0 < d := by
  have hl := h.1 p hp
  change (Run (next (answer c p)) p).length + 1 ≤ d at hl
  omega

private theorem rect_left_zero {n l a b r c : ℕ} (hlc : l ≤ c) (_hca : c ≤ a)
    (p : Pair n) :
    Rectangle l a b r p ∧ answer c p = 0 ↔ Rectangle c a b r p := by
  simp only [Rectangle, answer_cases.1]
  omega

private theorem rect_left_one {n l a b r c : ℕ} (_hca : c ≤ a) (hab : a ≤ b)
    (p : Pair n) :
    Rectangle l a b r p ∧ answer c p = 1 ↔ Rectangle l c b r p := by
  simp only [Rectangle, answer_cases.2.1]
  omega

private theorem rect_right_one {n l a b r c : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (p : Pair n) :
    Rectangle l a b r p ∧ answer c p = 1 ↔ Rectangle l a c r p := by
  simp only [Rectangle, answer_cases.2.1]
  omega

private theorem rect_right_two {n l a b r c : ℕ} (hcr : c ≤ r) (p : Pair n) :
    Rectangle l a b r p ∧ answer c p = 2 ↔ Rectangle l a b c p := by
  simp only [Rectangle, answer_cases.2.2]
  omega

private theorem branch_exact {n d c k : ℕ} {S T : Pair n → Prop}
    {next : ℕ → Protocol} (h : Solves (.query c next) d S)
    (he : ∀ p, S p ∧ answer c p = k ↔ T p) : Solves (next k) (d-1) T :=
  branch_solves h (fun p hp => ((he p).mpr hp).1) (fun p hp => ((he p).mpr hp).2)

private theorem rectangle_lower {n : ℕ} (P : Protocol) (d l a b r : ℕ)
    (hla : l < a) (hab : a ≤ b) (hbr : b < r) (hrn : r ≤ n)
    (h : Solves P d (@Rectangle n l a b r)) :
    Nat.clog 2 (a-l) + Nat.clog 2 (r-b) ≤ d := by
  induction P generalizing d l a b r with
  | stop =>
      let p : Pair n := atPair l b (by omega) (by omega)
      let x : Pair n := atPair (a-1) b (by omega) (by omega)
      let y : Pair n := atPair l (r-1) (by omega) (by omega)
      have hp : Rectangle l a b r p := ⟨Nat.le_refl _, hla, Nat.le_refl _, hbr⟩
      have hx : Rectangle l a b r x := ⟨by change l ≤ a-1; omega,
        by change a-1 < a; omega, Nat.le_refl _, hbr⟩
      have hy : Rectangle l a b r y := ⟨Nat.le_refl _,hla,
        by change b ≤ r-1; omega, by change r-1 < r; omega⟩
      have e := congrArg (fun p : Pair n => p.left.val) (h.2 p x hp hx rfl)
      have e' := congrArg (fun p : Pair n => p.right.val) (h.2 p y hp hy rfl)
      change l = a-1 at e
      change b = r-1 at e'
      rw [Nat.clog_of_right_le_one (by omega : a-l ≤ 1),
        Nat.clog_of_right_le_one (by omega : r-b ≤ 1)]
      exact Nat.zero_le _
  | query c next ih =>
      have recurse_const (k : ℕ) (ans : ∀ p : Pair n, Rectangle l a b r p → answer c p = k) :
          Nat.clog 2 (a-l) + Nat.clog 2 (r-b) ≤ d := by
        have h' := ih k (d-1) l a b r hla hab hbr hrn
          (branch_solves h (fun _ hp => hp) ans)
        omega
      by_cases hcl : c ≤ l
      · apply recurse_const 0
        intro p hp
        exact answer_cases.1.mpr (by have := hp.1; omega)
      by_cases hca : c < a
      · obtain ⟨p,hp⟩ := rectangle_point hla hab hbr hrn
        have hd := positive_budget_of_query h p hp
        have h₀ := ih 0 (d-1) c a b r hca hab hbr hrn
          (branch_exact h (rect_left_zero (by omega) (by omega)))
        have h₁ := ih 1 (d-1) l c b r (by omega) (by omega) hbr hrn
          (branch_exact h (rect_left_one (by omega) hab))
        have hm := max_half_clog (show (a-c)+(c-l)=a-l by omega)
        omega
      by_cases hcb : c ≤ b
      · apply recurse_const 1
        intro p hp
        obtain ⟨_,hpa,hpb,_⟩ := hp
        exact answer_cases.2.1.mpr ⟨by omega,by omega⟩
      by_cases hcr : c < r
      · obtain ⟨p,hp⟩ := rectangle_point hla hab hbr hrn
        have hd := positive_budget_of_query h p hp
        have h₁ := ih 1 (d-1) l a c r hla (by omega) hcr hrn
          (branch_exact h (rect_right_one hab (by omega)))
        have h₂ := ih 2 (d-1) l a b c hla hab (by omega) (by omega)
          (branch_exact h (rect_right_two (by omega)))
        have hm := max_half_clog (show (r-c)+(c-b)=r-b by omega)
        omega
      · apply recurse_const 2
        intro p hp
        exact answer_cases.2.2.mpr (by have := hp.2.2.2; omega)

private theorem clog_split {x : ℕ} (hx : 1 < x) :
    ∃ c, 0 < c ∧ c < x ∧
      Nat.clog 2 c + 1 ≤ Nat.clog 2 x ∧ Nat.clog 2 (x-c) + 1 ≤ Nat.clog 2 x := by
  let u := Nat.clog 2 x
  have hpos : 0 < u := by
    by_contra! h
    have hu : u = 0 := by omega
    have he := clog_bound.mp (show Nat.clog 2 x ≤ 0 from hu.le)
    simp at he
    omega
  let c : ℕ := 2^(u-1)
  have hc : c < x := by
    by_contra! h
    have he := clog_bound.mpr (show x ≤ 2^(u-1) from h)
    omega
  have hle : x ≤ c*2 := by
    unfold c
    have hp : 2^(u-1)*2 = 2^u := by
      rw [← Nat.pow_succ]
      congr 1
      omega
    rw [hp]
    exact clog_bound.mp (Nat.le_refl _)
  refine ⟨c, Nat.two_pow_pos _, hc, ?_, ?_⟩
  · have e : Nat.clog 2 c ≤ u-1 := clog_bound.mpr (Nat.le_refl _)
    omega
  · have e : Nat.clog 2 (x-c) ≤ u-1 := clog_bound.mpr (by change x-c ≤ c; omega)
    omega

private theorem rectangle_upper {n : ℕ} (d l a b r : ℕ)
    (hla : l < a) (hab : a ≤ b) (hbr : b < r) (hrn : r ≤ n)
    (h : Nat.clog 2 (a-l) + Nat.clog 2 (r-b) ≤ d) :
    ∃ P : Protocol, Solves P d (@Rectangle n l a b r) := by
  induction d generalizing l a b r with
  | zero =>
      have h₁ := clog_bound.mp (show Nat.clog 2 (a-l) ≤ 0 by omega)
      have h₂ := clog_bound.mp (show Nat.clog 2 (r-b) ≤ 0 by omega)
      exact ⟨.stop,stop_solves _ (small_rectangle h₁ h₂)⟩
  | succ d ih =>
      by_cases hlarge : 1 < a-l
      · obtain ⟨k,hk,hka,hL,hR⟩ := clog_split hlarge
        let c := l+k
        have hL' : Nat.clog 2 (c-l)+Nat.clog 2 (r-b) ≤ d := by
          dsimp [c]; rw [Nat.add_sub_cancel_left]; omega
        have hR' : Nat.clog 2 (a-c)+Nat.clog 2 (r-b) ≤ d := by
          have e : a-c = a-l-k := by dsimp [c]; omega
          rw [e]; omega
        obtain ⟨PL,hPL⟩ := ih l c b r (by dsimp [c]; omega)
          (by dsimp [c]; omega) hbr hrn hL'
        obtain ⟨PR,hPR⟩ := ih c a b r (by dsimp [c]; omega) hab hbr hrn hR'
        refine ⟨.query c (fun ans => if ans = 0 then PR else PL),query_solves ?_⟩
        intro ans
        split
        · next e =>
            subst ans
            exact solves_mono hPR (fun p hp =>
              (rect_left_zero (by dsimp [c]; omega) (by dsimp [c]; omega) p).mp hp)
        · next e =>
            apply solves_mono hPL
            intro p hp
            apply (rect_left_one (by dsimp [c]; omega) hab p).mp
            refine ⟨hp.1,?_⟩
            have hb := hp.1.2.2.1
            have hcr : c ≤ p.right.val := by dsimp [c] at *; omega
            have e' := hp.2
            unfold answer at e'
            rw [ite_eq_right (not_lt.mpr hcr), Nat.add_zero] at e'
            split at e' <;> omega
      · by_cases hlarge' : 1 < r-b
        · obtain ⟨k,hk,hkr,hL,hR⟩ := clog_split hlarge'
          let c := b+k
          have hL' : Nat.clog 2 (a-l)+Nat.clog 2 (c-b) ≤ d := by
            dsimp [c]; rw [Nat.add_sub_cancel_left]; omega
          have hR' : Nat.clog 2 (a-l)+Nat.clog 2 (r-c) ≤ d := by
            have e : r-c = r-b-k := by dsimp [c]; omega
            rw [e]; omega
          obtain ⟨PL,hPL⟩ := ih l a b c hla hab (by dsimp [c]; omega)
            (by dsimp [c]; omega) hL'
          obtain ⟨PR,hPR⟩ := ih l a c r hla (by dsimp [c]; omega)
            (by dsimp [c]; omega) hrn hR'
          refine ⟨.query c (fun ans => if ans = 2 then PL else PR),query_solves ?_⟩
          intro ans
          split
          · next e =>
              subst ans
              exact solves_mono hPL (fun p hp =>
                (rect_right_two (by dsimp [c]; omega) p).mp hp)
          · next e =>
              apply solves_mono hPR
              intro p hp
              apply (rect_right_one hab (by dsimp [c]; omega) p).mp
              refine ⟨hp.1,?_⟩
              have ha := hp.1.2.1
              have hlc : p.left.val < c := by dsimp [c] at *; omega
              have e' := hp.2
              unfold answer at e'
              rw [ite_eq_left hlc] at e'
              split at e' <;> omega
        · exact ⟨.stop, stop_solves _ (small_rectangle (by omega) (by omega))⟩


/-- Maximum number of linearly ordered positions that can be searched
with the given number of prefix-count queries. -/
def capacity (d : ℕ) : ℕ :=
  if d = 0 then 1
  else if d % 2 = 1 then 2^(d/2+1) else 3*2^(d/2-1)

private theorem capacity_zero : capacity 0 = 1 := by decide
private theorem capacity_one : capacity 1 = 2 := by decide

private theorem capacity_odd (k : ℕ) : capacity (2*k+1) = 2^(k+1) := by
  unfold capacity
  rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  congr 2
  omega

private theorem capacity_even (k : ℕ) : capacity (2*k+2) = 3*2^k := by
  unfold capacity
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  congr 2
  omega

private theorem capacity_pos (d : ℕ) : 0 < capacity d := by
  unfold capacity
  split
  · decide
  · split
    · exact Nat.two_pow_pos _
    · exact Nat.mul_pos (by decide) (Nat.two_pow_pos _)

private theorem step_bound (d a b : ℕ)
    (ha : a ≤ capacity d) (hb : b ≤ capacity d)
    (hc : Nat.clog 2 a + Nat.clog 2 b ≤ d) : a+b ≤ capacity (d+1) := by
  by_cases hd : d = 0
  · subst d
    rw [capacity_zero] at ha hb
    rw [capacity_one]
    omega
  by_cases ho : d % 2 = 1
  · let k := d/2
    have hD : d = 2*k+1 := by dsimp [k]; omega
    rw [hD, capacity_odd] at ha hb
    rw [hD, show 2*k+1+1 = 2*k+2 by omega, capacity_even]
    have hh : Nat.clog 2 a ≤ k ∨ Nat.clog 2 b ≤ k := by omega
    rw [Nat.pow_succ] at ha hb
    rcases hh with h | h
    · have h' := clog_bound.mp h
      omega
    · have h' := clog_bound.mp h
      omega
  · let k := d/2-1
    have hD : d = 2*k+2 := by dsimp [k]; omega
    rw [hD, capacity_even] at ha hb
    rw [hD, show 2*k+2+1 = 2*(k+1)+1 by omega, capacity_odd, Nat.pow_succ, Nat.pow_succ]
    rw [hD] at hc
    by_cases hA : Nat.clog 2 a ≤ k+1
    · by_cases hB : Nat.clog 2 b ≤ k+1
      · have ha' := clog_bound.mp hA
        have hb' := clog_bound.mp hB
        rw [Nat.pow_succ] at ha' hb'
        omega
      · have hb' := clog_bound.mp (show Nat.clog 2 a ≤ k by omega)
        omega
    · have ha' := clog_bound.mp (show Nat.clog 2 b ≤ k by omega)
      omega

private theorem capacity_step (d : ℕ) : capacity d ≤ capacity (d+1) := by
  have h (k : ℕ) : capacity (2*k+1) ≤ capacity (2*k+2) := by
    rw [capacity_odd, capacity_even, Nat.pow_succ]
    omega
  by_cases hd : d = 0
  · subst d
    rw [capacity_zero,capacity_one]
    decide
  by_cases ho : d % 2 = 1
  · have e : d = 2*(d/2)+1 := by omega
    rw [e, show 2*(d/2)+1+1 = 2*(d/2)+2 by omega]
    exact h _
  · let k := d/2-1
    have e : d = 2*k+2 := by dsimp [k]; omega
    rw [e, show 2*k+2+1 = 2*(k+1)+1 by omega, capacity_even, capacity_odd,
      Nat.pow_succ, Nat.pow_succ]
    omega

private theorem capacity_split (d : ℕ) : ∃ a b, 0 < a ∧ 0 < b ∧
    a+b = capacity (d+1) ∧ a ≤ capacity d ∧ b ≤ capacity d ∧
    Nat.clog 2 a + Nat.clog 2 b ≤ d := by
  by_cases hd : d = 0
  · subst d
    refine ⟨1,1,by decide,by decide,?_⟩
    norm_num [capacity_zero,capacity_one,Nat.clog_of_right_le_one]
  by_cases ho : d % 2 = 1
  · let k := d/2
    have hD : d = 2*k+1 := by dsimp [k]; omega
    rw [hD, capacity_odd, show 2*k+1+1 = 2*k+2 by omega, capacity_even]
    refine ⟨2^k,2^(k+1),Nat.two_pow_pos _,Nat.two_pow_pos _,?_,pow_mono (by omega),
      Nat.le_refl _,?_⟩
    · rw [Nat.pow_succ]
      omega
    · have ha := clog_bound.mpr (Nat.le_refl (2^k))
      have hb := clog_bound.mpr (Nat.le_refl (2^(k+1)))
      omega
  · let k := d/2-1
    have hD : d = 2*k+2 := by dsimp [k]; omega
    rw [hD, capacity_even, show 2*k+2+1 = 2*(k+1)+1 by omega, capacity_odd]
    refine ⟨2^(k+1),2^(k+1),Nat.two_pow_pos _,Nat.two_pow_pos _,?_,?_,?_,?_⟩
    · rw [Nat.pow_succ (2 : ℕ) (k+1)]
      omega
    · rw [Nat.pow_succ]
      omega
    · rw [Nat.pow_succ]
      omega
    · have h := clog_bound.mpr (Nat.le_refl (2^(k+1)))
      omega


private theorem tri_zero {n l r c : ℕ} (hlc : l ≤ c) (p : Pair n) :
    Triangle l r p ∧ answer c p = 0 ↔ Triangle c r p := by
  simp only [Triangle, answer_cases.1]
  omega

private theorem tri_one {n l r c : ℕ} (p : Pair n) :
    Triangle l r p ∧ answer c p = 1 ↔ Rectangle l c c r p := by
  simp only [Triangle, Rectangle, answer_cases.2.1]
  omega

private theorem tri_two {n l r c : ℕ} (hcr : c ≤ r) (p : Pair n) :
    Triangle l r p ∧ answer c p = 2 ↔ Triangle l c p := by
  simp only [Triangle, answer_cases.2.2]
  omega

private theorem triangle_lower {n : ℕ} (P : Protocol) (d l r : ℕ) (hlr : l < r)
    (hrn : r ≤ n) (h : Solves P d (@Triangle n l r)) : r-l ≤ capacity d := by
  induction P generalizing d l r with
  | stop =>
      let p : Pair n := atPair l l (Nat.le_refl _) (by omega)
      let q : Pair n := atPair (r-1) (r-1) (Nat.le_refl _) (by omega)
      have hp : Triangle l r p := ⟨Nat.le_refl _,hlr⟩
      have hq : Triangle l r q := ⟨by change l ≤ r-1; omega,
        by change r-1 < r; omega⟩
      have e := congrArg (fun p : Pair n => p.left.val) (h.2 p q hp hq rfl)
      change l = r-1 at e
      have hb := capacity_pos d
      omega
  | query c next ih =>
      obtain ⟨p,hp⟩ := triangle_diagonal hrn hlr
      have hd := positive_budget_of_query h p hp
      have hcap : capacity (d-1) ≤ capacity d := by
        have hstep := capacity_step (d-1)
        rwa [show d-1+1=d by omega] at hstep
      by_cases hcl : c ≤ l
      · have h' := ih 0 (d-1) l r hlr hrn
          (branch_solves h (fun _ hp => hp)
            (fun _ hp => answer_cases.1.mpr (Nat.le_trans hcl hp.1)))
        exact h'.trans hcap
      by_cases hcr : r ≤ c
      · have h' := ih 2 (d-1) l r hlr hrn
          (branch_solves h (fun _ hp => hp)
            (fun _ hp => answer_cases.2.2.mpr (Nat.lt_of_lt_of_le hp.2 hcr)))
        exact h'.trans hcap
      have h₀ := ih 0 (d-1) c r (by omega) hrn (branch_exact h (tri_zero (by omega)))
      have h₂ := ih 2 (d-1) l c (by omega) (by omega) (branch_exact h (tri_two (by omega)))
      have h₁ := rectangle_lower (next 1) (d-1) l c c r (by omega) (Nat.le_refl _)
        (by omega) hrn (branch_exact h tri_one)
      have e := step_bound (d-1) (c-l) (r-c) h₂ h₀ h₁
      rwa [show c-l+(r-c)=r-l by omega, show d-1+1=d by omega] at e

private theorem solves_pad {n d : ℕ} {P : Protocol} {S : Pair n → Prop}
    (h : Solves P d S) : Solves P (d+1) S :=
  ⟨fun p hp => (h.1 p hp).trans (Nat.le_succ _),h.2⟩

private theorem triangle_upper {n : ℕ} (d l r : ℕ) (hlr : l < r) (hrn : r ≤ n)
    (h : r-l ≤ capacity d) : ∃ P : Protocol, Solves P d (@Triangle n l r) := by
  induction d generalizing l r with
  | zero =>
      rw [capacity_zero] at h
      exact ⟨.stop,stop_solves _ (small_triangle h)⟩
  | succ d ih =>
      obtain ⟨a,b,ha,_,hs,ha',hb',hab⟩ := capacity_split d
      by_cases hsmall : r-l ≤ a
      · obtain ⟨P,hP⟩ := ih l r hlr hrn (hsmall.trans ha')
        exact ⟨P,solves_pad hP⟩
      let c := l+a
      have hcl : l < c := by dsimp [c]; omega
      have hcr : c < r := by dsimp [c]; omega
      have hL : c-l ≤ a := by dsimp [c]; omega
      have hR : r-c ≤ b := by dsimp [c] at *; omega
      have hM : Nat.clog 2 (c-l)+Nat.clog 2 (r-c) ≤ d := by
        have e := clog_bound.mp (Nat.le_refl (Nat.clog 2 a))
        have e' := clog_bound.mp (Nat.le_refl (Nat.clog 2 b))
        have hh := clog_bound.mpr (hL.trans e)
        have hh' := clog_bound.mpr (hR.trans e')
        omega
      obtain ⟨PL,hPL⟩ := ih l c hcl (by omega) (hL.trans ha')
      obtain ⟨PR,hPR⟩ := ih c r hcr hrn (hR.trans hb')
      obtain ⟨PM,hPM⟩ := rectangle_upper d l c c r hcl (Nat.le_refl _) hcr hrn hM
      refine ⟨.query c (fun k => if k = 0 then PR else if k = 1 then PM else PL),query_solves ?_⟩
      intro k
      by_cases h0 : k = 0
      · subst k
        simp only [ite_true]
        exact solves_mono hPR (fun p hp => (tri_zero (by omega) p).mp hp)
      rw [ite_eq_right h0]
      by_cases h1 : k = 1
      · subst k
        simp only [ite_true]
        exact solves_mono hPM (fun p hp => (tri_one p).mp hp)
      rw [ite_eq_right h1]
      apply solves_mono hPL
      intro p hp
      apply (tri_two (l := l) (r := r) (c := c) (by omega) p).mp
      refine ⟨hp.1,?_⟩
      have hb : answer c p ≤ 2 := by unfold answer; split <;> split <;> omega
      omega

/-- The exact deterministic adaptive capacity for identifying an unordered
pair by prefix counts. The budget is measured on actual transcripts. -/
theorem adaptive_iff (n d : ℕ) (hn : 0 < n) :
    (∃ P : PassiveProtocol ℕ (fun _ => ℕ), Solves P d (fun _ : Pair n => True)) ↔
      n ≤ capacity d := by
  have hs (p : Pair n) : Triangle 0 n p := ⟨Nat.zero_le _,p.right.isLt⟩
  constructor
  · rintro ⟨P,hP⟩
    have hb := triangle_lower P d 0 n hn (Nat.le_refl _)
      (solves_mono hP (fun _ _ => True.intro))
    simpa using hb
  · intro h
    obtain ⟨P,hP⟩ := triangle_upper d 0 n hn (Nat.le_refl _) (by simpa using h)
    exact ⟨P,solves_mono hP (fun p _ => hs p)⟩

end D5.S3.ConceptDynamics.Coding.DecisionTrees.OrderedPairCuts
