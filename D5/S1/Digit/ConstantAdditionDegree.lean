/- GID: D5/S1/Digit/ConstantAdditionDegree
   generality: G
   mirror-B: D5/B/S1/Digit/ConstantAdditionDegree
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: All higher XOR differences of order d plus one of adding a constant modulo two to the n vanish exactly for multiples of two to the n minus one minus d, bit i has order one plus the exponent excess, and its top cube along the unit vectors from the two-adic valuation up to i is identically one. -/
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Data.Nat.Factorization.Basic

set_option autoImplicit false

namespace D5.S1.Digit.ConstantAdditionDegree

open BitVec

/-- Iterated XOR difference of a word-valued map on `n`-bit words:
`xorDiff f [u₁, …, u_r] = Δ_{u_r} ⋯ Δ_{u₁} f` with `Δ_u f x = f (x ⊕ u) ⊕ f x`. -/
def xorDiff {n : ℕ} (f : BitVec n → BitVec n) : List (BitVec n) → BitVec n → BitVec n
  | [], x => f x
  | u :: us, x => xorDiff (fun y => f (y ^^^ u) ^^^ f y) us x

/-- Iterated XOR difference of a Boolean function on `n`-bit words:
`bitXorDiff f [u₁, …, u_r] = Δ_{u_r} ⋯ Δ_{u₁} f` with `Δ_u f x = f (x ⊕ u) xor f x`. -/
def bitXorDiff {n : ℕ} (f : BitVec n → Bool) : List (BitVec n) → BitVec n → Bool
  | [], x => f x
  | u :: us, x => bitXorDiff (fun y => f (y ^^^ u) ^^ f y) us x

/-- One XOR difference of a Boolean function. -/
private def delta {n : ℕ} (u : BitVec n) (f : BitVec n → Bool) : BitVec n → Bool :=
  fun y => f (y ^^^ u) ^^ f y

private theorem bitXorDiff_cons {n : ℕ} (f : BitVec n → Bool) (u : BitVec n)
    (us : List (BitVec n)) (x : BitVec n) :
    bitXorDiff f (u :: us) x = bitXorDiff (delta u f) us x := rfl

/-- `Van r f`: every `(r + 1)`-fold XOR difference of `f` vanishes identically. -/
private def Van {n : ℕ} : ℕ → (BitVec n → Bool) → Prop
  | 0, f => ∀ u x, f (x ^^^ u) = f x
  | r + 1, f => ∀ u, Van r (delta u f)

private theorem van_zero_iff {n : ℕ} (f : BitVec n → Bool) :
    Van 0 f ↔ ∀ u x, f (x ^^^ u) = f x := Iff.rfl

private theorem van_succ_iff {n : ℕ} (r : ℕ) (f : BitVec n → Bool) :
    Van (r + 1) f ↔ ∀ u, Van r (delta u f) := Iff.rfl

private theorem xor_eq_false_iff_eq (a b : Bool) : (a ^^ b) = false ↔ a = b := by
  cases a <;> cases b <;> simp

/-- The recursive vanishing order agrees with the list form. -/
private theorem van_iff_list {n : ℕ} (r : ℕ) (f : BitVec n → Bool) :
    Van r f ↔ ∀ us : List (BitVec n), us.length = r + 1 → ∀ x, bitXorDiff f us x = false := by
  induction r generalizing f with
  | zero =>
    rw [van_zero_iff]
    constructor
    · intro h us hus x
      match us, hus with
      | [u], _ => exact (xor_eq_false_iff_eq _ _).2 (h u x)
    · intro h u x
      exact (xor_eq_false_iff_eq _ _).1 (h [u] rfl x)
  | succ r ih =>
    rw [van_succ_iff]
    constructor
    · intro h us hus x
      match us, hus with
      | u :: us, hus =>
        exact (ih (delta u f)).1 (h u) us (by simpa using hus) x
    · intro h u
      exact (ih (delta u f)).2 (fun us hus x => h (u :: us) (by simp [hus]) x)

private theorem delta_const {n : ℕ} (u : BitVec n) (b : Bool) :
    delta u (fun _ => b) = fun _ => false := by
  funext y; simp [delta]

private theorem van_const {n : ℕ} (r : ℕ) (b : Bool) : Van r (fun _ : BitVec n => b) := by
  induction r generalizing b with
  | zero => intro u x; rfl
  | succ r ih => intro u; rw [delta_const]; exact ih false

private theorem delta_xor {n : ℕ} (u : BitVec n) (f g : BitVec n → Bool) :
    delta u (fun x => f x ^^ g x) = fun x => delta u f x ^^ delta u g x := by
  funext y
  simp only [delta]
  cases f (y ^^^ u) <;> cases f y <;> cases g (y ^^^ u) <;> cases g y <;> rfl

private theorem van_xor {n : ℕ} (r : ℕ) {f g : BitVec n → Bool} (hf : Van r f)
    (hg : Van r g) : Van r (fun x => f x ^^ g x) := by
  induction r generalizing f g with
  | zero =>
    intro u x
    show (f (x ^^^ u) ^^ g (x ^^^ u)) = (f x ^^ g x)
    rw [(van_zero_iff f).1 hf u x, (van_zero_iff g).1 hg u x]
  | succ r ih =>
    intro u
    rw [delta_xor]
    exact ih ((van_succ_iff r f).1 hf u) ((van_succ_iff r g).1 hg u)

private theorem delta_eq_false_of_van_zero {n : ℕ} {f : BitVec n → Bool} (hf : Van 0 f)
    (u : BitVec n) : delta u f = fun _ => false := by
  funext y
  simp only [delta]
  rw [(van_zero_iff f).1 hf u y]
  simp

private theorem van_succ_of_van {n : ℕ} (r : ℕ) {f : BitVec n → Bool} (hf : Van r f) :
    Van (r + 1) f := by
  induction r generalizing f with
  | zero =>
    intro u
    rw [delta_eq_false_of_van_zero hf]
    exact van_const 0 false
  | succ r ih =>
    intro u
    exact ih ((van_succ_iff r f).1 hf u)

private theorem van_mono {n : ℕ} {r s : ℕ} {f : BitVec n → Bool} (hf : Van r f) (hrs : r ≤ s) :
    Van s f := by
  induction s, hrs using Nat.le_induction with
  | base => exact hf
  | succ s _ ih => exact van_succ_of_van s ih

private theorem xor_xor_comm {n : ℕ} (x a b : BitVec n) : x ^^^ a ^^^ b = x ^^^ b ^^^ a := by
  rw [BitVec.xor_assoc, BitVec.xor_comm a b, ← BitVec.xor_assoc]

private theorem van_translate {n : ℕ} (r : ℕ) {f : BitVec n → Bool} (hf : Van r f)
    (a : BitVec n) : Van r (fun x => f (x ^^^ a)) := by
  induction r generalizing f with
  | zero =>
    intro u x
    show f (x ^^^ u ^^^ a) = f (x ^^^ a)
    rw [xor_xor_comm]
    exact (van_zero_iff f).1 hf u (x ^^^ a)
  | succ r ih =>
    intro u
    have h : delta u (fun x => f (x ^^^ a)) = fun x => delta u f (x ^^^ a) := by
      funext y; simp only [delta]; rw [xor_xor_comm]
    rw [h]
    exact ih ((van_succ_iff r f).1 hf u)

private theorem van_and_const {n : ℕ} (r : ℕ) {f : BitVec n → Bool} (hf : Van r f) (b : Bool) :
    Van r (fun x => b && f x) := by
  cases b
  · simpa using van_const r false
  · simpa using hf

private theorem delta_and_bit {n : ℕ} (j : ℕ) (u : BitVec n) (f : BitVec n → Bool) :
    delta u (fun x => x.getLsbD j && f x) =
      fun x => (x.getLsbD j && delta u f x) ^^ (u.getLsbD j && f (x ^^^ u)) := by
  funext y
  simp only [delta, getLsbD_xor]
  cases y.getLsbD j <;> cases u.getLsbD j <;> cases f (y ^^^ u) <;> cases f y <;> rfl

/-- **Product rule.** Multiplying by a coordinate bit raises the vanishing order by at most one. -/
private theorem van_and_bit {n : ℕ} (j r : ℕ) {f : BitVec n → Bool} (hf : Van r f) :
    Van (r + 1) (fun x => x.getLsbD j && f x) := by
  induction r generalizing f with
  | zero =>
    intro u
    rw [delta_and_bit]
    refine van_xor 0 ?_ (van_and_const 0 (van_translate 0 hf u) _)
    rw [delta_eq_false_of_van_zero hf]
    simpa using van_const 0 false
  | succ r ih =>
    intro u
    rw [delta_and_bit]
    exact van_xor (r + 1) (ih ((van_succ_iff r f).1 hf u))
      (van_and_const (r + 1) (van_translate (r + 1) hf u) _)

/-- The carry recursion with the majority written as an XOR of three products. -/
private theorem carry_succ_xor {n : ℕ} (j : ℕ) (x c : BitVec n) :
    carry (j + 1) x c false =
      (((x.getLsbD j && c.getLsbD j) ^^ (x.getLsbD j && carry j x c false)) ^^
        (c.getLsbD j && carry j x c false)) := by
  rw [carry_succ]
  cases x.getLsbD j <;> cases c.getLsbD j <;> cases carry j x c false <;> rfl

private theorem carry_eq_false_of_dvd {n w j : ℕ} {c : BitVec n} (hw : 2 ^ w ∣ c.toNat)
    (hj : j ≤ w) (x : BitVec n) : carry j x c false = false := by
  have hc : c.toNat % 2 ^ j = 0 :=
    Nat.eq_zero_of_dvd_of_lt (Nat.dvd_mod_iff (Nat.dvd_refl _) |>.mpr
      ((Nat.pow_dvd_pow 2 hj).trans hw)) (Nat.mod_lt _ (Nat.two_pow_pos j)) |> fun h => by
        exact Nat.mod_eq_zero_of_dvd ((Nat.pow_dvd_pow 2 hj).trans hw)
  have hx : x.toNat % 2 ^ j < 2 ^ j := Nat.mod_lt _ (Nat.two_pow_pos j)
  simp only [carry, hc, Bool.toNat_false]
  simp only [decide_eq_false_iff_not]
  omega

/-- The carry into bit `j` of `x + c` has vanishing order `j - w` when `2 ^ w ∣ c`. -/
private theorem van_carry {n w : ℕ} {c : BitVec n} (hw : 2 ^ w ∣ c.toNat) (j : ℕ) :
    Van (j - w) (fun x => carry j x c false) := by
  induction j with
  | zero => simpa using van_const (0 - w) false
  | succ j ih =>
    by_cases hjw : j + 1 ≤ w
    · have h : (fun x => carry (j + 1) x c false) = fun _ => false :=
        funext (carry_eq_false_of_dvd hw hjw)
      rw [h]
      exact van_const _ false
    · have h : (fun x => carry (j + 1) x c false) = fun x =>
          (((x.getLsbD j && c.getLsbD j) ^^ (x.getLsbD j && carry j x c false)) ^^
            (c.getLsbD j && carry j x c false)) := funext (carry_succ_xor j · c)
      rw [h]
      refine van_xor _ (van_xor _ ?_ ?_) ?_
      · exact van_mono (van_and_bit j 0 (van_const 0 (c.getLsbD j))) (by omega)
      · have := van_and_bit j (j - w) ih
        rwa [show j - w + 1 = j + 1 - w by omega] at this
      · exact van_mono (van_and_const _ ih _) (by omega)

private theorem getLsbD_add_const {n i : ℕ} (hi : i < n) (c : BitVec n) :
    (fun y : BitVec n => (y + c).getLsbD i) =
      fun y => y.getLsbD i ^^ (c.getLsbD i ^^ carry i y c false) :=
  funext fun y => getLsbD_add hi y c

/-- Upper bound: bit `i` of `x + c` has vanishing order `max 1 (i - w)` when `2 ^ w ∣ c`. -/
private theorem van_bit_add {n i w : ℕ} (hi : i < n) {c : BitVec n} (hw : 2 ^ w ∣ c.toNat) :
    Van (max 1 (i - w)) (fun y => (y + c).getLsbD i) := by
  rw [getLsbD_add_const hi]
  refine van_xor _ ?_ ?_
  · have := van_and_bit i 0 (van_const (n := n) 0 true)
    simp only [Bool.and_true] at this
    exact van_mono this (by omega)
  · exact van_mono (van_xor _ (van_const _ _) (van_carry hw i)) (by omega)

/-! ### Independence of a bit -/

private theorem getLsbD_xor_twoPow {n : ℕ} (x : BitVec n) (t j : ℕ) (h : t ≠ j) :
    (x ^^^ twoPow n t).getLsbD j = x.getLsbD j := by
  simp [getLsbD_xor, getLsbD_twoPow, h]

/-- The carry into bit `j` does not depend on bit `t` when `t ≥ j`, or when `t < v` and the
low `v` bits of `c` vanish. -/
private theorem carry_indep {n v t : ℕ} {c : BitVec n} (j : ℕ)
    (h : j ≤ t ∨ (2 ^ v ∣ c.toNat ∧ t < v)) (x : BitVec n) :
    carry j (x ^^^ twoPow n t) c false = carry j x c false := by
  induction j with
  | zero => simp
  | succ j ih =>
    by_cases hlow : 2 ^ v ∣ c.toNat ∧ j + 1 ≤ v
    · rw [carry_eq_false_of_dvd hlow.1 hlow.2, carry_eq_false_of_dvd hlow.1 hlow.2]
    · have htj : t ≠ j := by omega
      have h' : j ≤ t ∨ (2 ^ v ∣ c.toNat ∧ t < v) := by omega
      rw [carry_succ_xor, carry_succ_xor, getLsbD_xor_twoPow x t j htj, ih h']

/-! ### Calculus of the list differences -/

private theorem bitXorDiff_false {n : ℕ} (us : List (BitVec n)) (x : BitVec n) :
    bitXorDiff (fun _ => false) us x = false := by
  induction us with
  | nil => rfl
  | cons u us ih => rw [bitXorDiff_cons, delta_const]; exact ih

private theorem bitXorDiff_const {n : ℕ} (b : Bool) {us : List (BitVec n)} (hus : us ≠ [])
    (x : BitVec n) : bitXorDiff (fun _ => b) us x = false := by
  match us, hus with
  | u :: us, _ => rw [bitXorDiff_cons, delta_const]; exact bitXorDiff_false us x

private theorem bitXorDiff_xor {n : ℕ} (us : List (BitVec n)) (f g : BitVec n → Bool)
    (x : BitVec n) :
    bitXorDiff (fun y => f y ^^ g y) us x = (bitXorDiff f us x ^^ bitXorDiff g us x) := by
  induction us generalizing f g with
  | nil => rfl
  | cons u us ih => rw [bitXorDiff_cons, delta_xor]; exact ih _ _

private theorem delta_comm {n : ℕ} (a b : BitVec n) (f : BitVec n → Bool) :
    delta a (delta b f) = delta b (delta a f) := by
  funext y
  simp only [delta]
  rw [xor_xor_comm y a b]
  cases f (y ^^^ b ^^^ a) <;> cases f (y ^^^ a) <;> cases f (y ^^^ b) <;> cases f y <;> rfl

/-- The iterated difference depends only on the multiset of directions. -/
private theorem bitXorDiff_perm {n : ℕ} {us ws : List (BitVec n)} (h : us.Perm ws)
    (f : BitVec n → Bool) (x : BitVec n) : bitXorDiff f us x = bitXorDiff f ws x := by
  induction h generalizing f with
  | nil => rfl
  | cons a _ ih => exact ih _
  | swap a b l =>
    rw [bitXorDiff_cons, bitXorDiff_cons, bitXorDiff_cons, bitXorDiff_cons, delta_comm]
  | trans _ _ ih₁ ih₂ => exact (ih₁ f).trans (ih₂ f)

/-- A difference taken twice along the same direction vanishes. -/
private theorem delta_delta_self {n : ℕ} (u : BitVec n) (f : BitVec n → Bool) :
    delta u (delta u f) = fun _ => false := by
  funext y
  simp only [delta]
  rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  cases f (y ^^^ u) <;> cases f y <;> rfl

/-- A list with a repeated entry is a permutation of a list beginning with that entry twice. -/
private theorem exists_perm_double_of_not_nodup {α : Type} [DecidableEq α] :
    ∀ {l : List α}, ¬ l.Nodup → ∃ a r, l.Perm (a :: a :: r)
  | [], h => absurd List.nodup_nil h
  | a :: l, h => by
    by_cases ha : a ∈ l
    · exact ⟨a, l.erase a, (List.perm_cons_erase ha).cons a⟩
    · have hl : ¬ l.Nodup := fun hl => h (List.nodup_cons.2 ⟨ha, hl⟩)
      obtain ⟨b, r, hr⟩ := exists_perm_double_of_not_nodup hl
      refine ⟨b, a :: r, (hr.cons a).trans ?_⟩
      exact ((List.Perm.swap b a (b :: r)).trans ((List.Perm.swap b a r).cons b))

/-! ### The top cube -/

/-- The unit vectors `e_{v+m-1}, …, e_v`, in decreasing order. -/
private def downList (n v : ℕ) : ℕ → List (BitVec n)
  | 0 => []
  | m + 1 => twoPow n (v + m) :: downList n v m

private theorem downList_eq (n v m : ℕ) :
    downList n v m = ((List.range' v m).map (twoPow n)).reverse := by
  induction m with
  | zero => rfl
  | succ m ih => simp [downList, ih, List.range'_concat]

/-- The difference of the carry into bit `v + m + 1` along `e_v, …, e_{v+m}` is identically one,
when bits below `v` of `c` vanish and bit `v` of `c` is set. -/
private theorem carry_top_cube {n v : ℕ} {c : BitVec n} (hv : 2 ^ v ∣ c.toNat)
    (hcv : c.getLsbD v = true) (m : ℕ) (hm : v + m < n) (x : BitVec n) :
    bitXorDiff (fun y => carry (v + m + 1) y c false) (downList n v (m + 1)) x = true := by
  induction m generalizing x with
  | zero =>
    simp only [downList, bitXorDiff, Nat.add_zero, carry_succ_xor,
      carry_eq_false_of_dvd hv (Nat.le_refl v), hcv, getLsbD_xor, getLsbD_twoPow]
    have : v < n := by omega
    simp [this]
  | succ m ih =>
    have hj : v + m + 1 < n := by omega
    rw [show downList n v (m + 1 + 1) = twoPow n (v + m + 1) :: downList n v (m + 1) from rfl,
      bitXorDiff_cons]
    have h : delta (twoPow n (v + m + 1)) (fun y => carry (v + (m + 1) + 1) y c false) =
        fun y => c.getLsbD (v + m + 1) ^^ carry (v + m + 1) y c false := by
      funext y
      simp only [delta]
      rw [show v + (m + 1) + 1 = v + m + 1 + 1 from rfl,
        carry_succ_xor (v + m + 1) (y ^^^ twoPow n (v + m + 1)) c, carry_succ_xor (v + m + 1) y c,
        carry_indep (v := 0) (v + m + 1) (Or.inl (Nat.le_refl _)) y, getLsbD_xor, getLsbD_twoPow]
      simp only [hj, decide_true, Bool.and_true]
      cases y.getLsbD (v + m + 1) <;> cases c.getLsbD (v + m + 1) <;>
        cases carry (v + m + 1) y c false <;> rfl
    rw [h, bitXorDiff_xor, bitXorDiff_const _ (by simp [downList]), ih (by omega) x]
    rfl

/-- The difference of bit `v + m + 1` of `x + c` along `e_v, …, e_{v+m}` is identically one. -/
private theorem bit_top_cube {n v : ℕ} {c : BitVec n} (hv : 2 ^ v ∣ c.toNat)
    (hcv : c.getLsbD v = true) (m : ℕ) (hm : v + m + 1 < n) (x : BitVec n) :
    bitXorDiff (fun y => (y + c).getLsbD (v + m + 1)) (downList n v (m + 1)) x = true := by
  rw [getLsbD_add_const hm, bitXorDiff_xor, bitXorDiff_xor,
    bitXorDiff_const _ (by simp [downList]), carry_top_cube hv hcv m (by omega) x]
  rw [show downList n v (m + 1) = twoPow n (v + m) :: downList n v m from rfl, bitXorDiff_cons]
  have h : delta (twoPow n (v + m)) (fun y => y.getLsbD (v + m + 1)) = fun _ => false := by
    funext y
    simp only [delta]
    rw [getLsbD_xor_twoPow y (v + m) (v + m + 1) (by omega)]
    simp
  rw [h, bitXorDiff_false]
  rfl

/-- One difference along a unit vector `e_j` with `j ≥ i`, or `j < v` when `2 ^ v ∣ c`,
turns bit `i` of `x + c` into the constant bit `i` of `e_j`. -/
private theorem delta_unit_bit {n i v j : ℕ} (hi : i < n) {c : BitVec n}
    (h : i ≤ j ∨ (2 ^ v ∣ c.toNat ∧ j < v)) :
    delta (twoPow n j) (fun y => (y + c).getLsbD i) = fun _ => (twoPow n j).getLsbD i := by
  rw [getLsbD_add_const hi]
  funext y
  simp only [delta]
  rw [carry_indep i h y, getLsbD_xor]
  cases y.getLsbD i <;> cases (twoPow n j).getLsbD i <;> cases c.getLsbD i <;>
    cases carry i y c false <;> rfl

private theorem getLsbD_of_exponent {n v : ℕ} {c : BitVec n} {c' : ℕ} (hc : c.toNat = 2 ^ v * c')
    (hodd : Odd c') : c.getLsbD v = true := by
  rw [← BitVec.testBit_toNat, hc, Nat.testBit_two_pow_mul]
  simp [Nat.odd_iff.mp hodd]

/-- Part (b): the exact vanishing order of bit `i` of `x + c`. -/
private theorem bit_van_iff {n : ℕ} (c : BitVec n) {i : ℕ} (hi : i < n) (k : ℕ) :
    Van k (fun y => (y + c).getLsbD i) ↔ 1 ≤ k ∧ 2 ^ (i - k) ∣ c.toNat := by
  constructor
  · intro h
    have hk : 1 ≤ k := by
      by_contra hk0
      have h0 : Van 0 (fun y => (y + c).getLsbD i) := by
        rwa [show k = 0 by omega] at h
      have hd := delta_unit_bit (v := 0) (c := c) hi (Or.inl (Nat.le_refl i))
      have h1 := congrFun (delta_eq_false_of_van_zero h0 (twoPow n i)) 0
      rw [hd] at h1
      simp [hi] at h1
    refine ⟨hk, ?_⟩
    by_contra hnd
    have hc0 : c.toNat ≠ 0 := fun h0 => hnd (h0 ▸ dvd_zero _)
    obtain ⟨v, c', hodd, hc⟩ := Nat.exists_eq_two_pow_mul_odd hc0
    have hvi : v + k < i := by
      by_contra hvi
      exact hnd (hc ▸ Dvd.dvd.mul_right (Nat.pow_dvd_pow 2 (by omega)) c')
    have hv : 2 ^ v ∣ c.toNat := hc ▸ Dvd.intro c' rfl
    obtain ⟨m, rfl⟩ : ∃ m, i = v + m + 1 := ⟨i - v - 1, by omega⟩
    have htrue := bit_top_cube hv (getLsbD_of_exponent hc hodd) m hi 0
    have hvan : Van m (fun y => (y + c).getLsbD (v + m + 1)) := van_mono h (by omega)
    have hfalse := (van_iff_list m _).1 hvan (downList n v (m + 1))
      (by rw [downList_eq]; simp) 0
    rw [htrue] at hfalse
    exact Bool.noConfusion hfalse
  · rintro ⟨hk, hd⟩
    exact van_mono (van_bit_add hi hd) (by omega)

private theorem getLsbD_xorDiff {n : ℕ} (f : BitVec n → BitVec n) (us : List (BitVec n))
    (x : BitVec n) (i : ℕ) :
    (xorDiff f us x).getLsbD i = bitXorDiff (fun y => (f y).getLsbD i) us x := by
  induction us generalizing f with
  | nil => rfl
  | cons u us ih =>
    show (xorDiff _ us x).getLsbD i = bitXorDiff _ us x
    rw [ih]
    congr 1
    funext y
    simp [getLsbD_xor]

/-- **Higher differences of adding a constant modulo `2 ^ n`.** For `n`-bit words and a constant
`c`, with `Δ_u f (x) = f (x ⊕ u) ⊕ f x`:
(a) for every `d ≥ 1`, all `(d + 1)`-fold differences of `x ↦ x + c` vanish identically if and
only if `2 ^ (n - 1 - d)` divides `c` (truncated subtraction, i.e. `2 ^ max(n - 1 - d, 0)`);
(b) for every bit `i < n` and every `k`, all `(k + 1)`-fold differences of bit `i` of `x + c`
vanish identically if and only if `k ≥ 1` and `2 ^ (i - k)` divides `c`. -/
theorem add_const_xorDiff_iff (n : ℕ) (c : BitVec n) :
    (∀ d, 1 ≤ d →
      ((∀ us : List (BitVec n), us.length = d + 1 → ∀ x, xorDiff (fun y => y + c) us x = 0) ↔
        2 ^ (n - 1 - d) ∣ c.toNat)) ∧
    (∀ i < n, ∀ k,
      ((∀ us : List (BitVec n), us.length = k + 1 → ∀ x,
          bitXorDiff (fun y => (y + c).getLsbD i) us x = false) ↔
        1 ≤ k ∧ 2 ^ (i - k) ∣ c.toNat)) := by
  have hb : ∀ i < n, ∀ k,
      ((∀ us : List (BitVec n), us.length = k + 1 → ∀ x,
          bitXorDiff (fun y => (y + c).getLsbD i) us x = false) ↔
        1 ≤ k ∧ 2 ^ (i - k) ∣ c.toNat) := fun i hi k =>
    (van_iff_list k _).symm.trans (bit_van_iff c hi k)
  refine ⟨fun d hd => ?_, hb⟩
  have hzero : (∀ us : List (BitVec n), us.length = d + 1 → ∀ x,
      xorDiff (fun y => y + c) us x = 0) ↔ ∀ i < n, ∀ us : List (BitVec n),
        us.length = d + 1 → ∀ x, bitXorDiff (fun y => (y + c).getLsbD i) us x = false := by
    constructor
    · intro h i _ us hus x
      rw [← getLsbD_xorDiff, h us hus x]; simp
    · intro h us hus x
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [getLsbD_xorDiff, h i hi us hus x]; simp
  rw [hzero]
  constructor
  · intro h
    rcases n with _ | m
    · simp
    · simpa using ((hb m (Nat.lt_succ_self m) d).1 (h m (Nat.lt_succ_self m))).2
  · intro h i hi
    exact (hb i hi d).2 ⟨hd, (Nat.pow_dvd_pow 2 (by omega)).trans h⟩

/-- **The top cube of a sum bit.** Let `c ≠ 0` have `2`-adic valuation `v`, expressed as
`2 ^ v ∣ c` and `¬ 2 ^ (v + 1) ∣ c`, and let `v < i < n`. The `(i - v)`-fold difference of bit `i`
of `x + c` along the unit vectors `e_v, …, e_{i-1}` (in any order) is identically `1`; if moreover
`i ≥ v + 2`, the difference along any other list of `i - v` unit vectors `e_j` (repeats and
`j ≥ n`, where `e_j = 0`, allowed) is identically `0`. -/
theorem add_const_top_cube (n : ℕ) (c : BitVec n) (v : ℕ) (hv : 2 ^ v ∣ c.toNat)
    (hv' : ¬ 2 ^ (v + 1) ∣ c.toNat) {i : ℕ} (hvi : v < i) (hi : i < n) :
    (∀ J : List ℕ, J.Perm (List.range' v (i - v)) → ∀ x,
      bitXorDiff (fun y => (y + c).getLsbD i) (J.map (twoPow n)) x = true) ∧
    (v + 2 ≤ i → ∀ J : List ℕ, J.length = i - v → ¬ J.Perm (List.range' v (i - v)) → ∀ x,
        bitXorDiff (fun y => (y + c).getLsbD i) (J.map (twoPow n)) x = false) := by
  obtain ⟨q, hq⟩ := hv
  have hodd : Odd q := by
    rw [Nat.odd_iff]
    by_contra hq2
    obtain ⟨r, hr⟩ : 2 ∣ q := Nat.dvd_of_mod_eq_zero (by omega)
    exact hv' ⟨r, by rw [hq, hr, Nat.pow_succ, Nat.mul_assoc]⟩
  have hv : 2 ^ v ∣ c.toNat := ⟨q, hq⟩
  have hcv := getLsbD_of_exponent hq hodd
  obtain ⟨m, rfl⟩ : ∃ m, i = v + m + 1 := ⟨i - v - 1, by omega⟩
  have hlen : v + m + 1 - v = m + 1 := by omega
  rw [hlen]
  refine ⟨fun J hJ x => ?_, fun hm J hlenJ hJ x => ?_⟩
  · rw [bitXorDiff_perm (hJ.map (twoPow n)), ← bit_top_cube hv hcv m hi x, downList_eq]
    exact bitXorDiff_perm (List.reverse_perm _).symm _ x
  · by_cases hnd : J.Nodup
    swap
    · obtain ⟨a, r, hr⟩ := exists_perm_double_of_not_nodup hnd
      rw [bitXorDiff_perm (hr.map (twoPow n)), List.map_cons, List.map_cons, bitXorDiff_cons,
        bitXorDiff_cons, delta_delta_self]
      exact bitXorDiff_false _ x
    obtain ⟨j, hjJ, hjout⟩ : ∃ j ∈ J, ¬ (v ≤ j ∧ j < v + (m + 1)) := by
      by_contra hall
      push Not at hall
      apply hJ
      refine (hnd.subperm fun j hj => ?_).perm_of_length_le (by simp [hlenJ])
      exact List.mem_range'_1.2 (hall j hj)
    have hperm := ((List.perm_cons_erase hjJ).map (twoPow n))
    rw [bitXorDiff_perm hperm, List.map_cons, bitXorDiff_cons,
      delta_unit_bit (v := v) hi (by omega)]
    apply bitXorDiff_const
    intro h
    have := congrArg List.length h
    simp [List.length_erase_of_mem hjJ, hlenJ] at this
    omega

end D5.S1.Digit.ConstantAdditionDegree
