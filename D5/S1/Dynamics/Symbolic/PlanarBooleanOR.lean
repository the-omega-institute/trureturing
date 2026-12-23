/- GID: D5/S1/Dynamics/Symbolic/PlanarBooleanOR
   generality: I
   mirror-B: D5/B/S1/Dynamics/Symbolic/PlanarBooleanOR
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S1/Dynamics/Symbolic/PlanarBooleanOR.claim; result=D5/S1/Dynamics/Symbolic/PlanarBooleanOR.result; claim=D5/S1/Dynamics/Symbolic/PlanarBooleanOR.claim
   digest: A planar Boolean monoid automaton has full-shift entropy exactly four times log two. -/

import D5.S1.Dynamics.Symbolic.MonoidCADichotomyRefutation
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.Interval.Finset.Fin

/-! A finite positive entropy example for Castronuovo, Dennunzio, Kari and Margara,
arXiv:2611.16746v1, Table 2. The argument is in trureturing-research #243. -/

set_option autoImplicit false

noncomputable section

namespace D5.S1.Dynamics.Symbolic.PlanarBooleanOR

open _root_.Dynamics ExpGrowth Filter Function Set
open scoped ENNReal Topology Uniformity SetRel

open MonoidCADichotomyRefutation (windowRel window_basis trace coverMincard_eq_traceCount
  Config localMap_continuous localMap_shift)
open LatticeGardenOfEden (localMap)

attribute [local instance] MonoidCADichotomyRefutation.orMonoid

abbrev Lattice := Fin 2 → ℤ

def east : Lattice := ![1,0]
def north : Lattice := ![0,1]

def rule (x : Config) (z : Lattice) : Bool :=
  x (z + east) || x (z + north) || x (z + east + north)

def ca : Config →* Config where
  toFun := rule
  map_one' := by
    ext z
    rfl
  map_mul' x y := by
    ext z
    change rule (x * y) z = (rule x * rule y) z
    simp only [Pi.mul_apply, rule]
    change ((x (z + east) || y (z + east)) || (x (z + north) || y (z + north)) ||
      (x (z + east + north) || y (z + east + north))) =
      ((x (z + east) || x (z + north) || x (z + east + north)) ||
      (y (z + east) || y (z + north) || y (z + east + north)))
    ac_rfl

private theorem rule_reach (x : Config) (t : ℕ) (z : Lattice) :
    rule^[t] x z = true ↔
      ∃ p : Lattice, x p = true ∧
        p 0 ≤ z 0 + t ∧ p 1 ≤ z 1 + t ∧
        z 0 + z 1 + t ≤ p 0 + p 1 := by
  induction t generalizing z with
  | zero =>
      simp only [Function.iterate_zero_apply, Nat.cast_zero]
      constructor
      · intro h
        exact ⟨z, h, by omega, by omega, by omega⟩
      · rintro ⟨p, hp, h0, h1, h2⟩
        have hp0 : p 0 = z 0 := by omega
        have hp1 : p 1 = z 1 := by omega
        have : p = z := by funext i; fin_cases i <;> assumption
        exact this ▸ hp
  | succ t ih =>
      rw [Function.iterate_succ_apply', rule]
      simp only [Bool.or_eq_true, ih, Nat.cast_succ, Pi.add_apply, east, north,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      simp only [← exists_or]
      apply exists_congr
      intro p
      by_cases hp : x p = true
      · simp only [hp, true_and]
        omega
      · simp [hp]

private def count (W : Finset Lattice) (n : ℕ) := Nat.card (range (trace rule W n))

private theorem count_mono (W : Finset Lattice) :
    Monotone (fun n => (count W n : ℝ≥0∞)) := by
  intro n m hnm
  simp only [count, ← ENat.toENNReal_coe, ← coverMincard_eq_traceCount]
  exact ENat.toENNReal_mono (coverMincard_monotone_time _ _ _ hnm)

private abbrev Stair (a b : ℕ) := {f : Fin a → Fin (b + 1) // Monotone f}

private theorem gap {a : ℕ} {f : Fin a → ℕ} (hf : StrictMono f)
    (i j : Fin a) (h : i ≤ j) : f i + j.val ≤ f j + i.val := by
  suffices aux : ∀ k : ℕ, ∀ hk : k < a, i.val ≤ k → f i + k ≤ f ⟨k, hk⟩ + i.val from
    aux j.val j.isLt h
  intro k
  induction k with
  | zero =>
    intro hk hi
    have e : i = ⟨0, hk⟩ := Fin.ext (show i.val = 0 by omega)
    rw [e]
  | succ k ih =>
    intro hk hi
    by_cases hl : i.val ≤ k
    · have h₁ := ih (by omega) hl
      have h₂ := hf (show (⟨k, by omega⟩ : Fin a) < ⟨k + 1,hk⟩ from Nat.lt_succ_self _)
      omega
    · have e : i = ⟨k + 1,hk⟩ := Fin.ext (show i.val = k + 1 by omega)
      rw [e]

private theorem stair_card (a b : ℕ) : Nat.card (Stair a b) = (a + b).choose a := by
  classical
  let A := (Finset.range (a + b)).powersetCard a
  let F (g : Stair a b) (i : Fin a) := i.val + (g.val i).val
  have strict (g : Stair a b) : StrictMono (F g) := by
    intro i j hij
    exact Nat.add_lt_add_of_lt_of_le hij (g.property hij.le)
  let enc (g : Stair a b) : A := ⟨Finset.univ.image (F g), by
    rw [Finset.mem_powersetCard]
    refine ⟨?_, by rw [Finset.card_image_of_injective _ (strict g).injective]; simp⟩
    intro j hj
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
    rw [Finset.mem_range]
    dsimp [F]
    omega⟩
  have inj : Function.Injective enc := by
    intro g g' e
    have hcard := (Finset.mem_powersetCard.mp (enc g).property).2
    have h₁ := Finset.orderEmbOfFin_unique hcard
      (fun i => Finset.mem_image_of_mem (F g) (Finset.mem_univ i)) (strict g)
    have h₂ := Finset.orderEmbOfFin_unique hcard (f := F g')
      (fun i => by rw [e]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)) (strict g')
    apply Subtype.ext
    funext i
    exact Fin.ext (Nat.add_left_cancel (congrFun (h₁.trans h₂.symm) i))
  have surj : Function.Surjective enc := by
    rintro ⟨s, hs⟩
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hs
    let f := s.orderEmbOfFin hcard
    have lo (i : Fin a) : i.val ≤ f i := by
      have h := gap f.strictMono ⟨0, Nat.zero_lt_of_lt i.isLt⟩ i (Nat.zero_le _)
      simp only [Nat.add_zero] at h
      omega
    have hi (i : Fin a) : f i ≤ i.val + b := by
      let j : Fin a := ⟨a-1, by have := i.isLt; omega⟩
      have h := gap f.strictMono i j (show i.val ≤ a-1 by omega)
      have h' : f j < a + b := Finset.mem_range.mp (hsub (s.orderEmbOfFin_mem hcard j))
      dsimp [j] at h h'
      omega
    let g : Stair a b := ⟨fun i => ⟨f i - i.val, by have := hi i; omega⟩, by
      intro i j hij
      change f i - i.val ≤ f j - j.val
      have := gap f.strictMono i j hij
      omega⟩
    refine ⟨g, Subtype.ext ?_⟩
    have hfg : F g = f := by
      funext i
      exact Nat.add_sub_of_le (lo i)
    change Finset.univ.image (F g) = s
    rw [hfg]
    exact s.image_orderEmbOfFin_univ hcard
  rw [Nat.card_congr (Equiv.ofBijective enc ⟨inj,surj⟩)]
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powersetCard, Finset.card_range]

/- Two separated observation arms recover an independent staircase in each
block and on each arm. Filling the columns below the chosen heights also
handles the very first block. -/
private abbrev Blocks (B n : ℕ) := Fin n → Stair B B

private def column {B n : ℕ} (u : Blocks B n) (a b : ℤ) : Prop :=
  ∃ i : Fin n, ∃ j : Fin B,
    a = (2 * B + 1 : ℤ) + (i.val * B + j.val : ℕ) ∧ b + j.val ≤ ((u i).val j).val + (B : ℤ)

private def input {B n : ℕ} (u v : Blocks B n) (p : Lattice) : Bool := by
  classical
  exact decide (column u (p 0) (p 1) ∨ column v (p 1) (p 0))

private theorem col_read {B n : ℕ} (u : Blocks B n) (i : Fin n) (j : Fin B)
    (k : ℕ) (a b : ℤ) (hc : column u a b)
    (ha : a ≤ (2 * B + 1 : ℤ) + (i.val * B + j.val : ℕ))
    (hs : (2 * B + 1 : ℤ) + k + (i.val * B + j.val : ℕ) ≤ a + b) :
    k + j.val ≤ ((u i).val j).val + B := by
  obtain ⟨r, s, e, hb⟩ := hc
  rcases lt_trichotomy r i with lt | eq | gt
  · have h := Nat.mul_le_mul_right B (show r.val + 1 ≤ i.val from lt)
    rw [Nat.succ_mul] at h
    omega
  · subst r
    have h : s ≤ j := by omega
    have hv : ((u i).val s).val ≤ ((u i).val j).val := (u i).property h
    omega
  · have h := Nat.mul_le_mul_right B (show i.val + 1 ≤ r.val from gt)
    rw [Nat.succ_mul] at h
    omega

private theorem col_low {B n : ℕ} {u : Blocks B n} {a b : ℤ} (hc : column u a b) :
    b < (2 * B + 1 : ℤ) := by
  obtain ⟨r, s, _, h⟩ := hc
  omega

private def arm (B k : ℕ) (side : Bool) : Lattice :=
  if side then ![(2 * B + 1 : ℤ), (k : ℤ)] else ![(k : ℤ), (2 * B + 1 : ℤ)]

private theorem read_arm {B n : ℕ} (u v : Blocks B n) (i : Fin n) (j : Fin B)
    (k : ℕ) (side : Bool) :
    rule^[i.val * B + j.val] (input u v) (arm B k side) = true ↔
      k + j.val ≤ (((if side then u else v) i).val j).val + B := by
  classical
  rw [rule_reach]
  simp only [input, decide_eq_true_eq]
  cases side <;> simp only [arm, Bool.false_eq_true, ↓reduceIte, Matrix.cons_val_zero,
    Matrix.cons_val_one] <;> constructor
  · rintro ⟨p, h|h, hx, hy, hs⟩
    · have := col_low h
      omega
    · exact col_read v i j k (p 1) (p 0) h hy (by omega)
  · intro h
    refine ⟨![(k : ℤ), (2 * B + 1 : ℤ) + (i.val * B + j.val : ℕ)],
      Or.inr ⟨i, j, rfl, ?_⟩, ?_, ?_, ?_⟩ <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] <;> omega
  · rintro ⟨p, h|h, hx, hy, hs⟩
    · exact col_read u i j k (p 0) (p 1) h hx hs
    · have := col_low h
      omega
  · intro h
    refine ⟨![(2 * B + 1 : ℤ) + (i.val * B + j.val : ℕ), (k : ℤ)],
      Or.inl ⟨i, j, rfl, ?_⟩, ?_, ?_, ?_⟩ <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] <;> omega

private def arms (B : ℕ) : Finset Lattice := by
  classical
  exact Finset.univ.image fun p : Fin (2 * B + 1) × Bool => arm B p.1.val p.2

private theorem lower_count (B n : ℕ) :
    (Nat.centralBinom B ^ 2) ^ n ≤ count (arms B) (B * n) := by
  classical
  let f (p : Blocks B n × Blocks B n) : range (trace rule (arms B) (B * n)) :=
    ⟨_, mem_range_self (input p.1 p.2)⟩
  have hf : Injective f := by
    intro p q hpq
    have same (i : Fin n) (j : Fin B) (k : ℕ) (hk : k < 2 * B + 1) (s : Bool) :
        k + j.val ≤ (((if s then p.1 else p.2) i).val j).val + B ↔
        k + j.val ≤ (((if s then q.1 else q.2) i).val j).val + B := by
      have h := Nat.mul_le_mul_right B (show i.val + 1 ≤ n from i.isLt)
      rw [Nat.succ_mul, Nat.mul_comm n B] at h
      have hm : arm B k s ∈ arms B :=
        Finset.mem_image.mpr ⟨(⟨k,hk⟩,s), Finset.mem_univ _, rfl⟩
      have ht := congrFun (congrArg Subtype.val hpq)
        (⟨i.val * B + j.val, by omega⟩, ⟨arm B k s,hm⟩)
      rw [← read_arm p.1 p.2, ← read_arm q.1 q.2, show
        rule^[i.val * B + j.val] (input p.1 p.2) (arm B k s) =
        rule^[i.val * B + j.val] (input q.1 q.2) (arm B k s) from ht]
    have eq (s : Bool) : (if s then p.1 else p.2) = (if s then q.1 else q.2) := by
      funext i
      apply Subtype.ext
      funext j
      apply Fin.ext
      have a := same i j ((((if s then p.1 else p.2) i).val j).val + B - j.val) (by omega) s
      have b := same i j ((((if s then q.1 else q.2) i).val j).val + B - j.val) (by omega) s
      omega
    exact Prod.ext (eq true) (eq false)
  have h := Nat.card_le_card_of_injective f hf
  rw [Nat.card_prod, Nat.card_fun, stair_card, Nat.card_fin] at h
  simpa only [count, Nat.centralBinom_eq_two_mul_choose, two_mul, pow_two, mul_pow] using h

/- Finite monotone predicates are determined by the size of each final
segment. Encode a two-dimensional upper set by these sizes. -/
private def height {a : ℕ} (P : Fin a → Prop) : Fin (a + 1) := by
  classical
  exact ⟨(Finset.univ.filter P).card, Nat.lt_succ_of_le (by
    simpa using (Finset.card_filter_le Finset.univ P))⟩

private theorem height_mono {a : ℕ} {P Q : Fin a → Prop} (h : ∀ k, P k → Q k) :
    height P ≤ height Q := by
  classical
  exact Finset.card_le_card (Finset.monotone_filter_right Finset.univ (fun k _ => h k))

private theorem height_spec {a : ℕ} (P : Fin a → Prop) (h : Monotone P) (k : Fin a) :
    P k ↔ a ≤ k.val + (height P).val := by
  classical
  change P k ↔ a ≤ k.val + (Finset.univ.filter P).card
  constructor
  · intro hk
    have hsub : Finset.Ici k ⊆ Finset.univ.filter P := by
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h (Finset.mem_Ici.mp hi) hk⟩
    have hc := Finset.card_le_card hsub
    rw [Fin.card_Ici] at hc
    omega
  · intro hk
    by_contra he
    have hsub : Finset.univ.filter P ⊆ Finset.Ioi k := by
      intro i hi
      exact Finset.mem_Ioi.mpr (lt_of_not_ge fun hi' => he (h hi' (Finset.mem_filter.mp hi).2))
    have hc := Finset.card_le_card hsub
    rw [Fin.card_Ioi] at hc
    omega

private def shape {a : ℕ} (P : Fin a → Fin a → Prop)
    (h : ∀ i j, i ≤ j → ∀ k, P i k → P j k) : Stair a a :=
  ⟨fun i => height (P i), fun i j hij => height_mono (h i j hij)⟩

private def edge (x : Config) (T r L : ℕ) (c : Fin 2)
    (i j : Fin (L + 4 * r + 1)) : Prop :=
  ∃ p : Lattice, x p = true ∧ p c ≤ (T : ℤ) - r ∧
    p (1-c) ≤ (T : ℤ) - 2 * r + i.val ∧
    (T : ℤ) + L + 2 * r - j.val ≤ p 0 + p 1

private def boundary (x : Config) (T r L : ℕ) (c : Fin 2) :
    Stair (L + 4 * r + 1) (L + 4 * r + 1) :=
  shape (edge x T r L c) (by
    rintro i j hij k ⟨p, hp, h, h', hs⟩
    exact ⟨p,hp,h,by omega,hs⟩)

private def center (x : Config) (z : Lattice) (T r L : ℕ) (k : Fin L) : Prop :=
  ∃ p : Lattice, x p = true ∧ (T : ℤ)-r < p 0 ∧ (T : ℤ)-r < p 1 ∧
    p 0 ≤ z 0 + (T : ℤ) + k.val ∧ p 1 ≤ z 1 + (T : ℤ) + k.val

private abbrev Frame (W : Finset Lattice) (r L : ℕ) :=
  (Fin 2 → Stair (L + 4 * r + 1) (L + 4 * r + 1)) × (W → Fin (L + 1))

private def frame (W : Finset Lattice) (x : Config) (T r L : ℕ) : Frame W r L :=
  (boundary x T r L, fun z => height (center x z.val T r L))

private def small (W : Finset Lattice) (r : ℕ) : Prop :=
  ∀ z ∈ W, ∀ i, -(r : ℤ) ≤ z i ∧ z i ≤ (r : ℤ)

private theorem frame_sound (W : Finset Lattice) (x y : Config) (T r L : ℕ)
    (hW : small W r) (hT : L + 4 * r ≤ T)
    (e : frame W x T r L = frame W y T r L) (k : Fin L) (z : W)
    (hx : rule^[T + k.val] x z.val = true) : rule^[T + k.val] y z.val = true := by
  have h0 := hW _ z.property 0
  have h1 := hW _ z.property 1
  let j : Fin (L + 4 * r + 1) :=
    ⟨((L : ℤ) + 2 * r - z.val 0 - z.val 1 - k.val).toNat, by omega⟩
  have hj : (j.val : ℤ) = (L : ℤ) + 2 * r - z.val 0 - z.val 1 - k.val := by
    dsimp [j]
    omega
  have pass (c : Fin 2) (i : Fin (L + 4 * r + 1)) :
      edge x T r L c i j → edge y T r L c i j := by
    have mono (a : Config) : Monotone (edge a T r L c i) := by
      rintro b d h ⟨p, hp, hl, hr, hs⟩
      exact ⟨p, hp, hl, hr, by omega⟩
    have he := congrArg (fun a : Frame W r L => (a.1 c).val i) e
    change height (edge x T r L c i) = height (edge y T r L c i) at he
    rw [height_spec _ (mono x), height_spec _ (mono y), he]
    exact id
  rw [rule_reach] at hx ⊢
  obtain ⟨p, hp, hp0, hp1, hs⟩ := hx
  by_cases a : p 0 ≤ (T : ℤ) - r
  · let i : Fin (L + 4 * r + 1) := ⟨(z.val 1 + 2 * r + k.val).toNat, by omega⟩
    have hi : (i.val : ℤ) = z.val 1 + 2 * r + k.val := by dsimp [i]; omega
    obtain ⟨q,hq,hq0,hq1,hs'⟩ := pass 0 i ⟨p,hp,a,by change p 1 ≤ _; omega,by omega⟩
    change q 1 ≤ _ at hq1
    exact ⟨q,hq,by omega,by omega,by omega⟩
  by_cases b : p 1 ≤ (T : ℤ) - r
  · let i : Fin (L + 4 * r + 1) := ⟨(z.val 0 + 2 * r + k.val).toNat, by omega⟩
    have hi : (i.val : ℤ) = z.val 0 + 2 * r + k.val := by dsimp [i]; omega
    obtain ⟨q,hq,hq1,hq0,hs'⟩ := pass 1 i ⟨p,hp,b,by change p 0 ≤ _; omega,by omega⟩
    change q 0 ≤ _ at hq0
    exact ⟨q,hq,by omega,by omega,by omega⟩
  have mono (u : Config) : Monotone (center u z.val T r L) := by
    rintro i j hij ⟨w,hw,hl,hr,hx',hy'⟩
    exact ⟨w,hw,hl,hr,by omega,by omega⟩
  have hc : center x z.val T r L k := ⟨p,hp,by omega,by omega,by omega,by omega⟩
  have he := congrArg (fun a : Frame W r L => a.2 z) e
  change height (center x z.val T r L) = height (center y z.val T r L) at he
  rw [height_spec _ (mono x), he, ← height_spec _ (mono y)] at hc
  obtain ⟨q,hq,hl,hr,hx',hy'⟩ := hc
  exact ⟨q,hq,by omega,by omega,by omega⟩

private theorem upper_count (W : Finset Lattice) (r L n : ℕ)
    (hW : small W r) (hL : 0 < L) :
    count W (L * n) ≤ count W (L + 4 * r) *
      ((4 ^ (L + 4 * r + 1)) ^ 2 * (L + 1) ^ W.card) ^ n := by
  classical
  let P := L + 4 * r
  let R := range (trace rule W (L * n))
  let code (t : R) : range (trace rule W P) × (Fin n → Frame W r L) :=
    (⟨_, mem_range_self t.property.choose⟩,
      fun i => frame W t.property.choose (P + L * i.val) r L)
  have inj : Injective code := by
    intro t u e
    apply Subtype.ext
    rw [← t.property.choose_spec, ← u.property.choose_spec]
    funext v
    by_cases hv : v.1.val < P
    · exact congrFun (congrArg (fun a => a.1.val) e) (⟨v.1.val, hv⟩, v.2)
    let d := v.1.val - P
    let i : Fin n := ⟨d / L, by
      rw [Nat.div_lt_iff_lt_mul hL, Nat.mul_comm]
      dsimp [d]
      omega⟩
    let k : Fin L := ⟨d % L, Nat.mod_lt _ hL⟩
    have time : v.1.val = P + L * i.val + k.val := by
      have := Nat.mod_add_div d L
      change v.1.val = P + L * (d / L) + d % L
      have hd : P + d = v.1.val := Nat.add_sub_of_le (le_of_not_gt hv)
      omega
    have eq := congrFun (congrArg Prod.snd e) i
    change rule^[v.1.val] t.property.choose v.2.val = rule^[v.1.val] u.property.choose v.2.val
    rw [time]
    exact Bool.eq_iff_iff.mpr
      ⟨frame_sound W _ _ _ r L hW (Nat.le_add_right _ _) eq k v.2,
       frame_sound W _ _ _ r L hW (Nat.le_add_right _ _) eq.symm k v.2⟩
  have h := Nat.card_le_card_of_injective code inj
  rw [Nat.card_prod, Nat.card_fun, Nat.card_fin] at h
  refine h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))
  unfold Frame
  rw [Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_fin, Nat.card_fin,
    Nat.card_eq_fintype_card (α := ↥W), Fintype.card_coe, stair_card]
  apply Nat.mul_le_mul_right
  apply Nat.pow_le_pow_left
  simpa only [Nat.centralBinom_eq_two_mul_choose, two_mul] using
    Nat.centralBinom_le_four_pow (L + 4 * r + 1)

private def rate (W : Finset Lattice) :=
  expGrowthSup (fun n => (count W n : ℝ≥0∞))

private theorem entropy_eq : coverEntropy rule univ = ⨆ W, rate W := by
  rw [coverEntropy_eq_iSup_basis (window_basis Lattice Bool)]
  simp only [coverEntropyEntourage, coverMincard_eq_traceCount, ENat.toENNReal_coe,
    rate, count, iSup_true]

private theorem upper_rate (W : Finset Lattice) (r L : ℕ)
    (hW : small W r) (hL : 0 < L) :
    (L : EReal) * rate W ≤
      ((Real.log ((((4 ^ (L + 4 * r + 1)) ^ 2 * (L + 1) ^ W.card : ℕ) : ℝ))) : EReal) := by
  let K := (4 ^ (L + 4 * r + 1)) ^ 2 * (L + 1) ^ W.card
  have h : ∀ᶠ n in atTop, (count W (L * n) : ℝ≥0∞) ≤
      (count W (L + 4 * r) : ℝ≥0∞) * (K : ℝ≥0∞) ^ n :=
    Eventually.of_forall fun n => by exact_mod_cast upper_count W r L n hW hL
  have hb := expGrowthSup_le_of_eventually_le (v := fun n => (K : ℝ≥0∞) ^ n)
    (by simp : (count W (L + 4 * r) : ℝ≥0∞) ≠ ∞) h
  rw [(count_mono W).expGrowthSup_comp_mul hL.ne', expGrowthSup_pow,
    ENNReal.log_pos_real (by unfold K; positivity) (by simp), ENNReal.toReal_natCast] at hb
  exact hb

private theorem lower_rate (B : ℕ) (hB : 0 < B) :
    ((Real.log ((Nat.centralBinom B ^ 2 : ℕ) : ℝ)) : EReal) ≤
      (B : EReal) * rate (arms B) := by
  have h := expGrowthSup_monotone
    (a := fun n => ((Nat.centralBinom B ^ 2 : ℕ) : ℝ≥0∞) ^ n)
    (b := fun n => (count (arms B) (B * n) : ℝ≥0∞))
    (fun n => by dsimp only; exact_mod_cast lower_count B n)
  have := Nat.centralBinom_pos B
  rw [(count_mono (arms B)).expGrowthSup_comp_mul hB.ne', expGrowthSup_pow,
    ENNReal.log_pos_real (by positivity) (by simp), ENNReal.toReal_natCast] at h
  exact h

private theorem div_upper {x : EReal} {y : ℝ} {n : ℕ} (hn : 0 < n)
    (h : (n : EReal) * x ≤ y) : x ≤ ((y / n : ℝ) : EReal) := by
  rw [← EReal.coe_natCast] at h
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  induction x with
  | bot => exact bot_le
  | top => rw [EReal.coe_mul_top_of_pos hp] at h; exact (not_le_of_gt (EReal.coe_lt_top _) h).elim
  | coe x =>
    rw [← EReal.coe_mul, EReal.coe_le_coe_iff, mul_comm] at h
    exact EReal.coe_le_coe_iff.mpr ((le_div_iff₀ hp).mpr h)

private theorem div_lower {x : EReal} {y : ℝ} {n : ℕ} (hn : 0 < n)
    (h : (y : EReal) ≤ (n : EReal) * x) : ((y / n : ℝ) : EReal) ≤ x := by
  rw [← EReal.coe_natCast] at h
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  induction x with
  | top => exact le_top
  | bot => rw [EReal.coe_mul_bot_of_pos hp] at h; exact (not_le_of_gt (EReal.bot_lt_coe _) h).elim
  | coe x =>
    rw [← EReal.coe_mul, EReal.coe_le_coe_iff, mul_comm] at h
    exact EReal.coe_le_coe_iff.mpr ((div_le_iff₀ hp).mpr h)

private theorem log_small :
    Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) / n) atTop (𝓝 0) := by
  have htop : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  convert (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp htop using 1
  funext n
  simp

private theorem log_four : Real.log 4 = 2 * Real.log 2 := by
  rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num), two_mul]

private theorem entropy_upper : coverEntropy rule univ ≤ ((4 * Real.log 2 : ℝ) : EReal) := by
  rw [entropy_eq]
  refine iSup_le fun W => ?_
  obtain ⟨r, hr⟩ := MonoidCADichotomyRefutation.window_subset_box W
  have hw : small W r := fun _ hz => MonoidCADichotomyRefutation.mem_box.mp (hr hz)
  let c := 4 * (4 * (r : ℝ) + 1) * Real.log 2
  have hlim : Tendsto (fun L : ℕ => 4 * Real.log 2 + c / L +
      W.card * (Real.log ((L : ℝ) + 1) / L)) atTop (𝓝 (4 * Real.log 2)) := by
    have hc : Tendsto (fun L : ℕ => c / (L : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using ((hc.const_add (4 * Real.log 2)).add (log_small.const_mul (W.card : ℝ)))
  apply ge_of_tendsto (EReal.tendsto_coe.mpr hlim)
  filter_upwards [eventually_gt_atTop 0] with L hL
  refine (div_upper hL (upper_rate W r L hw hL)).trans_eq ?_
  congr 1
  push_cast
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow,
    log_four]
  push_cast
  dsimp [c]
  have hL' : (L : ℝ) ≠ 0 := by positivity
  field_simp
  ring

private theorem entropy_lower : ((4 * Real.log 2 : ℝ) : EReal) ≤ coverEntropy rule univ := by
  rw [entropy_eq]
  have hlim : Tendsto (fun B : ℕ => 4 * Real.log 2 - 2 * (Real.log ((B : ℝ) + 1) / B))
      atTop (𝓝 (4 * Real.log 2)) := by
    simpa using (log_small.const_mul 2).const_sub (4 * Real.log 2)
  apply le_of_tendsto (EReal.tendsto_coe.mpr hlim)
  filter_upwards [eventually_ge_atTop 4] with B hB
  have hp : 0 < B := by omega
  refine le_trans ?_ ((div_lower hp (lower_rate B hp)).trans (le_iSup rate (arms B)))
  apply EReal.coe_le_coe_iff.mpr
  have hc := Nat.centralBinom_pos B
  have h : (4 : ℝ) ^ B ≤ B * (Nat.centralBinom B : ℝ) := by
    exact_mod_cast (Nat.four_pow_lt_mul_centralBinom B hB).le
  have hl := Real.log_le_log (by positivity) h
  rw [Real.log_pow, log_four, Real.log_mul (by positivity) (by positivity)] at hl
  have hb := Real.log_le_log (by positivity : (0 : ℝ) < B) (show (B : ℝ) ≤ B + 1 by linarith)
  rw [Nat.cast_pow, Real.log_pow]
  push_cast
  have hp' : (0 : ℝ) < B := by positivity
  field_simp
  linarith

/-- The local equation determines the exact entropy on the whole configuration space. -/
theorem exact_entropy (F : Config → Config)
    (hF : ∀ x z, F x z = (x (z + east) || x (z + north) || x (z + east + north))) :
    coverEntropy F univ = ((4 * Real.log 2 : ℝ) : EReal) := by
  have e : F = rule := funext fun x => funext (hF x)
  rw [e]
  exact le_antisymm entropy_upper entropy_lower

def claim : Prop :=
  ∀ (D : ℕ), 2 ≤ D → ∀ (A : Type) [Fintype A] [Monoid A],
    letI : UniformSpace A := ⊥
    let L := Fin D → ℤ
    let X := L → A
    ∀ F : X →* X,
      (∃ (W : Finset L) (rule : (W → A) → A),
        ∀ (x : X) (z : L), F x z = rule (fun w : W => x (z + w.val))) →
      Continuous (F : X → X) →
      (∀ (u : L) (x : X) (z : L), F (fun v : L => x (v + u)) z = F x (z + u)) →
      let h : EReal := Dynamics.coverEntropy (F : X → X) (Set.univ : Set X)
      ¬ ((0 : EReal) < h ∧ h < (⊤ : EReal))

private def offsets : Finset Lattice := {east, north, east + north}

private def localRule (p : offsets → Bool) : Bool :=
  p ⟨east, by simp [offsets]⟩ || p ⟨north, by simp [offsets]⟩ ||
    p ⟨east + north, by simp [offsets]⟩

private theorem local_eq : (ca : Config → Config) = localMap offsets localRule := by
  funext x z
  change rule x z = _
  simp only [rule, localMap, localRule, add_assoc]

/-- The full-shift entropy of the three-offset OR endomorphism is finite and positive. -/
theorem result : ¬ claim := by
  intro h
  have hc : Continuous (ca : Config → Config) := by
    rw [local_eq]
    exact localMap_continuous offsets localRule
  have hs (u : Lattice) (x : Config) (z : Lattice) :
      ca (fun v => x (v + u)) z = ca x (z + u) := by
    rw [local_eq]
    have e : (fun v => x (v + u)) = SymbolicDynamics.FullShift.shift u x := by
      funext v
      simp only [SymbolicDynamics.FullShift.shift_apply, add_comm]
    rw [e, localMap_shift, SymbolicDynamics.FullShift.shift_apply, add_comm u z]
  apply h 2 (by decide) Bool ca
    ⟨offsets, localRule, fun x z => congrFun (congrFun local_eq x) z⟩ hc hs
  change 0 < coverEntropy (ca : Config → Config) univ ∧ coverEntropy (ca : Config → Config) univ < ⊤
  rw [exact_entropy ca (fun _ _ => rfl)]
  exact ⟨EReal.coe_pos.mpr (mul_pos (by norm_num) (Real.log_pos (by norm_num))),
    EReal.coe_lt_top _⟩

end D5.S1.Dynamics.Symbolic.PlanarBooleanOR
