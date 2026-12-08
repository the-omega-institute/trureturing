/- GID: D5/S3/Combinatorics/PerfectMatchings/LayeredCycleParity
   generality: G
   mirror-B: D5/B/S3/Combinatorics/PerfectMatchings/LayeredCycleParity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Layered permutation cycles on finite carriers have odd support, giving a positive sign criterion. -/

import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.Find
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Order.Preorder.Finite

open scoped BigOperators

namespace D5.S3.Combinatorics.PerfectMatchings.LayeredCycleParity

/-- Rows stay strictly ordered at common levels. A path ending at row equal to its
last level cannot end before a path below it whose row is always at least its level. -/
private theorem terminal_row_lt_of_disjoint
    {f g : ℕ → ℕ} {p q : ℕ}
    (hf_step : ∀ i < p, f i ≤ f (i + 1) ∧ f (i + 1) ≤ f i + 1)
    (hg_step : ∀ i < q, g i ≤ g (i + 1) ∧ g (i + 1) ≤ g i + 1)
    (hf_bound : ∀ i ≤ p, i ≤ f i)
    (hf_end : f p = p) (hg_end : g q = q)
    (hsep : ∀ i ≤ p, i ≤ q → f i ≠ g i)
    (hstart : f 0 < g 0) : f p < g q := by
  have hlevel (i : ℕ) : i ≤ p → i ≤ q → f i < g i := by
    induction i with
    | zero => exact fun _ _ => hstart
    | succ i ih =>
      intro hip hiq
      have hlt := ih (by omega) (by omega)
      have hf := (hf_step i (by omega)).2
      have hg := (hg_step i (by omega)).1
      have hne := hsep (i + 1) hip hiq
      omega
  by_contra h
  have hqp : q ≤ p := by omega
  have hlt := hlevel q hqp le_rfl
  have hbound := hf_bound q hqp
  omega

/-- Each site is determined by its layer, absolute row, and half-index. -/
structure Layers (α : Type*) where
  row : α → ℕ
  slot : α → ℕ
  even : α → Prop
  eq_of_coords : ∀ {a b}, (even a ↔ even b) → row a = row b → slot a = slot b → a = b

/-- The four layer transitions for a moved site. -/
structure Layers.Step {α : Type*} (D : Layers α) (u v : α) : Prop where
  even_even : D.even u → D.even v →
    (D.row u ≤ D.row v ∧ D.row v ≤ D.row u + 1) ∧
      D.row v + D.slot u = D.row u + D.slot v + 1
  even_odd : D.even u → ¬ D.even v →
    D.slot u = 0 ∧ D.row v = D.row u ∧ D.slot v + 1 = D.row u
  odd_odd : ¬ D.even u → ¬ D.even v →
    (D.row v ≤ D.row u ∧ D.row u ≤ D.row v + 1) ∧ D.slot v + 1 = D.slot u
  odd_even : ¬ D.even u → D.even v →
    D.slot u = 0 ∧ D.slot v = D.row v ∧ (D.row v ≤ D.row u ∧ D.row u ≤ D.row v + 1)

section Orbit

variable {α : Type*} {c : Equiv.Perm α}

private abbrev orbit (c : Equiv.Perm α) (i : ℕ) (a : α) : α := (c ^ i) a

private theorem orbit_zero (a : α) : orbit c 0 a = a := by
  simp [orbit]

private theorem orbit_succ (i : ℕ) (a : α) : orbit c (i + 1) a = c (orbit c i a) := by
  simp only [orbit, pow_succ', Equiv.Perm.mul_apply]

private theorem orbit_add (i j : ℕ) (a : α) :
    orbit c (i + j) a = orbit c i (orbit c j a) := by
  simp only [orbit, pow_add, Equiv.Perm.mul_apply]

variable [Fintype α] [DecidableEq α] {D : Layers α}

private theorem orbit_mem {a : α} (ha : a ∈ c.support) (i : ℕ) :
    orbit c i a ∈ c.support :=
  (Equiv.Perm.pow_apply_mem_support (f := c) (n := i)).mpr ha

private abbrev IsStart (D : Layers α) (c : Equiv.Perm α) (a : α) : Prop :=
  a ∈ c.support ∧ D.even a ∧ ¬ D.even (c.symm a)

private abbrev Start (D : Layers α) (c : Equiv.Perm α) :=
  {a : α // IsStart D c a}

private theorem start_diagonal (hstep : ∀ x ∈ c.support, D.Step x (c x))
    {a : α} (ha : IsStart D c a) : D.slot a = D.row a := by
  have hp : c.symm a ∈ c.support :=
    (Equiv.Perm.apply_mem_support (f := c) (x := c.symm a)).mp
      (by simpa only [Equiv.apply_symm_apply] using ha.1)
  have hs := hstep (c.symm a) hp
  rw [Equiv.apply_symm_apply] at hs
  exact (hs.odd_even ha.2.2 ha.2.1).2.1

private theorem even_level (hstep : ∀ x ∈ c.support, D.Step x (c x))
    {a : α} (ha : a ∈ c.support) (i : ℕ)
    (he : ∀ j ≤ i, D.even (orbit c j a)) :
    D.row (orbit c i a) + D.slot a = D.row a + D.slot (orbit c i a) + i := by
  induction i with
  | zero => simp only [orbit_zero, Nat.add_zero]
  | succ i ih =>
    have hprev := ih fun j hj => he j (by omega)
    have heven := he i (by omega)
    have hnext := he (i + 1) le_rfl
    rw [orbit_succ (c := c) i a] at hnext ⊢
    have h := ((hstep (orbit c i a) (orbit_mem ha i)).even_even heven hnext).2
    omega

private theorem exists_odd_iterate (hstep : ∀ x ∈ c.support, D.Step x (c x))
    {a : α} (ha : a ∈ c.support) (he : D.even a) :
    ∃ i : ℕ, ¬ D.even (orbit c (i + 1) a) := by
  classical
  by_contra h
  have hall (i : ℕ) : D.even (orbit c i a) := by
    cases i with
    | zero => simpa only [orbit_zero] using he
    | succ i => exact not_not.mp (fun hi => h ⟨i, hi⟩)
  let maxRow := Finset.univ.sup D.row
  let i := maxRow + D.slot a + 1
  have hlevel := even_level (D := D) (c := c) hstep ha i (fun j _ => hall j)
  have hrow_le_max : D.row (orbit c i a) ≤ maxRow :=
    Finset.le_sup (f := D.row) (Finset.mem_univ (orbit c i a))
  dsimp only [i] at hlevel hrow_le_max
  omega

private theorem odd_prefix (hstep : ∀ x ∈ c.support, D.Step x (c x))
    {a : α} (ha : a ∈ c.support) (ho : ¬ D.even a) (i : ℕ)
    (hi : i ≤ D.slot a) :
    ¬ D.even (orbit c i a) ∧ D.slot (orbit c i a) + i = D.slot a := by
  induction i with
  | zero => simpa only [orbit_zero, Nat.add_zero] using And.intro ho (rfl : D.slot a = D.slot a)
  | succ i ih =>
    obtain ⟨hodd, hslot⟩ := ih (by omega)
    rw [orbit_succ (c := c) i a]
    have hs := hstep (orbit c i a) (orbit_mem ha i)
    have hnext : ¬ D.even (c (orbit c i a)) := by
      intro he
      have hzero := (hs.odd_even hodd he).1
      omega
    have hdec := (hs.odd_odd hodd hnext).2
    exact ⟨hnext, by omega⟩

private theorem odd_return (hstep : ∀ x ∈ c.support, D.Step x (c x))
    {a : α} (ha : a ∈ c.support) (ho : ¬ D.even a) :
    IsStart D c (orbit c (D.slot a + 1) a) := by
  classical
  obtain ⟨hodd, hslot⟩ := odd_prefix (D := D) (c := c) hstep ha ho (D.slot a) le_rfl
  have hs := hstep (orbit c (D.slot a) a) (orbit_mem ha (D.slot a))
  have heven : D.even (c (orbit c (D.slot a) a)) := by
    by_contra h
    have hdec := (hs.odd_odd hodd h).2
    omega
  refine ⟨orbit_mem ha _, ?_, ?_⟩
  · rw [orbit_succ]
    exact heven
  · rw [orbit_succ, Equiv.symm_apply_apply]
    exact hodd

private structure Return (D : Layers α) (c : Equiv.Perm α) (a : Start D c) where
  exit : ℕ
  target : Start D c
  target_eq : orbit c (2 * exit + 1) a.val = target.val
  minimal : ∀ i, 0 < i → i < 2 * exit + 1 → ¬ IsStart D c (orbit c i a.val)
  even_trace : ∀ i ≤ exit, D.even (orbit c i a.val) ∧
    D.row (orbit c i a.val) = D.slot (orbit c i a.val) + i
  even_end : D.row (orbit c exit a.val) = exit
  odd_trace : ∀ i ≤ exit, 0 < i →
    ¬ D.even (orbit c (2 * exit + 1 - i) a.val) ∧
    D.slot (orbit c (2 * exit + 1 - i) a.val) + 1 = i
  odd_end : D.row (orbit c (2 * exit + 1 - exit) a.val) = exit

private theorem exists_return (hstep : ∀ x ∈ c.support, D.Step x (c x))
    (a : Start D c) : Nonempty (Return D c a) := by
  classical
  have ha : a.val ∈ c.support := a.property.1
  have he : D.even a.val := a.property.2.1
  have hdiag := start_diagonal (D := D) (c := c) hstep a.property
  have witness : ∃ i : ℕ, ¬ D.even (orbit c (i + 1) a.val) :=
    exists_odd_iterate (D := D) (c := c) hstep ha he
  let b := Nat.find witness
  have hod : ¬ D.even (orbit c (b + 1) a.val) := Nat.find_spec witness
  have heven (i : ℕ) (hi : i ≤ b) : D.even (orbit c i a.val) := by
    cases i with
    | zero => simpa only [orbit_zero] using he
    | succ i => exact not_not.mp (Nat.find_min witness (show i < b by omega))
  have hlevel (i : ℕ) (hi : i ≤ b) :
      D.row (orbit c i a.val) = D.slot (orbit c i a.val) + i := by
    have h := even_level (D := D) (c := c) hstep ha i (fun j hj => heven j (hj.trans hi))
    omega
  let oddSite := orbit c (b + 1) a.val
  have hodd_mem : oddSite ∈ c.support := orbit_mem ha (b + 1)
  have hexit : D.slot (orbit c b a.val) = 0 ∧
      D.row oddSite = D.row (orbit c b a.val) ∧
      D.slot oddSite + 1 = D.row (orbit c b a.val) := by
    have hs : D.Step (orbit c b a.val) oddSite := by
      simpa only [oddSite, orbit_succ (c := c) b a.val] using
        hstep (orbit c b a.val) (orbit_mem ha b)
    exact hs.even_odd (heven b le_rfl) hod
  have hrow : D.row (orbit c b a.val) = b := by
    have h := hlevel b le_rfl
    rw [hexit.1, Nat.zero_add] at h
    exact h
  have hodd_slot : D.slot oddSite + 1 = b := hexit.2.2.trans hrow
  have hjoin (j : ℕ) : orbit c j oddSite = orbit c (b + 1 + j) a.val := by
    rw [Nat.add_comm (b + 1) j, orbit_add (c := c) j (b + 1) a.val]
  have hodd_range (i : ℕ) (hlo : b + 1 ≤ i) (hhi : i < 2 * b + 1) :
      ¬ D.even (orbit c i a.val) ∧ D.slot (orbit c i a.val) + i = 2 * b := by
    let j := i - (b + 1)
    have h := odd_prefix (D := D) (c := c) hstep hodd_mem hod j (by
      dsimp only [j]
      omega)
    have hindex : b + 1 + j = i := by
      dsimp only [j]
      omega
    rw [hjoin j, hindex] at h
    have hslot := h.2
    dsimp only [j] at hslot
    exact ⟨h.1, by omega⟩
  have hreturn := odd_return (D := D) (c := c) hstep hodd_mem hod
  rw [hjoin (D.slot oddSite + 1),
    show b + 1 + (D.slot oddSite + 1) = 2 * b + 1 by omega] at hreturn
  refine ⟨{ exit := b
            target := ⟨orbit c (2 * b + 1) a.val, hreturn⟩
            target_eq := rfl
            minimal := ?_
            even_trace := fun i hi => ⟨heven i hi, hlevel i hi⟩
            even_end := hrow
            odd_trace := ?_
            odd_end := ?_ }⟩
  · intro i hi hlt hs
    by_cases hib : i ≤ b
    · have hp := heven (i - 1) (by omega)
      have hprev : c.symm (orbit c i a.val) = orbit c (i - 1) a.val := by
        have hindex : orbit c i a.val = orbit c (i - 1 + 1) a.val :=
          congrArg (fun j => orbit c j a.val) (by omega)
        rw [hindex, orbit_succ, Equiv.symm_apply_apply]
      exact hs.2.2 (by simpa only [hprev] using hp)
    · exact (hodd_range i (by omega) hlt).1 hs.2.1
  · intro i hib hip
    have h := hodd_range (2 * b + 1 - i) (by omega) (by omega)
    have hslot := h.2
    exact ⟨h.1, by omega⟩
  · rw [show 2 * b + 1 - b = b + 1 by omega]
    exact hexit.2.1.trans hrow

/-- The reversed odd trace includes the even return site at level zero. -/
private abbrev Return.reverse {a : Start D c} (r : Return D c a) (i : ℕ) : α :=
  orbit c (2 * r.exit + 1 - i) a.val

private theorem Return.reverse_zero {a : Start D c} (r : Return D c a) :
    r.reverse 0 = r.target.val := by simpa only [Return.reverse, Nat.sub_zero] using r.target_eq

private theorem Return.orbit_reverse {a : Start D c} (r : Return D c a) (i : ℕ)
    (hi : i ≤ r.exit) : orbit c i (r.reverse i) = r.target.val := by
  rw [Return.reverse, ← orbit_add, show i + (2 * r.exit + 1 - i) = 2 * r.exit + 1 by omega]
  exact r.target_eq

private theorem Return.reverse_step (hstep : ∀ x ∈ c.support, D.Step x (c x))
    {a : Start D c} (r : Return D c a) (i : ℕ)
    (hi : i < r.exit) :
    D.row (r.reverse i) ≤ D.row (r.reverse (i + 1)) ∧
      D.row (r.reverse (i + 1)) ≤ D.row (r.reverse i) + 1 := by
  have hmem : r.reverse (i + 1) ∈ c.support := orbit_mem a.property.1 _
  have hnext : c (r.reverse (i + 1)) = r.reverse i := by
    calc
      c (r.reverse (i + 1)) = orbit c (2 * r.exit + 1 - (i + 1) + 1) a.val :=
        (orbit_succ (c := c) (2 * r.exit + 1 - (i + 1)) a.val).symm
      _ = r.reverse i := congrArg (fun j => orbit c j a.val) (by omega)
  have hs : D.Step (r.reverse (i + 1)) (r.reverse i) := by
    simpa only [hnext] using hstep (r.reverse (i + 1)) hmem
  have hodd := (r.odd_trace (i + 1) (by omega) (by omega)).1
  cases i with
  | zero =>
    have he : D.even (r.reverse 0) := by
      rw [r.reverse_zero]
      exact r.target.property.2.1
    exact (hs.odd_even hodd he).2.2
  | succ i =>
    have hp := (r.odd_trace (i + 1) (by omega) (by omega)).1
    exact (hs.odd_odd hodd hp).1

private theorem Return.reverse_bound (hstep : ∀ x ∈ c.support, D.Step x (c x))
    {a : Start D c} (r : Return D c a) (i : ℕ)
    (hi : i ≤ r.exit) : i ≤ D.row (r.reverse i) := by
  have hend : D.row (r.reverse r.exit) = r.exit := r.odd_end
  have hbound (d : ℕ) (hd : d ≤ r.exit) :
      r.exit - d ≤ D.row (r.reverse (r.exit - d)) := by
    induction d with
    | zero => simpa only [Nat.sub_zero, hend] using (le_rfl : r.exit ≤ r.exit)
    | succ d ih =>
      have hprev := ih (by omega)
      have hrow := (Return.reverse_step hstep r (r.exit - (d + 1)) (by omega)).2
      have hnext : r.exit - (d + 1) + 1 = r.exit - d := by omega
      rw [hnext] at hrow
      omega
  have h := hbound (r.exit - i) (Nat.sub_le _ _)
  rwa [show r.exit - (r.exit - i) = i by omega] at h

private theorem return_injective (returns : ∀ a : Start D c, Return D c a) :
    Function.Injective (fun a => (returns a).target) := by
  have no_shorter {a b : Start D c}
      (heq : (returns a).target = (returns b).target) (hlt : (returns a).exit < (returns b).exit) :
      False := by
    let L := 2 * (returns a).exit + 1
    let M := 2 * (returns b).exit + 1
    have hLM : L < M := by dsimp [L, M]; omega
    have hpow : orbit c L a.val = orbit c L (orbit c (M - L) b.val) := by
      rw [← orbit_add, show L + (M - L) = M by omega]
      exact (returns a).target_eq.trans ((congrArg Subtype.val heq).trans (returns b).target_eq.symm)
    have hcancel : a.val = orbit c (M - L) b.val := (c ^ L).injective hpow
    have hpos : 0 < M - L := by omega
    have hltM : M - L < M := by
      have hL : 0 < L := by dsimp only [L]; omega
      omega
    apply (returns b).minimal (M - L) hpos hltM
    rw [← hcancel]
    exact a.property
  intro a b heq
  rcases lt_trichotomy (returns a).exit (returns b).exit with hlt | he | hgt
  · exact (no_shorter heq hlt).elim
  · have hpow := (returns a).target_eq.trans
      ((congrArg Subtype.val heq).trans (returns b).target_eq.symm)
    rw [he] at hpow
    exact Subtype.ext ((c ^ (2 * (returns b).exit + 1)).injective hpow)
  · exact (no_shorter heq.symm hgt).elim

/-- A cycle following the layer transitions at its moved sites has odd support. -/
theorem odd_card_support_of_layered_cycle (hc : c.IsCycle)
    (hstep : ∀ a ∈ c.support, D.Step a (c a)) : Odd c.support.card := by
  classical
  have hrow_inj : Function.Injective (fun a : Start D c => D.row a.val) := by
    intro a b hrow
    apply Subtype.ext
    have ha := start_diagonal (D := D) (c := c) hstep a.property
    have hb := start_diagonal (D := D) (c := c) hstep b.property
    exact D.eq_of_coords (iff_of_true a.property.2.1 b.property.2.1) hrow
      (ha.trans (hrow.trans hb.symm))
  let : LinearOrder (Start D c) := LinearOrder.lift' (fun a => D.row a.val) hrow_inj
  let returns (a : Start D c) : Return D c a :=
    Classical.choice (exists_return (D := D) (c := c) hstep a)
  have hinj := return_injective returns
  have row_step (a : Start D c) (i : ℕ) (hi : i < (returns a).exit) :
      D.row (orbit c i a.val) ≤ D.row (orbit c (i + 1) a.val) ∧
        D.row (orbit c (i + 1) a.val) ≤ D.row (orbit c i a.val) + 1 := by
    have he := ((returns a).even_trace i (Nat.le_of_lt hi)).1
    have hn := ((returns a).even_trace (i + 1) (by omega)).1
    rw [orbit_succ (c := c) i a.val] at hn ⊢
    exact ((hstep (orbit c i a.val) (orbit_mem a.property.1 i)).even_even he hn).1
  have forward_order {a b : Start D c} (hab : a < b) : (returns a).exit < (returns b).exit := by
    have hsep (i : ℕ) (hi : i ≤ (returns a).exit) (hj : i ≤ (returns b).exit) :
        D.row (orbit c i a.val) ≠ D.row (orbit c i b.val) := by
      intro hrow
      obtain ⟨ha, ha_level⟩ := (returns a).even_trace i hi
      obtain ⟨hb, hb_level⟩ := (returns b).even_trace i hj
      have hslot : D.slot (orbit c i a.val) = D.slot (orbit c i b.val) := by omega
      have heq := D.eq_of_coords (iff_of_true ha hb) hrow hslot
      exact ne_of_lt hab (Subtype.ext ((c ^ i).injective heq))
    have hbound (i : ℕ) (hi : i ≤ (returns a).exit) : i ≤ D.row (orbit c i a.val) := by
      have hlevel := ((returns a).even_trace i hi).2
      omega
    have hstart : D.row (orbit c 0 a.val) < D.row (orbit c 0 b.val) := by
      simpa only [orbit_zero] using (show D.row a.val < D.row b.val from hab)
    have h := terminal_row_lt_of_disjoint
      (f := fun i => D.row (orbit c i a.val)) (g := fun i => D.row (orbit c i b.val))
      (row_step a) (row_step b) hbound
      (returns a).even_end (returns b).even_end hsep hstart
    simpa only [(returns a).even_end, (returns b).even_end] using h
  have reverse_order {a b : Start D c} (hab : (returns a).target < (returns b).target) :
      (returns a).exit < (returns b).exit := by
    let ra := returns a
    let rb := returns b
    have hea : D.row (ra.reverse ra.exit) = ra.exit := ra.odd_end
    have heb : D.row (rb.reverse rb.exit) = rb.exit := rb.odd_end
    have hsep (i : ℕ) (hi : i ≤ ra.exit) (hj : i ≤ rb.exit) :
        D.row (ra.reverse i) ≠ D.row (rb.reverse i) := by
      intro hrow
      have heq : ra.reverse i = rb.reverse i := by
        cases i with
        | zero =>
          rw [ra.reverse_zero, rb.reverse_zero] at hrow ⊢
          exact congrArg Subtype.val (hrow_inj hrow)
        | succ i =>
          obtain ⟨ha, ha_slot⟩ := ra.odd_trace (i + 1) hi (by omega)
          obtain ⟨hb, hb_slot⟩ := rb.odd_trace (i + 1) hj (by omega)
          have hslot : D.slot (ra.reverse (i + 1)) = D.slot (rb.reverse (i + 1)) := by
            change D.slot (ra.reverse (i + 1)) + 1 = i + 1 at ha_slot
            change D.slot (rb.reverse (i + 1)) + 1 = i + 1 at hb_slot
            omega
          exact D.eq_of_coords (iff_of_false ha hb) hrow hslot
      have htarget := (ra.orbit_reverse i hi).symm.trans
        ((congrArg (orbit c i) heq).trans (rb.orbit_reverse i hj))
      exact ne_of_lt hab (Subtype.ext htarget)
    have hstart : D.row (ra.reverse 0) < D.row (rb.reverse 0) := by
      rw [ra.reverse_zero, rb.reverse_zero]
      exact hab
    have h := terminal_row_lt_of_disjoint
      (f := fun i => D.row (ra.reverse i)) (g := fun i => D.row (rb.reverse i))
      (Return.reverse_step (D := D) (c := c) hstep ra)
      (Return.reverse_step (D := D) (c := c) hstep rb)
      (Return.reverse_bound hstep ra) hea heb hsep hstart
    simpa only [hea, heb] using h
  have hmono : StrictMono (fun a : Start D c => (returns a).target) := by
    intro a b hab
    have hab_exit := forward_order hab
    rcases lt_trichotomy (returns a).target (returns b).target with hlt | he | hgt
    · exact hlt
    · exact (ne_of_lt hab (hinj he)).elim
    · exact (lt_asymm hab_exit (reverse_order hgt)).elim
  have hodd : ∃ a ∈ c.support, ¬ D.even a := by
    obtain ⟨a, ha⟩ := hc.nonempty_support
    by_cases he : D.even a
    · obtain ⟨i, ho⟩ := exists_odd_iterate (D := D) (c := c) hstep ha he
      exact ⟨orbit c (i + 1) a, orbit_mem ha (i + 1), ho⟩
    · exact ⟨a, ha, he⟩
  obtain ⟨u, hu, ho⟩ := hodd
  let a : Start D c :=
    ⟨orbit c (D.slot u + 1) u, odd_return (D := D) (c := c) hstep hu ho⟩
  have hfix : (returns a).target = a := StrictMono.apply_eq (x := a) hmono
  have hcycle : c.IsCycleOn (c.support : Set α) := by
    have hset : (c.support : Set α) = {x | c x ≠ x} := by
      ext x
      exact Equiv.Perm.mem_support
    rw [hset]
    exact hc.isCycleOn
  have hpow : orbit c (2 * (returns a).exit + 1) a.val = a.val :=
    (returns a).target_eq.trans (congrArg Subtype.val hfix)
  have hdiv := (hcycle.pow_apply_eq (s := c.support) a.property.1).mp hpow
  have hcard : 0 < c.support.card := Finset.card_pos.mpr hc.nonempty_support
  have hleast : 2 * (returns a).exit + 1 ≤ c.support.card := by
    apply le_of_not_gt
    intro hlt
    apply (returns a).minimal c.support.card hcard hlt
    have hp : orbit c c.support.card a.val = a.val :=
      hcycle.pow_card_apply (s := c.support) a.property.1
    rw [hp]
    exact a.property
  exact ⟨(returns a).exit, le_antisymm (Nat.le_of_dvd (by omega) hdiv) hleast⟩

/-- Compare a supported permutation with a positive reference permutation. The
layer rules are needed only for nonloop edges in the twisted support. -/
theorem sign_eq_one_of_layered_support {ρ σ : Equiv.Perm α} {B : α → α → ℤ}
    (hρ : Equiv.Perm.sign ρ = 1) (hσ : ∀ a, B (σ a) a ≠ 0)
    (hB : ∀ u v, u ≠ v → B (ρ v) u ≠ 0 → D.Step u v) :
    Equiv.Perm.sign σ = 1 := by
  let f := ρ⁻¹ * σ
  have hf : Equiv.Perm.sign f = 1 := by
    rw [← Equiv.Perm.cycleFactorsFinset_noncommProd f]
    refine Finset.noncommProd_induction f.cycleFactorsFinset id
      (Equiv.Perm.cycleFactorsFinset_mem_commute f) (fun p => Equiv.Perm.sign p = 1)
      ?_ (Equiv.Perm.sign_one) ?_
    · intro p q hp hq
      simp only [Equiv.Perm.sign_mul, hp, hq, mul_one]
    · intro p hp
      change Equiv.Perm.sign p = 1
      obtain ⟨hc, hp_apply⟩ := Equiv.Perm.mem_cycleFactorsFinset_iff.mp hp
      have hstep_p (a : α) (ha : a ∈ p.support) : D.Step a (p a) := by
        have heq : ρ (p a) = σ a := by
          rw [hp_apply a ha]
          change ρ (ρ.symm (σ a)) = σ a
          exact ρ.apply_symm_apply (σ a)
        apply hB a (p a) (Equiv.Perm.mem_support.mp ha).symm
        rw [heq]
        exact hσ a
      rw [hc.sign, (odd_card_support_of_layered_cycle hc hstep_p).neg_one_pow, neg_neg]
  have heq : ρ * f = σ := by simp [f, ← mul_assoc]
  rw [← heq, Equiv.Perm.sign_mul, hρ, hf, mul_one]

end Orbit

end D5.S3.Combinatorics.PerfectMatchings.LayeredCycleParity
