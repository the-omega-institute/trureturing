/- GID: D5/S3/Topology/StableCategory/JoinAttachments/CyclicStackedBlockProfile
   generality: G
   mirror-B: D5/B/S3/Topology/StableCategory/JoinAttachments/CyclicStackedBlockProfile
   mirror-E: none(waiver:no-computational-evidence)
   anchors: []
   utility: none
   digest: Periodic block profiles exist throughout the nonexceptional balanced range. -/

import D5.S3.Topology.StableCategory.JoinAttachments.BalancedCyclicBlocks
import D5.S3.Topology.StableCategory.JoinAttachments.CyclicStackedBlockLocal
import D5.S3.Topology.StableCategory.JoinAttachments.CyclicStackedWindows

/-! Periodic boundaries on the lifted line and their residues on the old
cycle. -/

set_option autoImplicit false

namespace D5.S3.Topology.StableCategory.JoinAttachments.CyclicStackedBlockProfile

open CyclicStackedBlockLocal (Widths)
open CyclicStackedWindows (rank advance)

structure Profile (D n : ℕ) where
  k : ℕ
  even : Even k
  six : 6 ≤ k
  a : ℕ → ℕ
  zero : a 0 = 0
  widths : Widths D a
  period : ∀ b, a (b + k) = a b + n
  block : ℕ → ℕ
  lower : ∀ x, a (block x) ≤ x
  upper : ∀ x, x < a (block x + 1)

namespace Profile

variable {D n : ℕ} (P : Profile D n)

theorem block_eq {x b : ℕ} (hl : P.a b ≤ x) (hu : x < P.a (b + 1)) :
    P.block x = b := by
  have h1 := P.lower x
  have h2 := P.upper x
  rcases lt_trichotomy (P.block x) b with h | h | h
  · have hm := P.widths.strict.monotone (show P.block x + 1 ≤ b by omega)
    omega
  · exact h
  · have hm := P.widths.strict.monotone (show b + 1 ≤ P.block x by omega)
    omega

theorem block_mono : Monotone P.block := by
  intro x y h
  by_contra! h'
  have hm := P.widths.strict.monotone (show P.block y + 1 ≤ P.block x by omega)
  have hx := P.lower x
  have hy := P.upper y
  omega

theorem block_anchor (b : ℕ) : P.block (P.a b) = b :=
  P.block_eq le_rfl (P.widths.strict (Nat.lt_succ_self b))

theorem block_period (x : ℕ) : P.block (x + n) = P.block x + P.k := by
  apply P.block_eq
  · rw [P.period]
    have h := P.lower x
    omega
  · rw [show P.block x + P.k + 1 = P.block x + 1 + P.k by omega, P.period]
    have h := P.upper x
    omega

theorem block_period_mul (x t : ℕ) : P.block (x + n * t) = P.block x + P.k * t := by
  induction t with
  | zero => simp
  | succ t ih => rw [Nat.mul_succ, ← Nat.add_assoc, P.block_period, ih, Nat.mul_succ, Nat.add_assoc]

theorem anchor_period_mul (b t : ℕ) : P.a (b + P.k * t) = P.a b + n * t := by
  induction t with
  | zero => simp
  | succ t ih => rw [Nat.mul_succ, ← Nat.add_assoc, P.period, ih, Nat.mul_succ, Nat.add_assoc]

theorem block_mod (x : ℕ) : P.block (x % n) % P.k = P.block x % P.k := by
  have h := P.block_period_mul (x % n) (x / n)
  rw [Nat.mod_add_div] at h
  rw [h, Nat.add_mul_mod_self_left]

theorem anchor_mod (x : ℕ) : P.a (P.block (x % n)) % n = P.a (P.block x) % n := by
  have h := P.block_period_mul (x % n) (x / n)
  rw [Nat.mod_add_div] at h
  rw [h, P.anchor_period_mul, Nat.add_mul_mod_self_left]

end Profile

/-- A balanced profile exists throughout the nonexceptional range. -/
noncomputable def balancedProfile {D n : ℕ} (hD : 5 ≤ D) (hn : 2 * D < n)
    (hsize : 12 ≤ n) : Profile D n := by
  let k := Classical.choose (BalancedCyclicBlocks.even_block_count hD hn hsize)
  have hk := Classical.choose_spec (BalancedCyclicBlocks.even_block_count hD hn hsize)
  change Even k ∧ 6 ≤ k ∧ 2 * k ≤ n ∧ 2 * n ≤ D * k ∧ D * k ≤ 3 * n at hk
  have hpos : 0 < k := by omega
  have hkn : k ≤ n := by omega
  let a := BalancedCyclicBlocks.start n k
  have lengths (b : ℕ) :
      2 ≤ a (b + 1) - a b ∧ a (b + 1) - a b ≤ D - 2 ∧
        a (b + 2) - a b ≤ D ∧ D ≤ a (b + 3) - a b :=
    BalancedCyclicBlocks.balanced_lengths hpos hD hk.2.2.1 hk.2.2.2.1 hk.2.2.2.2 b
  have strict : StrictMono a := strictMono_nat_of_lt_succ (fun b => by
    have hl := (lengths b).1
    omega)
  have width : Widths D a :=
    ⟨strict, fun b => by have h := lengths b; omega,
      fun b => by have h := lengths b; omega,
      fun b => by have h := lengths b; omega,
      fun b => by have h := lengths b; omega⟩
  have existsBlock (x : ℕ) : ∃ b, a b ≤ x ∧ x < a (b + 1) :=
    (BalancedCyclicBlocks.existsUnique_block hpos hkn x).exists
  exact ⟨k, hk.1, hk.2.1, a, by simp [a, BalancedCyclicBlocks.start],
    width, BalancedCyclicBlocks.start_period hpos,
    fun x => Classical.choose (existsBlock x),
    fun x => (Classical.choose_spec (existsBlock x)).1,
    fun x => (Classical.choose_spec (existsBlock x)).2⟩

variable {D n : ℕ} [NeZero n]

/-- Reduction of a lifted old vertex to an ambient label. -/
def label (n : ℕ) [NeZero n] (x : ℕ) : Fin (n + 1) :=
  (Fin.ofNat n x).castSucc

theorem label_val (x : ℕ) : (label n x).val = x % n := rfl

theorem label_injective_on {p L x y : ℕ} (hn : L < n)
    (hx : x ∈ Finset.Icc p (p + L)) (hy : y ∈ Finset.Icc p (p + L))
    (he : label n x = label n y) : x = y := by
  have hmod : x ≡ y [MOD n] := congrArg Fin.val he
  have hx' := Finset.mem_Icc.mp hx
  have hy' := Finset.mem_Icc.mp hy
  rcases le_total x y with h | h
  · have hd := (Nat.modEq_iff_dvd' h).mp hmod
    rcases hd with ⟨t, ht⟩
    by_cases hz : t = 0
    · simp [hz] at ht
      omega
    · have hp := Nat.mul_le_mul_left n (show 1 ≤ t by omega)
      omega
  · have hd := (Nat.modEq_iff_dvd' h).mp hmod.symm
    rcases hd with ⟨t, ht⟩
    by_cases hz : t = 0
    · simp [hz] at ht
      omega
    · have hp := Nat.mul_le_mul_left n (show 1 ≤ t by omega)
      omega

theorem label_add (p d : ℕ) :
    label n (p + d) = (advance (Fin.ofNat n p) d).castSucc := by
  apply Fin.ext
  change (p + d) % n = (p % n + d % n) % n
  exact Nat.add_mod _ _ _

theorem label_mem_window {p x : ℕ} (hx : x ∈ Finset.Icc p (p + D)) (hn : D < n) :
    label n x ∈ CyclicStackedWindows.window D (Fin.ofNat n p) := by
  have h := Finset.mem_Icc.mp hx
  have hdelta : x - p ≤ D := by omega
  rw [← show p + (x - p) = x by omega, label_add]
  exact CyclicStackedWindows.castSucc_mem_window.mpr (by
    rw [CyclicStackedWindows.rank_advance _ (hdelta.trans_lt hn)]
    exact hdelta)

/-- The chosen block anchor on ambient labels. -/
def fold (P : Profile D n) (v : Fin (n + 1)) : Fin (n + 1) :=
  label n (P.a (P.block v.val))

theorem fold_label (P : Profile D n) (x : ℕ) :
    fold P (label n x) = label n (P.a (P.block x)) := by
  apply Fin.ext
  exact P.anchor_mod x

run_cmd do
  for decl in [``Profile, ``Profile.block_eq, ``Profile.block_mono, ``Profile.block_anchor, ``Profile.block_period, ``Profile.block_period_mul, ``Profile.anchor_period_mul, ``Profile.block_mod, ``Profile.anchor_mod, ``balancedProfile, ``label, ``label_val, ``label_injective_on, ``label_add, ``label_mem_window, ``fold, ``fold_label] do
    let axioms ← Lean.collectAxioms decl
    unless axioms.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError "Unexpected axioms for {decl}: {axioms}"

end D5.S3.Topology.StableCategory.JoinAttachments.CyclicStackedBlockProfile
