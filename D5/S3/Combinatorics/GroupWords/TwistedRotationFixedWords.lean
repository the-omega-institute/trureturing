/- GID: D5/S3/Combinatorics/GroupWords/TwistedRotationFixedWords
   generality: G
   mirror-B: D5/B/S3/Combinatorics/GroupWords/TwistedRotationFixedWords
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Fixed words of the powers of a rotation with a map on each slot, counted by the composite of one turn. -/
import D5.S3.Combinatorics.Graph.Coloring.PermutationRingBrokenEdges
import Mathlib.Data.List.TFAE
import Mathlib.Data.ZMod.Basic
import Mathlib.Dynamics.FixedPoints.Basic

/-!
# Fixed words of a twisted rotation

A cyclic word has one letter in each of `N` slots. The twisted rotation moves every letter to the
next slot and applies a map belonging to that slot. The fixed words of its powers are counted by the
fixed points of the composite of the maps once around the ring.
-/

set_option autoImplicit false

namespace D5.S3.Combinatorics.GroupWords.TwistedRotationFixedWords

open Finset D5.S3.Combinatorics.Graph.Coloring.PermutationRingBrokenEdges

variable {A : Type*} {N : ℕ}

/-- The rotation by one slot of a cyclic word, followed by the map `τ i` in slot `i`. -/
def twistedRotation (τ : ZMod N → A → A) (X : ZMod N → A) : ZMod N → A :=
  fun i => τ i (X (i - 1))

/-- The composite once around the ring. It applies `τ 0` first and `τ (N - 1)` last. -/
def loop (τ : ZMod N → A → A) (a : A) : A :=
  Fin.foldl N (fun x k => τ ((k : ℕ) : ZMod N) x) a

/-- The composite of the `k` maps in consecutive slots of which `i` is the last. -/
private def arc (τ : ZMod N → A → A) : ℕ → ZMod N → A → A
  | 0, _ => id
  | k + 1, i => τ i ∘ arc τ k (i - 1)

private theorem arc_add (τ : ZMod N → A → A) (k l : ℕ) (i : ZMod N) :
    arc τ (k + l) i = arc τ k i ∘ arc τ l (i - k) := by
  induction k generalizing i with
  | zero => simp [arc]
  | succ k ih =>
    rw [Nat.add_right_comm, arc, ih, arc, Function.comp_assoc]
    congr 3
    push_cast
    ring

private theorem iterate_apply (τ : ZMod N → A → A) (m : ℕ) (X : ZMod N → A) (i : ZMod N) :
    (twistedRotation τ)^[m] X i = arc τ m i (X (i - m)) := by
  induction m generalizing i with
  | zero => simp [arc]
  | succ m ih =>
    rw [Function.iterate_succ_apply', twistedRotation, ih, arc, Function.comp_apply]
    congr 3
    push_cast
    ring

/-- A composite of whole turns ending in slot `i` is a power of the composite of one turn. -/
private theorem arc_mul (τ : ZMod N → A → A) (r : ℕ) (i : ZMod N) :
    arc τ (N * r) i = (arc τ N i)^[r] := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Nat.mul_succ, Nat.add_comm, arc_add, ZMod.natCast_self, sub_zero, ih,
      Function.iterate_succ']

private theorem foldl_arc (τ : ZMod N → A → A) (m n : ℕ) (j : ZMod N) (a : A) :
    Fin.foldl n (fun x (k : Fin n) => arc τ m (j + ((k : ℕ) + 1) * m) x) a =
      arc τ (n * m) (j + n * m) a := by
  induction n with
  | zero => simp [arc]
  | succ n ih =>
    have h := arc_add τ m (n * m) (j + ((n + 1 : ℕ) : ZMod N) * m)
    rw [show m + n * m = (n + 1) * m by ring] at h
    rw [Fin.foldl_succ_last, h, Function.comp_apply]
    simp only [Fin.val_castSucc, Fin.val_last, ih]
    push_cast
    congr 2
    ring

private theorem loop_eq_arc (τ : ZMod N → A → A) : loop τ = arc τ N (-1) := by
  funext a
  have h := foldl_arc τ 1 N (-1) a
  simp only [Nat.cast_one, mul_one, ZMod.natCast_self, add_zero] at h
  rw [← h, loop]
  congr 1
  funext x k
  simp [arc]

variable [Fintype A] [DecidableEq A]

/-- Moving the last slot of a composite of whole turns one step forward replaces `b ∘ a` by `a ∘ b`,
so the number of fixed points does not depend on the last slot. -/
private theorem card_fixed_arc (τ : ZMod N → A → A) [NeZero N] (r : ℕ) (i : ZMod N) :
    #{a | arc τ (N * r) i a = a} = #{a | (loop τ)^[r] a = a} := by
  have hstep : ∀ i, #{a | arc τ (N * r) (i + 1) a = a} = #{a | arc τ (N * r) i a = a} := by
    intro i
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · rfl
    obtain ⟨M, hM⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.mul_pos (NeZero.pos N) hr).ne'
    have hcast : ((M : ZMod N) + 1) = 0 := by
      have := congrArg (Nat.cast : ℕ → ZMod N) hM
      simpa using this.symm
    have h1 : arc τ (N * r) (i + 1) = τ (i + 1) ∘ arc τ M i := by
      rw [hM, Nat.succ_eq_add_one, arc, add_sub_cancel_right]
    have h2 : arc τ (N * r) i = arc τ M i ∘ τ (i + 1) := by
      rw [hM, Nat.succ_eq_add_one, arc_add]
      have : i - (M : ZMod N) = i + 1 := by rw [eq_neg_of_add_eq_zero_left hcast]; ring
      simp [arc, this]
    rw [h1, h2]
    refine (Finset.card_nbij (τ (i + 1)) ?_ ?_ ?_).symm
    all_goals
      have h := Function.bijOn_fixedPoints_comp (arc τ M i) (τ (i + 1))
    · intro a ha
      simpa [Function.fixedPoints, Function.IsFixedPt] using
        h.mapsTo (by simpa [Function.fixedPoints, Function.IsFixedPt] using ha)
    · simpa [Function.fixedPoints, Function.IsFixedPt] using h.injOn
    · simpa [Function.fixedPoints, Function.IsFixedPt] using h.surjOn
  have hall : ∀ k : ℕ, #{a | arc τ (N * r) (-1 + k) a = a} = #{a | (loop τ)^[r] a = a} := by
    intro k
    induction k with
    | zero => simp [arc_mul, loop_eq_arc]
    | succ k ih => rw [← ih, ← hstep (-1 + k)]; push_cast; simp only [add_assoc]
  simpa using hall (i + 1).val

/-- The labellings of a ring of length `L` in which every label is the image of the previous one. -/
private theorem card_closed_chain {L : ℕ} [NeZero L] (σ : Fin L → A → A) :
    #{f : Fin L → A | ∀ k, f (k + 1) = σ k (f k)} =
      #{a | Fin.foldl L (fun x k => σ k x) a = a} := by
  have h := card_labellings_broken_exactly σ ∅
  simp only [Finset.notMem_empty, iff_false, not_not, Finset.card_empty, pow_zero, one_mul,
    add_sub_cancel] at h
  exact_mod_cast h

/-- The step `i ↦ i + m` splits the ring into `gcd m N` cycles of length `N / gcd m N`: every slot
is reached from exactly one of the first `gcd m N` slots by fewer than `N / gcd m N` steps. -/
private theorem slot_bijective [NeZero N] (m : ℕ) :
    Function.Bijective fun p : Fin (Nat.gcd m N) × Fin (N / Nat.gcd m N) =>
      ((p.1 : ℕ) : ZMod N) + ((p.2 : ℕ) : ZMod N) * m := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by simp [Nat.mul_div_cancel' (Nat.gcd_dvd_right m N), ZMod.card]⟩
  rintro ⟨j, k⟩ ⟨j', k'⟩ h
  have h' : (j : ℕ) + k * m ≡ j' + k' * m [MOD N] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    simpa using h
  have hz : ∀ c : ℕ, c * m ≡ 0 [MOD Nat.gcd m N] := fun c =>
    (Nat.modEq_zero_iff_dvd).2 ((Nat.gcd_dvd_left m N).mul_left c)
  have hj : j = j' := by
    have h1 := h'.of_dvd (Nat.gcd_dvd_right m N)
    have h2 := (((Nat.ModEq.refl (j : ℕ)).add (hz k)).symm.trans h1).trans
      ((Nat.ModEq.refl (j' : ℕ)).add (hz k'))
    exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt h2 j.2 j'.2)
  subst hj
  have h3 := Nat.ModEq.cancel_right_div_gcd (NeZero.pos N) (Nat.ModEq.add_left_cancel' _ h')
  rw [Nat.gcd_comm N m] at h3
  exact Prod.ext rfl (Fin.ext (Nat.ModEq.eq_of_lt_of_lt h3 k.2 k'.2))

private theorem card_fixed_iterate [NeZero N] (τ : ZMod N → A → A) (m : ℕ) :
    #{X | (twistedRotation τ)^[m] X = X} =
      #{a | (loop τ)^[m / Nat.gcd m N] a = a} ^ Nat.gcd m N := by
  have hbij := slot_bijective (N := N) m
  have hgN := Nat.gcd_dvd_right m N
  have hgm := Nat.gcd_dvd_left m N
  have hg : 0 < Nat.gcd m N := Nat.gcd_pos_of_pos_right m (NeZero.pos N)
  generalize Nat.gcd m N = g at *
  obtain ⟨m', rfl⟩ := hgm
  have hL : NeZero (N / g) := ⟨(Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) hgN) hg).ne'⟩
  have hLm : N / g * (g * m') = N * m' := by rw [← mul_assoc, Nat.div_mul_cancel hgN]
  rw [Nat.mul_div_cancel_left _ hg]
  generalize N / g = L at *
  generalize hm : g * m' = m at *
  have hzero : (L : ZMod N) * m = 0 := by
    have := congrArg (Nat.cast : ℕ → ZMod N) hLm
    simpa using this
  have hsucc : ∀ k : Fin L, (((k + 1 : Fin L) : ℕ) : ZMod N) * m = ((k : ℕ) + 1) * m := by
    intro k
    have h1 : ((k + 1 : Fin L) : ℕ) = ((k : ℕ) + 1) % L := by
      rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]
    have h2 := congrArg (Nat.cast : ℕ → ZMod N) (Nat.mod_add_div ((k : ℕ) + 1) L)
    push_cast at h2
    rw [h1, ← h2, add_mul, mul_right_comm, hzero, zero_mul, add_zero]
  let e := Equiv.ofBijective _ hbij
  have he : ∀ j k, e (j, k) = ((j : ℕ) : ZMod N) + ((k : ℕ) : ZMod N) * m := fun _ _ => rfl
  let Φ : (ZMod N → A) ≃ (Fin g → Fin L → A) :=
    (Equiv.arrowCongr e.symm (Equiv.refl A)).trans (Equiv.curry _ _ _)
  have hΦ : ∀ X j k, Φ X j k = X (e (j, k)) := fun _ _ _ => rfl
  let S : Fin g → Finset (Fin L → A) := fun j =>
    {f | ∀ k, f (k + 1) = arc τ m (((j : ℕ) : ZMod N) + ((k : ℕ) + 1) * m) (f k)}
  have hfix : ∀ X, X ∈ ({X | (twistedRotation τ)^[m] X = X} : Finset (ZMod N → A)) ↔
      Φ X ∈ Fintype.piFinset S := by
    intro X
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, S, hΦ, he,
      hsucc, funext_iff, iterate_apply]
    constructor
    · intro h j k
      rw [← h]
      congr 2
      ring
    · intro h i
      obtain ⟨⟨j, k⟩, rfl⟩ := e.surjective i
      obtain ⟨k, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, (sub_add_cancel k 1).symm⟩
      rw [he, hsucc, h]
      congr 2
      ring
  rw [Finset.card_equiv Φ hfix, Fintype.card_piFinset]
  have hS : ∀ j, #(S j) = #{a | (loop τ)^[m'] a = a} := by
    intro j
    rw [card_closed_chain, ← card_fixed_arc τ m' ((j : ℕ) + (L : ZMod N) * m)]
    simp only [foldl_arc, hLm]
  simp [hS]

/-- Let `T = twistedRotation τ` for arbitrary maps `τ i` of a finite set `A` to itself, on words with
`N ≥ 1` slots, and let `h = loop τ` be the composite once around the ring. With `g = gcd m N`, the
power `T ^ m` has `|Fix h ^ (m / g)| ^ g` fixed words, and the plain rotation has `|A| ^ g`. The two
have equally many fixed words for every power, equivalently for the first power, exactly when `h` is
the identity. -/
theorem card_fixed_twistedRotation [NeZero N] (τ : ZMod N → A → A) :
    (∀ m : ℕ, #{X | (twistedRotation τ)^[m] X = X} =
      #{a | (loop τ)^[m / Nat.gcd m N] a = a} ^ Nat.gcd m N) ∧
    (∀ m : ℕ, #{X | (twistedRotation fun (_ : ZMod N) (a : A) => a)^[m] X = X} =
      Fintype.card A ^ Nat.gcd m N) ∧
    [∀ m : ℕ, #{X | (twistedRotation τ)^[m] X = X} =
        #{X | (twistedRotation fun (_ : ZMod N) (a : A) => a)^[m] X = X},
      #{X | twistedRotation τ X = X} =
        #{X | twistedRotation (fun (_ : ZMod N) (a : A) => a) X = X},
      loop τ = id].TFAE := by
  have hplain : ∀ m : ℕ, #{X | (twistedRotation fun (_ : ZMod N) (a : A) => a)^[m] X = X} =
      Fintype.card A ^ Nat.gcd m N := by
    intro m
    have hid : loop (fun (_ : ZMod N) (a : A) => a) = id := by
      rw [loop_eq_arc]
      have : ∀ k i, arc (fun (_ : ZMod N) (a : A) => a) k i = id := by
        intro k
        induction k with
        | zero => exact fun _ => rfl
        | succ k ih => intro i; rw [arc, ih]; rfl
      exact this _ _
    simp [card_fixed_iterate, hid]
  refine ⟨card_fixed_iterate τ, hplain, ?_⟩
  tfae_have 1 → 2 := fun h => by simpa using h 1
  tfae_have 2 → 3 := fun h => by
    have h1 := card_fixed_iterate τ 1
    have h2 := hplain 1
    simp only [Function.iterate_one, Nat.gcd_one_left, Nat.div_one, pow_one] at h1 h2
    rw [h1, h2, ← Finset.card_univ, Finset.card_filter_eq_iff] at h
    exact funext fun a => h a (Finset.mem_univ a)
  tfae_have 3 → 1 := fun h m => by simp [card_fixed_iterate τ m, hplain m, h]
  tfae_finish

end D5.S3.Combinatorics.GroupWords.TwistedRotationFixedWords
