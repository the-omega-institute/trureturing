/- GID: D5/S1/Words/ShufflePermutationCover
   generality: G
   mirror-B: D5/B/S1/Words/ShufflePermutationCover
   mirror-E: none(waiver:unbounded-combinatorial-proof)
   anchors: []
   utility: none
   digest: Eight-letter words refute the linear bound for shuffle permutation covers. -/

/-
admission_basis: escape-witness
Direct frozen dependencies: none.
result: proof_shape: content.
escape_witness: upper and lower give incompatible cardinality bounds for a linear cover.
The upper bound injects a covered set into permutation, positions, half-word and direction data.
The lower bound injects the square of a large parity class into the even-word set.
append_even supplies the parity criterion used in lower. Both bounds are used in result.
-/

import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S1.Words.ShufflePermutationCover

/-- Both parts have length n; their increasing enumerations preserve the order of the word. -/
def Similar {k n : ℕ} (w : Fin (n+n) → Fin k) (g : Equiv.Perm (Fin n)) : Prop :=
  ∃ s : Finset (Fin (n+n)), ∃ hs : s.card = n, ∃ ht : sᶜ.card = n,
    (∀ i, w (s.orderEmbOfFin hs i) = w (sᶜ.orderEmbOfFin ht (g i))) ∨
    (∀ i, w (sᶜ.orderEmbOfFin ht i) = w (s.orderEmbOfFin hs (g i)))

/-- Conjecture 3 of Grytczuk, Pawlik and Pleszczyński (arXiv:2308.13882v2).
Natural constants suffice because every real upper-bound constant has a natural upper bound. -/
def claim : Prop :=
  ∀ k : ℕ, ∃ C : ℕ, ∀ n : ℕ, 0 < n →
    ∃ X : Finset (Equiv.Perm (Fin n)), X.card ≤ C*n ∧
      ∀ w : Fin (n+n) → Fin k, (∀ a, Even ((List.ofFn w).count a)) →
        ∃ g ∈ X, Similar w g

private def parity {n : ℕ} (w : Fin n → Fin 8) : Fin 8 → Fin 2 :=
  fun a => ⟨(List.ofFn w).count a % 2, Nat.mod_lt _ (by decide)⟩

private theorem append_even {n : ℕ} {u v : Fin n → Fin 8}
    (h : parity u = parity v) : ∀ a, Even ((List.ofFn (Fin.append u v)).count a) := by
  intro a
  have eq := congrArg (fun p : Fin 8 → Fin 2 => (p a).val) h
  change (List.ofFn u).count a % 2 = (List.ofFn v).count a % 2 at eq
  rw [List.ofFn_fin_append, List.count_append, Nat.even_iff]
  omega

/-- A large parity class of half-words gives many even words by concatenation. -/
private theorem lower (m : ℕ) :
    ∃ E : Finset (Fin ((m+3)+(m+3)) → Fin 8),
      8^m * 8^m ≤ E.card ∧ ∀ w ∈ E, ∀ a, Even ((List.ofFn w).count a) := by
  classical
  have bound : Fintype.card (Fin 8 → Fin 2) * 8^m ≤
      Fintype.card (Fin (m+3) → Fin 8) := by
    simp only [Fintype.card_fun, Fintype.card_fin, pow_add]
    norm_num
    omega
  obtain ⟨p, hp⟩ := Fintype.exists_le_card_fiber_of_mul_le_card
    (f := @parity (m+3)) bound
  let S : Finset (Fin (m+3) → Fin 8) := Finset.univ.filter (fun w => parity w = p)
  have hS : 8^m ≤ S.card := hp
  let f : (Fin (m+3) → Fin 8) × (Fin (m+3) → Fin 8) → Fin ((m+3)+(m+3)) → Fin 8 :=
    fun uv => Fin.append uv.1 uv.2
  have inj : Function.Injective f := by
    intro uv xy h
    apply Prod.ext
    · funext i
      simpa [f] using congrFun h (Fin.castAdd (m+3) i)
    · funext i
      simpa only [f, Fin.append_right] using congrFun h (Fin.natAdd (m+3) i)
  refine ⟨(S ×ˢ S).map ⟨f, inj⟩, ?_, ?_⟩
  · rw [Finset.card_map, Finset.card_product]
    exact Nat.mul_le_mul hS hS
  · intro w hw
    obtain ⟨⟨u,v⟩, huv, rfl⟩ := Finset.mem_map.mp hw
    obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
    exact append_even ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)

/-- A covering permutation, a position set, a half-word and a direction
uniquely determine a covered word. -/
private theorem upper {n : ℕ} (X : Finset (Equiv.Perm (Fin n)))
    (E : Finset (Fin (n+n) → Fin 8))
    (hcover : ∀ w ∈ E, ∃ g ∈ X, Similar w g) :
    E.card ≤ X.card * (2^(n+n) * (8^n * 2)) := by
  classical
  have witnesses : ∀ w : E, ∃ g : X, ∃ s : Finset (Fin (n+n)),
      ∃ hs : s.card = n, ∃ ht : sᶜ.card = n,
      ∃ b : Bool,
        if b then
          ∀ i, w.val (s.orderEmbOfFin hs i) = w.val (sᶜ.orderEmbOfFin ht (g.val i))
        else
          ∀ i, w.val (sᶜ.orderEmbOfFin ht i) = w.val (s.orderEmbOfFin hs (g.val i)) := by
    intro w
    obtain ⟨g,hg,s,hs,ht,hm⟩ := hcover w.val w.property
    rcases hm with hm | hm
    · exact ⟨⟨g,hg⟩,s,hs,ht,true,hm⟩
    · exact ⟨⟨g,hg⟩,s,hs,ht,false,hm⟩
  choose g s hs ht b hm using witnesses
  let encode : E → X × Finset (Fin (n+n)) × (Fin n → Fin 8) × Bool :=
    fun w => (g w, s w, fun i => w.val ((s w).orderEmbOfFin (hs w) i), b w)
  have inj : Function.Injective encode := by
    intro u v h
    have hg : g u = g v := congrArg Prod.fst h
    have hS : s u = s v := congrArg (fun z => z.2.1) h
    have hb : b u = b v := congrArg (fun z => z.2.2.2) h
    have hl : ∀ i, u.val ((s u).orderEmbOfFin (hs u) i) =
        v.val ((s v).orderEmbOfFin (hs v) i) :=
      congrFun (congrArg (fun z => z.2.2.1) h)
    have hl' : ∀ i, u.val ((s v).orderEmbOfFin (hs v) i) =
        v.val ((s v).orderEmbOfFin (hs v) i) := by
      intro i
      simpa only [hS] using hl i
    have hu := hm u
    have hv := hm v
    simp only [hb, hg, hS] at hu
    have hr : ∀ i, u.val ((s v)ᶜ.orderEmbOfFin (ht v) i) =
        v.val ((s v)ᶜ.orderEmbOfFin (ht v) i) := by
      intro i
      cases hdir : b v with
      | false =>
        simp only [hdir, Bool.false_eq_true, ↓reduceIte] at hu hv
        exact (hu i).trans ((hl' _).trans (hv i).symm)
      | true =>
        simp only [hdir, ↓reduceIte] at hu hv
        let j := (g v).val.symm i
        have hj : (g v).val j = i := Equiv.apply_symm_apply _ _
        rw [← hj]
        exact (hu j).symm.trans ((hl' j).trans (hv j))
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ s v
    · obtain ⟨j,hj⟩ : i ∈ Set.range ((s v).orderEmbOfFin (hs v)) := by
        rw [Finset.range_orderEmbOfFin]
        exact hi
      rw [← hj]
      exact hl' j
    · obtain ⟨j,hj⟩ : i ∈ Set.range ((s v)ᶜ.orderEmbOfFin (ht v)) := by
        rw [Finset.range_orderEmbOfFin]
        simpa using hi
      rw [← hj]
      exact hr j
  simpa [Fintype.card_prod, Fintype.card_finset, Fintype.card_fun] using
    Fintype.card_le_of_injective encode inj

/-- Eight letters already force exponentially many covering permutations. -/
theorem result : ¬ claim := by
  intro h
  obtain ⟨C,hC⟩ := h 8
  let t := 65536*C + 4
  let m := 2*t
  obtain ⟨X,hX,hcover⟩ := hC (m+3) (by omega)
  obtain ⟨E,hE,heven⟩ := lower m
  have hbound := upper X E (fun w hw => hcover w (heven w hw))
  have hc : 8^m * 8^m ≤ (C*(m+3)) * (2^((m+3)+(m+3)) * (8^(m+3) * 2)) :=
    hE.trans (hbound.trans (Nat.mul_le_mul_right _ hX))
  have hcalc : 2^m * 32^m ≤ (65536*C*(m+3)) * 32^m := by
    calc
      2^m * 32^m = 8^m * 8^m := by rw [← mul_pow, ← mul_pow]; norm_num
      _ ≤ (C*(m+3)) * (2^((m+3)+(m+3)) * (8^(m+3) * 2)) := hc
      _ = (65536*C*(m+3)) * 32^m := by
        rw [pow_add, ← mul_pow, pow_add, pow_add]
        norm_num
        calc
          _ = (65536*C*(m+3)) * (4^m * 8^m) := by ring
          _ = _ := by rw [← mul_pow]; norm_num
  have hlinear : 2^m ≤ 65536*C*(m+3) :=
    Nat.le_of_mul_le_mul_right hcalc (by positivity)
  have hquad := Nat.two_mul_sq_add_one_le_two_pow_two_mul t
  change 2*t^2+1 ≤ 2^m at hquad
  have hbad : 2*t^2+1 ≤ 65536*C*(2*t+3) := hquad.trans hlinear
  dsimp [t] at hbad
  nlinarith

end D5.S1.Words.ShufflePermutationCover
