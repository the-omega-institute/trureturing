/- GID: D5/S3/Combinatorics/SpectralGraph/Blattner/BlattnerOrderedWords
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/Blattner/BlattnerOrderedWords
   mirror-E: none(waiver:consumed-proof)
   anchors: []
   utility: none
   digest: Ordered Words for dyadic signed-path continuants. -/

import D5.S3.Combinatorics.SpectralGraph.Blattner.BlattnerContinuants
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Data.ZMod.Basic

section

namespace BlattnerFoldCount

open Polynomial BlattnerContinuants

abbrev Word (n : ℕ) := Fin n → Bool

/-- The number of edges in a dyadic-minus-one path at level `k + 1`. -/
def edges : ℕ → ℕ
  | 0 => 0
  | k + 1 => 2 * edges k + 2

theorem edges_add_two (k : ℕ) : edges k + 2 = 2 ^ (k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [pow_succ, ← ih, edges]
      omega

def sign (b : Bool) : ℤ := if b then 1 else -1

@[simp] theorem sign_not (b : Bool) : sign (!b) = -sign b := by
  cases b <;> decide

theorem sign_injective : Function.Injective sign := by
  intro a b h
  cases a <;> cases b <;> first | rfl | contradiction

def edgeSign {n : ℕ} (w : Word n) (i : ℕ) : ℤ :=
  if hi : i < n then sign (w ⟨i, hi⟩) else 1

noncomputable def matching {n : ℕ} (w : Word n) : ℤ[X] :=
  signed (edgeSign w) 0 (n + 1)

/-- `anti = false` is the ordinary fold. `anti = true` is the fold in (17). -/
def fold {n : ℕ} (anti : Bool) (w : Word n) (b : Bool) : Word (2*n+2) :=
  fun i =>
    if h : i.val < n then w ⟨i, h⟩
    else if h₀ : i.val = n then b
    else if h₁ : i.val = n + 1 then (if anti then b else !b)
    else
      let reflected := w ⟨2*n+1-i.val, by omega⟩
      if anti then !reflected else reflected

def leftWord {n : ℕ} (w : Word (2*n+2)) : Word n :=
  fun i => w ⟨i.val, by omega⟩

def connector {n : ℕ} (w : Word (2*n+2)) : Bool :=
  w ⟨n, by omega⟩

@[simp] theorem prefix_fold {n : ℕ} (anti : Bool) (w : Word n) (b : Bool) :
    leftWord (fold anti w b) = w := by
  funext i
  simp [leftWord, fold, i.isLt]

@[simp] theorem connector_fold {n : ℕ} (anti : Bool) (w : Word n) (b : Bool) :
    connector (fold anti w b) = b := by
  simp [connector, fold]

theorem fold_injective {n : ℕ} {anti b c : Bool} {u v : Word n}
    (h : fold anti u b = fold anti v c) : b = c ∧ u = v :=
  ⟨by simpa using congrArg connector h, by simpa using congrArg leftWord h⟩

/-- The paper's `F_(k+1)`, obtained by `k` ordinary folds of the empty word. -/
def nilpotentFamily : (k : ℕ) → Set (Word (edges k))
  | 0 => Set.univ
  | k+1 => {w | ∃ b : Bool, ∃ u ∈ nilpotentFamily k, fold false u b = w}

/-- The degree-one family in Proposition 5.2 at level `k + 2`. -/
def antiFoldFamily (k : ℕ) (b : Bool) : Set (Word (edges (k+1))) :=
  {w | ∃ u ∈ nilpotentFamily k, fold true u b = w}

/-- The zero-residue quadratic fold family for `K = k + 3`. -/
def quadraticFamily (k : ℕ) (b : Bool) : Set (Word (edges (k+2))) :=
  {w | ∃ a : Bool, ∃ u ∈ antiFoldFamily k b, fold false u a = w}

private noncomputable def foldEquiv {n : ℕ} (anti : Bool) (S : Set (Word n)) :
    (Bool × S) ≃ {w : Word (2*n+2) // ∃ b : Bool, ∃ u ∈ S, fold anti u b = w} :=
  Equiv.ofBijective (fun p => ⟨fold anti p.2.1 p.1, p.1, p.2.1, p.2.2, rfl⟩)
    ⟨fun p q h => by
        have e := fold_injective (congrArg Subtype.val h)
        exact Prod.ext e.1 (Subtype.ext e.2),
      fun ⟨w, b, u, hu, hw⟩ => ⟨(b, ⟨u, hu⟩), Subtype.ext hw⟩⟩

private noncomputable def fixedFoldEquiv {n : ℕ} (anti b : Bool) (S : Set (Word n)) :
    S ≃ {w : Word (2*n+2) // ∃ u ∈ S, fold anti u b = w} :=
  Equiv.ofBijective (fun u => ⟨fold anti u.1 b, u.1, u.2, rfl⟩)
    ⟨fun u v h => by
        apply Subtype.ext
        exact (fold_injective (congrArg Subtype.val h)).2,
      fun ⟨w, u, hu, hw⟩ => ⟨⟨u, hu⟩, Subtype.ext hw⟩⟩

theorem card_nilpotentFamily (k : ℕ) : Nat.card (nilpotentFamily k) = 2^k := by
  induction k with
  | zero =>
      have : Unique (nilpotentFamily 0) :=
        ⟨⟨⟨Fin.elim0, trivial⟩⟩, fun w => Subtype.ext (funext fun i => i.elim0)⟩
      exact Nat.card_unique
  | succ k ih =>
      have e := Nat.card_congr (foldEquiv false (nilpotentFamily k))
      change _ = Nat.card (nilpotentFamily (k+1)) at e
      rw [← e, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, ih, pow_succ, Nat.mul_comm]

theorem card_quadraticFamily_all (k : ℕ) :
    Nat.card {w // ∃ b, w ∈ quadraticFamily k b} = 2^(k+2) := by
  let e : (Bool × Bool × nilpotentFamily k) ≃ {w // ∃ b, w ∈ quadraticFamily k b} :=
    Equiv.ofBijective
      (fun ⟨b, a, u⟩ => ⟨fold false (fold true u.1 b) a, b, a, _, ⟨u.1, u.2, rfl⟩, rfl⟩)
      ⟨fun ⟨b,a,u⟩ ⟨b',a',u'⟩ h => by
          have h₁ := fold_injective (congrArg Subtype.val h)
          have h₂ := fold_injective h₁.2
          exact Prod.ext h₂.1 (Prod.ext h₁.1 (Subtype.ext h₂.2)),
        fun ⟨w,b,a,v,⟨u,hu,hv⟩,hw⟩ => by subst v; exact ⟨(b,a,⟨u,hu⟩), Subtype.ext hw⟩⟩
  rw [← Nat.card_congr e, Nat.card_prod, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool,
    card_nilpotentFamily, show k+2 = 2+k by omega, pow_add]
  omega


end BlattnerFoldCount

end

section

namespace BlattnerFoldCount

open Polynomial BlattnerContinuants

private theorem signed_congr' {R : Type*} [CommRing R] {s t : ℕ → R} {a b n : ℕ}
    (h : ∀ i, i + 1 < n → s (a+i) = t (b+i)) : signed s a n = signed t b n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [signed, D5.S3.Combinatorics.NarayanaStrip.CiglerStripProductAlgebra.cont]
  | one => simp
  | more n ih₀ ih₁ =>
      rw [signed_step, signed_step, h n (by omega),
        ih₀ (fun i hi => h i (by omega)), ih₁ (fun i hi => h i (by omega))]

private theorem fold_left_sign {n : ℕ} (anti : Bool) (u : Word n) (b : Bool)
    {i : ℕ} (hi : i < n) :
    edgeSign (fold anti u b) i = edgeSign u i := by
  simp [edgeSign, fold, hi, show i < 2*n+2 by omega]

private theorem signed_fold_left {n : ℕ} (anti : Bool) (u : Word n) (b : Bool)
    {a m : ℕ} (hm : a + m ≤ n + 1) :
    signed (edgeSign (fold anti u b)) a m = signed (edgeSign u) a m := by
  apply signed_congr'
  intro i hi
  have h : a+i < n := by omega
  exact fold_left_sign anti u b h

private theorem fold_right_sign {n : ℕ} (anti : Bool) (u : Word n) (b : Bool)
    {i : ℕ} (hi : i < n) :
    edgeSign (fold anti u b) (n+2+(n-1-i)) =
      if anti then -edgeSign u i else edgeSign u i := by
  have hr : n+2+(n-1-i) < 2*n+2 := by omega
  have hsub : 2*n+1-(n+2+(n-1-i)) = i := by omega
  cases anti <;>
    simp [edgeSign, fold, hi, hr, hsub, show ¬n+2+(n-1-i)<n by omega,
      show n+2+(n-1-i) ≠ n by omega, show n+2+(n-1-i) ≠ n+1 by omega]

private theorem fold_center_left {n : ℕ} (anti : Bool) (u : Word n) (b : Bool) :
    edgeSign (fold anti u b) n = sign b := by
  simp [edgeSign, fold, show n < 2*n+2 by omega]

private theorem fold_center_right {n : ℕ} (anti : Bool) (u : Word n) (b : Bool) :
    edgeSign (fold anti u b) (n+1) = if anti then sign b else -sign b := by
  cases anti <;>
    simp [edgeSign, fold, show n+1 < 2*n+2 by omega]

theorem matching_fold {n : ℕ} (u : Word n) (b : Bool) :
    matching (fold false u b) = matching u ^ 2 := by
  unfold matching
  rw [show 2*n+2+1 = n+2+(n+1) by omega, signed_fold_square]
  · rw [signed_fold_left false u b (by omega)]
  · intro i hi
    simpa only [Nat.zero_add, fold_left_sign false u b hi, Bool.false_eq_true, ite_false]
      using (fold_right_sign false u b hi).symm
  · simp [fold_center_left, fold_center_right]

theorem matching_nilpotentFamily (k : ℕ) {u : Word (edges k)} (hu : u ∈ nilpotentFamily k) :
    matching u = 1 := by
  induction k with
  | zero => exact signed_one _ _
  | succ k ih =>
      obtain ⟨b, v, hv, rfl⟩ := hu
      change @matching (2*edges k+2) (fold false v b) = 1
      rw [matching_fold, ih hv, one_pow]

/-- The continuant identity for the two one-vertex deletions. -/
private theorem deletion_identity (s : ℕ → ℤ) (a n : ℕ) :
    ∃ c : ℤ, signed s a (n+1) * signed s (a+1) (n+1) -
        signed s a (n+2) * signed s (a+1) n = C c * X^(n+1) := by
  induction n with
  | zero =>
      refine ⟨-s a, ?_⟩
      simp [signed_step, show signed s a 0 = 1 from rfl,
        show signed s (a+1) 0 = 1 from rfl]
  | succ n ih =>
      obtain ⟨c, hc⟩ := ih
      have e₁ := signed_step s a (n+1)
      have e₂ := signed_step s (a+1) n
      rw [show a+1+n = a+(n+1) by omega] at e₂
      refine ⟨-(s (a+(n+1)) * c), ?_⟩
      rw [e₁, e₂, pow_succ, map_neg, map_mul]
      calc
        _ = -(C (s (a+(n+1))) * X) *
            (signed s a (n+1) * signed s (a+1) (n+1) -
              signed s a (n+2) * signed s (a+1) n) := by ring
        _ = _ := by rw [hc]; ring

private theorem trim_fold {n : ℕ} (u : Word n) (b : Bool) (hu : matching u = 1) :
    ∃ c : ℤ, signed (edgeSign (fold false u b)) 0 (2*n+2) =
      signed (edgeSign u) 1 n + C c * X^(n+1) := by
  cases n with
  | zero =>
      refine ⟨sign b, ?_⟩
      simp [signed_step, fold_center_left,
        show signed (edgeSign (fold false u b)) 0 0 = 1 from rfl,
        show signed (edgeSign u) 1 0 = 1 from rfl]
  | succ n =>
      let s := edgeSign (fold false u b)
      let t := edgeSign u
      change ∃ c, signed s 0 (2*(n+1)+2) = signed t 1 (n+1) + C c * X^(n+1+1)
      have htrim : signed s (n+3) (n+1) = signed t 1 (n+1) := by
        apply signed_reverse
        intro i hi
        have h := fold_right_sign false u b (i := n-i) (by omega)
        simp only [Bool.false_eq_true, ite_false] at h
        rw [show n+1+2+(n+1-1-(n-i)) = n+3+i by omega] at h
        rw [show 1+(n+1-2-i) = n-i by omega]
        exact h
      have hinner : signed s (n+4) n = signed t 1 n := by
        apply signed_reverse
        intro i hi
        have h := fold_right_sign false u b (i := n-1-i) (by omega)
        simp only [Bool.false_eq_true, ite_false] at h
        rw [show n+1+2+(n+1-1-(n-1-i)) = n+4+i by omega] at h
        rw [show 1+(n-2-i) = n-1-i by omega]
        exact h
      obtain ⟨c, hc⟩ := deletion_identity t 0 n
      refine ⟨sign b * c, ?_⟩
      have hu' : signed t 0 (n+2) = 1 := hu
      have hleft : signed s 0 (n+2) = 1 :=
        (signed_fold_left false u b (by omega)).trans hu'
      have h := interval_center (fun _ : ℕ => (1 : ℤ[X]))
        (fun i => C (s i) * X) 0 (n+1) n
      simp only [← signed_eq_interval, one_mul, Nat.zero_add] at h
      rw [show (n+1)+2+(n+1) = 2*(n+1)+2 by omega] at h
      rw [show n+1+2 = n+3 by omega, show n+1+3 = n+4 by omega] at h
      have h₀ : s (n+1) = sign b := fold_center_left false u b
      have h₁ : s (n+1+1) = -sign b := fold_center_right false u b
      have hshort : signed s 0 (n+1) = signed t 0 (n+1) :=
        signed_fold_left false u b (by omega)
      rw [h, htrim, hinner, hleft, hshort, h₀, h₁, map_neg]
      calc
        _ = signed t 1 (n+1) + C (sign b) * X *
            (signed t 0 (n+1) * signed t 1 (n+1) -
              signed t 0 (n+2) * signed t 1 n) := by
          rw [hu']
          ring
        _ = _ := by rw [hc, map_mul, pow_succ]; ring

private theorem trim_first_fold {n : ℕ} (u : Word n) (b : Bool) :
    signed (edgeSign (fold false u b)) 1 (2*n+2) =
      signed (edgeSign (fold false u (!b))) 0 (2*n+2) := by
  apply signed_reverse
  intro i hi
  simp only [Nat.zero_add]
  have hsum : 1+i + (2*n-i) = 2*n+1 := by omega
  rw [show 2*n+2-2-i = 2*n-i by omega]
  by_cases hl : 1+i < n
  · rw [fold_left_sign false u b hl,
      show 2*n-i = n+2+(n-1-(1+i)) by omega, fold_right_sign false u (!b) hl]
    simp
  by_cases hm : 1+i = n
  · rw [hm, show 2*n-i = n+1 by omega, fold_center_left, fold_center_right]
    simp
  by_cases hm' : 1+i = n+1
  · rw [hm', show 2*n-i = n by omega, fold_center_right, fold_center_left]
    simp
  have hr : 2*n-i < n := by omega
  rw [fold_left_sign false u (!b) hr,
    show 1+i = n+2+(n-1-(2*n-i)) by omega, fold_right_sign false u b hr]
  simp

private theorem trim_nilpotentFamily (k : ℕ) {u : Word (edges k)}
    (hu : u ∈ nilpotentFamily k) :
    ∀ a : ℕ, a ≤ 1 →
      signed (edgeSign u) a (edges k) + (signed (edgeSign u) a (edges k)).comp (-X) = 2 := by
  induction k with
  | zero => intro a ha; norm_num [edges, signed, D5.S3.Combinatorics.NarayanaStrip.CiglerStripProductAlgebra.cont]
  | succ k ih =>
      obtain ⟨b, v, hv, rfl⟩ := hu
      have addOdd (bst : Bool) :
          let Q := signed (edgeSign (fold false v bst)) 0 (2*edges k+2)
          Q + Q.comp (-X) = 2 := by
        dsimp only
        obtain ⟨c, hc⟩ := trim_fold v bst (matching_nilpotentFamily k hv)
        have hd : ∃ m, edges k = 2*m := by
          cases k with
          | zero => exact ⟨0, rfl⟩
          | succ j => exact ⟨edges j+1, by rw [edges]; omega⟩
        obtain ⟨m, hm⟩ := hd
        rw [hc, add_comp, mul_comp, pow_comp, X_comp, C_comp]
        have oddPow : (-X : ℤ[X]) ^ (edges k+1) = -(X^(edges k+1)) := by
          rw [hm, pow_succ, pow_succ, pow_mul, pow_mul, neg_sq]
          ring
        rw [oddPow, ← ih hv 1 le_rfl]
        ring
      intro a ha
      change signed (edgeSign (fold false v b)) a (2*edges k+2) +
        (signed (edgeSign (fold false v b)) a (2*edges k+2)).comp (-X) = 2
      have h : a = 0 ∨ a = 1 := by omega
      rcases h with rfl | rfl
      · exact addOdd b
      · rw [trim_first_fold v b]
        exact addOdd (!b)

theorem matching_antiFoldFamily (k : ℕ) (b : Bool)
    {w : Word (edges (k+1))} (hw : w ∈ antiFoldFamily k b) :
    matching w = 1 + C (2 * sign b) * X := by
  obtain ⟨u, hu, rfl⟩ := hw
  have hp := matching_nilpotentFamily k hu
  have ht := trim_nilpotentFamily k hu 0 (by omega)
  unfold matching at hp ⊢
  change signed (edgeSign (fold true u b)) 0 (2*edges k+2+1) = _
  rw [show 2*edges k+2+1 = edges k+2+(edges k+1) by omega,
    signed_antifold]
  · simp only [Nat.zero_add]
    rw [signed_fold_left true u b (by omega), signed_fold_left true u b (by omega),
      fold_center_left, hp, one_comp]
    simp only [mul_one, one_mul, ht, map_mul, C_ofNat]
    ring
  · intro i hi
    simpa [fold_left_sign true u b hi] using (fold_right_sign true u b hi).symm
  · simp [fold_center_left, fold_center_right]

theorem matching_quadraticFamily (k : ℕ) (b : Bool)
    {w : Word (edges (k+2))} (hw : w ∈ quadraticFamily k b) :
    matching w = (1 + C (2 * sign b) * X)^2 := by
  obtain ⟨a, u, hu, rfl⟩ := hw
  change @matching (2*edges (k+1)+2) (fold false u a) = _
  rw [matching_fold, matching_antiFoldFamily k b hu]


end BlattnerFoldCount

end

section

namespace BlattnerFoldCount

open Polynomial

/-- Equation (18) has zero left hand side precisely when this reduction is 1. -/
def ZeroResidue {n : ℕ} (w : Word n) : Prop :=
  (matching w).map (Int.castRingHom (ZMod 4)) = 1

def HasOuterFold (k : ℕ) (w : Word (edges (k+2))) : Prop :=
  ∃ a : Bool, ∃ u : Word (edges (k+1)), fold false u a = w

private theorem square_degree (b : Bool) : ((1 + C (2 * sign b) * X)^2).natDegree = 2 := by
  have hb : 2 * sign b ≠ 0 := by cases b <;> norm_num [sign]
  rw [natDegree_pow, add_comm (1 : ℤ[X]), natDegree_add_one, natDegree_C_mul_X _ hb]

theorem zeroResidue_of_mem_quadraticFamily (k : ℕ) (b : Bool) {w : Word (edges (k+2))}
    (hw : w ∈ quadraticFamily k b) : ZeroResidue w := by
  unfold ZeroResidue
  rw [matching_quadraticFamily k b hw]
  have e : (1 + C (2 * sign b) * X)^2 =
      (1 : ℤ[X]) + C (4 * sign b) * X + C (4 * sign b ^ 2) * X^2 := by
    simp only [map_mul, map_pow, C_ofNat]
    ring
  rw [e]
  have h4 : (4 : (ZMod 4)[X]) = 0 := by
    rw [← C_ofNat, show (4 : ZMod 4) = 0 by decide, map_zero]
  simp [Int.cast_mul, h4]

/-- The necessity direction of Proposition 5.2 is the classification input
for a half path of level `k + 2`. -/
def DegreeOneClassification (k : ℕ) : Prop :=
  ∀ u : Word (edges (k+1)), (matching u).natDegree = 1 → ∃ b, u ∈ antiFoldFamily k b

theorem outerFold_degree_two_iff (k : ℕ) (h52 : DegreeOneClassification k)
    (w : Word (edges (k+2))) :
    (HasOuterFold k w ∧ (matching w).natDegree = 2) ↔ ∃ b, w ∈ quadraticFamily k b := by
  constructor
  · rintro ⟨⟨a, u, rfl⟩, h⟩
    change (@matching (2*edges (k+1)+2) (fold false u a)).natDegree = 2 at h
    rw [matching_fold, natDegree_pow] at h
    obtain ⟨b, hb⟩ := h52 u (by omega)
    exact ⟨b, a, u, hb, rfl⟩
  · rintro ⟨b, a, u, hu, rfl⟩
    refine ⟨⟨a, u, rfl⟩, ?_⟩
    change (@matching (2*edges (k+1)+2) (fold false u a)).natDegree = 2
    rw [matching_fold, matching_antiFoldFamily k b hu, square_degree]

/-- Conditional bridge from the coefficient residue to the exact count.
The residue-to-fold implication is the zero-vector rigidity from (18). -/
theorem card_zeroResidue_degree_two (k : ℕ) (h52 : DegreeOneClassification k)
    (h18 : ∀ w : Word (edges (k+2)), ZeroResidue w → HasOuterFold k w) :
    Nat.card {w : Word (edges (k+2)) // ZeroResidue w ∧ (matching w).natDegree = 2}
      = 2^(k+2) := by
  refine (Nat.card_congr (Equiv.subtypeEquivRight (fun w => ?_))).trans
    (card_quadraticFamily_all k)
  exact ⟨fun ⟨hz, hd⟩ => (outerFold_degree_two_iff k h52 w).1 ⟨h18 w hz, hd⟩,
    fun ⟨b, hb⟩ => ⟨zeroResidue_of_mem_quadraticFamily k b hb,
      by rw [matching_quadraticFamily k b hb, square_degree]⟩⟩

end BlattnerFoldCount

end
