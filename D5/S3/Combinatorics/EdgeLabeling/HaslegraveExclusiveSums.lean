/- GID: D5/S3/Combinatorics/EdgeLabeling/HaslegraveExclusiveSums
   generality: I
   mirror-B: D5/B/S3/Combinatorics/EdgeLabeling/HaslegraveExclusiveSums
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Ternary incidence digits uniformly bound the exclusive sum number in terms of the sum index. -/

module

public import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
John Haslegrave, "Sum index, difference index and exclusive sum number of graphs",
arXiv:2104.06959v3, Proposition 1.3 and Question 5.4 (p. 9).
The interval translation in the converse to Proposition 1.3 is necessary:
disjoint original and added label sets alone do not ensure exact adjacency.

The definitions describe arbitrary finite graphs, their labellings and attained
minima, and the quantified question. The helper proofs use symbolic incidence
digits, cardinality bounds and interval separation for arbitrary labellings and
palette sizes. The local decisions discharge fixed arithmetic side conditions.
The module delivers a uniform theorem, with no bounded enumeration, checker,
numeric reduction or certified instance. Computational utility fields are
not applicable (`kind=none`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.style.longLine false

namespace D5.S3.Combinatorics.EdgeLabeling.HaslegraveExclusiveSums

open Finset
open scoped BigOperators
public noncomputable section

variable {V : Type*} [Fintype V]

/-- All distinct sums over edges, counted once even when both orientations occur. -/
def edgeSums (G : SimpleGraph V) (f : V → ℤ) : Finset ℤ := by
  classical
  exact (univ.filter (fun p : V × V => G.Adj p.1 p.2)).image
    (fun p => f p.1 + f p.2)

private theorem mem_edgeSums (G : SimpleGraph V) (f : V → ℤ) (t : ℤ) :
    t ∈ edgeSums G f ↔ ∃ u v, G.Adj u v ∧ f u + f v = t := by
  classical
  simp [edgeSums, mem_image, mem_filter, Prod.exists]

omit [Fintype V] in
private theorem exists_integer_label [Finite V] : ∃ f : V → ℤ, Function.Injective f := by
  let _ := Fintype.ofFinite V
  let e := Fintype.equivFin V
  refine ⟨fun v => (e v).val, ?_⟩
  intro x y h
  change ((e x).val : ℤ) = ((e y).val : ℤ) at h
  exact e.injective (Fin.ext (by exact_mod_cast h))

private theorem exists_sum_count (G : SimpleGraph V) :
    ∃ k : ℕ, ∃ f : V → ℤ, Function.Injective f ∧ (edgeSums G f).card = k := by
  obtain ⟨f, hf⟩ := exists_integer_label (V := V)
  exact ⟨_, f, hf, rfl⟩

/-- Haslegrave's sum index: the least attained cardinality over integer injections. -/
def sumIndex (G : SimpleGraph V) : ℕ := by
  classical
  exact Nat.find (exists_sum_count G)

/-- Exclusive sum labelling of the actual disjoint union with r isolated vertices.
Only added vertices can be working. The translation below makes every added vertex working. -/
def ExclusiveLabelling (G : SimpleGraph V) (r : ℕ) (f : V ⊕ Fin r → ℤ) : Prop :=
  Function.Injective f ∧ (∀ x, 0 < f x) ∧
  (∀ x y, x ≠ y → ((G.sum (⊥ : SimpleGraph (Fin r))).Adj x y ↔
    ∃ z, f x + f y = f z)) ∧
  (∀ z, (∃ x y, (G.sum (⊥ : SimpleGraph (Fin r))).Adj x y ∧
    f x + f y = f z) → ∃ i : Fin r, z = Sum.inr i)

/-- A positive two-set representation, with S given as the range of the injection.
T is allowed to contain unused elements and need not be disjoint from S. -/
def PositiveRepresentation (G : SimpleGraph V) (f : V → ℤ) (T : Finset ℤ) : Prop :=
  Function.Injective f ∧ (∀ v, 0 < f v) ∧ (∀ t ∈ T, 0 < t) ∧
  ∀ u v, u ≠ v → (G.Adj u v ↔ f u + f v ∈ T)

private theorem translate_exclusive (G : SimpleGraph V) (g : V → ℤ)
    (hg : Function.Injective g)
    (hsep : ∀ u v, u ≠ v → (G.Adj u v ↔ g u + g v ∈ edgeSums G g)) :
    ∃ f : V ⊕ Fin (edgeSums G g).card → ℤ,
      ExclusiveLabelling G (edgeSums G g).card f ∧
        ∀ i : Fin (edgeSums G g).card, ∃ u v, G.Adj u v ∧
          f (Sum.inl u) + f (Sum.inl v) = f (Sum.inr i) := by
  classical
  -- Bounding absolute values avoids choosing extrema of an empty vertex set.
  let D : ℤ := (univ.sup (fun v : V => (g v).natAbs) : ℕ)
  have hD : 0 ≤ D := Int.natCast_nonneg _
  have bounds (v : V) : -D ≤ g v ∧ g v ≤ D := by
    have hn : (g v).natAbs ≤ univ.sup (fun v : V => (g v).natAbs) :=
      le_sup (f := fun v : V => (g v).natAbs) (mem_univ v)
    have hi : ((g v).natAbs : ℤ) ≤ D := Int.ofNat_le.mpr hn
    have hp : g v ≤ ((g v).natAbs : ℤ) := Int.le_natAbs
    have hm : -g v ≤ ((g v).natAbs : ℤ) := by
      simpa using (Int.le_natAbs (a := -g v))
    constructor <;> omega
  let c : ℤ := 5 * D + 1
  let h : V → ℤ := fun v => g v + c
  let T := edgeSums G g
  let e := T.equivFin
  let a : Fin T.card → ℤ := fun i => (e.symm i).val + 2 * c
  let f : V ⊕ Fin T.card → ℤ := Sum.elim h a
  have hlo (v : V) : 4 * D + 1 ≤ h v := by
    dsimp [h, c]
    have := (bounds v).1
    omega
  have hhi (v : V) : h v ≤ 6 * D + 1 := by
    dsimp [h, c]
    have := (bounds v).2
    omega
  have alo (i : Fin T.card) : 8 * D + 2 ≤ a i := by
    obtain ⟨u, v, _, huv⟩ := (mem_edgeSums G g _).mp (e.symm i).property
    dsimp [a, c]
    rw [← huv]
    have := (bounds u).1
    have := (bounds v).1
    omega
  have ahi (i : Fin T.card) : a i ≤ 12 * D + 2 := by
    obtain ⟨u, v, _, huv⟩ := (mem_edgeSums G g _).mp (e.symm i).property
    dsimp [a, c]
    rw [← huv]
    have := (bounds u).2
    have := (bounds v).2
    omega
  have fhi (x : V ⊕ Fin T.card) : f x ≤ 12 * D + 2 := by
    cases x with
    | inl v => change h v ≤ _; have := hhi v; omega
    | inr i => exact ahi i
  have pair (u v : V) (i : Fin T.card) :
      h u + h v = a i ↔ g u + g v = (e.symm i).val := by
    dsimp [h, a]
    omega
  have inj : Function.Injective f := by
    intro x y hxy
    cases x with
    | inl u =>
      cases y with
      | inl v =>
        change h u = h v at hxy
        exact congrArg Sum.inl (hg (by dsimp [h] at hxy; omega))
      | inr i =>
        change h u = a i at hxy
        have := hhi u
        have := alo i
        omega
    | inr i =>
      cases y with
      | inl v =>
        change a i = h v at hxy
        have := alo i
        have := hhi v
        omega
      | inr j =>
        change a i = a j at hxy
        apply congrArg Sum.inr
        apply e.symm.injective
        apply Subtype.ext
        dsimp [a] at hxy
        omega
  have exactAdj : ∀ x y : V ⊕ Fin T.card, x ≠ y →
      ((G.sum (⊥ : SimpleGraph (Fin T.card))).Adj x y ↔ ∃ z, f x + f y = f z) := by
    intro x y hne
    cases x with
    | inl u =>
      cases y with
      | inl v =>
        change G.Adj u v ↔ _
        constructor
        · intro huv
          have ht : g u + g v ∈ T := (mem_edgeSums G g _).mpr ⟨u,v,huv,rfl⟩
          refine ⟨Sum.inr (e ⟨_, ht⟩), ?_⟩
          change h u + h v = a _
          apply (pair u v _).mpr
          simp
        · rintro ⟨z, hz⟩
          cases z with
          | inl w =>
            change h u + h v = h w at hz
            have := hlo u
            have := hlo v
            have := hhi w
            omega
          | inr i =>
            change h u + h v = a i at hz
            apply (hsep u v (fun eq => hne (congrArg Sum.inl eq))).mpr
            rw [(pair u v i).mp hz]
            exact (e.symm i).property
      | inr i =>
        simp only [SimpleGraph.sum_adj]
        refine ⟨False.elim, ?_⟩
        rintro ⟨z, hz⟩
        change h u + a i = f z at hz
        have := hlo u
        have := alo i
        have := fhi z
        omega
    | inr i =>
      cases y with
      | inl u =>
        simp only [SimpleGraph.sum_adj]
        refine ⟨False.elim, ?_⟩
        rintro ⟨z, hz⟩
        change a i + h u = f z at hz
        have := alo i
        have := hlo u
        have := fhi z
        omega
      | inr j =>
        simp only [SimpleGraph.sum_adj, SimpleGraph.bot_adj]
        refine ⟨False.elim, ?_⟩
        rintro ⟨z, hz⟩
        change a i + a j = f z at hz
        have := alo i
        have := alo j
        have := fhi z
        omega
  refine ⟨f, ⟨inj, ?_, exactAdj, ?_⟩, ?_⟩
  · intro x
    cases x with
    | inl v => change 0 < h v; have := hlo v; omega
    | inr i => change 0 < a i; have := alo i; omega
  · rintro z ⟨x, y, hxy, hz⟩
    cases x with
    | inr i => cases y <;> cases hxy
    | inl u =>
      cases y with
      | inr i => cases hxy
      | inl v =>
        cases z with
        | inl w =>
          change h u + h v = h w at hz
          have := hlo u
          have := hlo v
          have := hhi w
          omega
        | inr i => exact ⟨i, rfl⟩
  · intro i
    obtain ⟨u, v, huv, heq⟩ := (mem_edgeSums G g _).mp (e.symm i).property
    exact ⟨u, v, huv, (pair u v i).mpr heq⟩

private def encode {k : ℕ} (d : Fin k → ℕ) : ℕ :=
  Nat.ofDigits 3 (List.ofFn d)

private theorem encode_lt {k : ℕ} (d : Fin k → ℕ) (hd : ∀ i, d i < 3) :
    encode d < 3 ^ k := by
  unfold encode
  simpa only [List.length_ofFn] using
    Nat.ofDigits_lt_base_pow_length (b := 3) (by decide)
      (l := List.ofFn d) (by simpa [List.mem_ofFn] using hd)

private theorem encode_injective {k : ℕ} (d e : Fin k → ℕ)
    (hd : ∀ i, d i < 3) (he : ∀ i, e i < 3) (h : encode d = encode e) : d = e := by
  apply List.ofFn_injective
  apply Nat.ofDigits_inj_of_len_eq (by decide : 1 < 3)
  · simp
  · simpa [List.mem_ofFn] using hd
  · simpa [List.mem_ofFn] using he
  · exact h

private theorem encode_add {k : ℕ} (d e : Fin k → ℕ) :
    encode d + encode e = encode (fun i => d i + e i) := by
  unfold encode
  rw [Nat.ofDigits_add_ofDigits_eq_ofDigits_zipWith_of_length_eq (by simp)]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp

private theorem block_unique {M x y r s : ℤ}
    (hM : 0 < M) (hr : 0 ≤ r) (hr' : r < M) (hs : 0 ≤ s) (hs' : s < M)
    (h : M * x + r = M * y + s) : x = y ∧ r = s := by
  have H := congrArg (fun z : ℤ => z / M) h
  rw [Int.mul_add_ediv_left _ _ (ne_of_gt hM), Int.mul_add_ediv_left _ _ (ne_of_gt hM),
    Int.ediv_eq_zero_of_lt hr hr', Int.ediv_eq_zero_of_lt hs hs', add_zero, add_zero] at H
  exact ⟨H, by rw [H] at h; omega⟩

private theorem refine_label (G : SimpleGraph V) (f : V → ℤ) (hf : Function.Injective f)
    {k : ℕ} (t : Fin k → ℤ) (cover : ∀ u v, G.Adj u v → ∃ i, f u + f v = t i) :
    ∃ g : V → ℤ, Function.Injective g ∧
      (∀ u v, u ≠ v → (G.Adj u v ↔ g u + g v ∈ edgeSums G g)) ∧
      (edgeSums G g).card ≤ k * 3 ^ (k - 1) := by
  classical
  let b (v : V) (i : Fin k) : ℕ := if ∃ w, G.Adj v w ∧ f v + f w = t i then 1 else 0
  have hb (v : V) (i : Fin k) : b v i ≤ 1 := by
    dsimp [b]
    split <;> omega
  let d (u v : V) (i : Fin k) := b u i + b v i
  have hd (u v : V) (i : Fin k) : d u v i < 3 := by
    dsimp [d]
    have := hb u i
    have := hb v i
    omega
  let M : ℤ := ((3 ^ k : ℕ) : ℤ)
  have hM : 0 < M := by
    dsimp [M]
    exact_mod_cast (pow_pos (by decide : 0 < (3 : ℕ)) k)
  let g (v : V) : ℤ := M * f v + (encode (b v) : ℤ)
  have low (v : V) : (encode (b v) : ℤ) < M := by
    exact Int.ofNat_lt.mpr (encode_lt (b v) (fun i => lt_of_le_of_lt (hb v i) (by decide)))
  have lowPair (u v : V) : (encode (d u v) : ℤ) < M := by
    exact Int.ofNat_lt.mpr (encode_lt (d u v) (hd u v))
  have pairSum (u v : V) : g u + g v = M * (f u + f v) + (encode (d u v) : ℤ) := by
    dsimp [g, d]
    rw [← encode_add, Nat.cast_add]
    ring
  have bit_edge {u v : V} {i : Fin k} (huv : G.Adj u v) (ht : f u + f v = t i) :
      b u i = 1 := by simp [b, show ∃ w, G.Adj u w ∧ f u + f w = t i from ⟨v, huv, ht⟩]
  have from_bit {u v : V} {i : Fin k} (hbit : b u i = 1) (ht : f u + f v = t i) :
      G.Adj u v := by
    have h : ∃ w, G.Adj u w ∧ f u + f w = t i := by
      by_contra hn
      simp [b, hn] at hbit
    obtain ⟨w, hw, heq⟩ := h
    have hwv : w = v := hf (by omega)
    simpa [hwv] using hw
  refine ⟨g, ?_, ?_, ?_⟩
  · intro u v huv
    apply hf
    exact (block_unique hM (Int.natCast_nonneg _) (low u) (Int.natCast_nonneg _) (low v) huv).1
  · intro u v _
    constructor
    · intro huv
      exact (mem_edgeSums G g _).mpr ⟨u,v,huv,rfl⟩
    · intro hmem
      obtain ⟨x,y,hxy,hEq⟩ := (mem_edgeSums G g _).mp hmem
      rw [pairSum, pairSum] at hEq
      obtain ⟨hsum, hval⟩ := block_unique hM (Int.natCast_nonneg _) (lowPair x y)
        (Int.natCast_nonneg _) (lowPair u v) hEq
      have hdigits : d x y = d u v :=
        encode_injective _ _ (hd x y) (hd u v) (by exact_mod_cast hval)
      obtain ⟨i, hi⟩ := cover x y hxy
      have hx := bit_edge hxy hi
      have hy := bit_edge hxy.symm (by simpa [add_comm] using hi)
      have hdi := congrFun hdigits i
      change b x i + b y i = b u i + b v i at hdi
      apply from_bit (i := i) _ (hsum.symm.trans hi)
      have := hb u i
      have := hb v i
      omega
  · let patterns (i : Fin k) : Finset (Fin k → Fin 3) :=
      (Fintype.piFinset (fun _ => (univ : Finset (Fin 3)))).filter (fun p => p i = 2)
    let values (i : Fin k) : Finset ℤ :=
      (patterns i).image (fun p => M * t i + (encode (fun j => (p j).val) : ℤ))
    have hsub : edgeSums G g ⊆ univ.biUnion values := by
      intro z hz
      obtain ⟨u, v, huv, rfl⟩ := (mem_edgeSums G g _).mp hz
      obtain ⟨i, hi⟩ := cover u v huv
      let p : Fin k → Fin 3 := fun j => ⟨d u v j, hd u v j⟩
      have hpi : p i = 2 := by
        apply Fin.ext
        change d u v i = 2
        dsimp [d]
        rw [bit_edge huv hi, bit_edge huv.symm (by simpa [add_comm] using hi)]
      apply mem_biUnion.mpr
      refine ⟨i, mem_univ _, mem_image.mpr ⟨p, ?_, ?_⟩⟩
      · simp [patterns, hpi]
      · rw [pairSum, hi]
    have hcard (i : Fin k) : (values i).card ≤ 3 ^ (k - 1) := by
      refine card_image_le.trans ?_
      have hc := Fintype.card_filter_piFinset_const_eq_of_mem
        (univ : Finset (Fin 3)) i (mem_univ (2 : Fin 3))
      exact le_of_eq (by simpa [patterns] using hc)
    exact (card_le_card hsub).trans (by
      simpa using card_biUnion_le_card_mul (univ : Finset (Fin k)) values
        (3 ^ (k - 1)) (fun i _ => hcard i))

omit [Fintype V] in
private theorem exists_exclusive [Finite V] (G : SimpleGraph V) :
    ∃ r : ℕ, ∃ f : V ⊕ Fin r → ℤ, ExclusiveLabelling G r f := by
  let _ := Fintype.ofFinite V
  obtain ⟨f, hf⟩ := exists_integer_label (V := V)
  let T := edgeSums G f
  let t : Fin T.card → ℤ := fun i => (T.equivFin.symm i).val
  have hc (u v : V) (huv : G.Adj u v) : ∃ i, f u + f v = t i := by
    have hm : f u + f v ∈ T := (mem_edgeSums G f _).mpr ⟨u,v,huv,rfl⟩
    exact ⟨T.equivFin ⟨_, hm⟩, by simp [t]⟩
  obtain ⟨g, hg, hsep, _⟩ := refine_label G f hf t hc
  obtain ⟨l, hl, _⟩ := translate_exclusive G g hg hsep
  exact ⟨_, l, hl⟩

/-- The original exclusive sum number minimizes the number of added isolates. -/
def exclusiveSumNumber [Finite V] (G : SimpleGraph V) : ℕ := by
  classical
  exact Nat.find (exists_exclusive G)

omit [Fintype V] in
private theorem exclusive_le_of_representation [Finite V] (G : SimpleGraph V) (f : V → ℤ)
    (T : Finset ℤ) (h : PositiveRepresentation G f T) :
    exclusiveSumNumber G ≤ T.card := by
  classical
  let _ := Fintype.ofFinite V
  obtain ⟨hf, _, _, hAdj⟩ := h
  have hsub : edgeSums G f ⊆ T := by
    intro z hz
    obtain ⟨u,v,huv,rfl⟩ := (mem_edgeSums G f _).mp hz
    exact (hAdj u v huv.ne).mp huv
  have hsep (u v : V) (hne : u ≠ v) :
      G.Adj u v ↔ f u + f v ∈ edgeSums G f := by
    exact ⟨fun h => (mem_edgeSums G f _).mpr ⟨u,v,h,rfl⟩,
      fun h => (hAdj u v hne).mpr (hsub h)⟩
  obtain ⟨l, hl, _⟩ := translate_exclusive G f hf hsep
  exact (Nat.find_min' (exists_exclusive G) ⟨l, hl⟩).trans (card_le_card hsub)

omit [Fintype V] in
private theorem representation_of_exclusive (G : SimpleGraph V) (r : ℕ)
    (f : V ⊕ Fin r → ℤ) (hf : ExclusiveLabelling G r f) :
    PositiveRepresentation G (fun v => f (Sum.inl v))
      (univ.image (fun i : Fin r => f (Sum.inr i))) ∧
    (univ.image (fun i : Fin r => f (Sum.inr i))).card = r := by
  classical
  obtain ⟨hinj, hpos, hadj, hwork⟩ := hf
  have hi : Function.Injective (fun i : Fin r => f (Sum.inr i)) :=
    fun i j h => Sum.inr.inj (hinj h)
  refine ⟨⟨fun u v h => Sum.inl.inj (hinj h), fun v => hpos _, ?_, ?_⟩, ?_⟩
  · intro t ht
    obtain ⟨i, _, rfl⟩ := mem_image.mp ht
    exact hpos _
  · intro u v hne
    constructor
    · intro huv
      have h := (hadj (Sum.inl u) (Sum.inl v) (fun he => hne (Sum.inl.inj he))).mp huv
      obtain ⟨z,hz⟩ := h
      obtain ⟨i, rfl⟩ := hwork z ⟨Sum.inl u, Sum.inl v, huv, hz⟩
      exact mem_image.mpr ⟨i, mem_univ _, hz.symm⟩
    · intro ht
      obtain ⟨i, _, heq⟩ := mem_image.mp ht
      exact (hadj (Sum.inl u) (Sum.inl v) (fun he => hne (Sum.inl.inj he))).mpr
        ⟨Sum.inr i, heq.symm⟩
  · rw [card_image_of_injective _ hi, card_univ, Fintype.card_fin]

omit [Fintype V] in
private theorem exists_representation [Finite V] (G : SimpleGraph V) :
    ∃ k : ℕ, ∃ (f : V → ℤ) (T : Finset ℤ), PositiveRepresentation G f T ∧ T.card = k := by
  obtain ⟨r,f,hf⟩ := exists_exclusive G
  exact ⟨r, _, _, representation_of_exclusive G r f hf⟩

/-- The minimum in the positive two-set formulation of Proposition 1.3. -/
def twoSetMinimum [Finite V] (G : SimpleGraph V) : ℕ := by
  classical
  exact Nat.find (exists_representation G)

omit [Fintype V] in
private theorem proposition_one_three [Finite V] (G : SimpleGraph V) :
    exclusiveSumNumber G = twoSetMinimum G := by
  classical
  apply Nat.le_antisymm
  · obtain ⟨f,T,h,hcard⟩ := Nat.find_spec (exists_representation G)
    exact (exclusive_le_of_representation G f T h).trans_eq hcard
  · obtain ⟨f,hf⟩ := Nat.find_spec (exists_exclusive G)
    exact Nat.find_min' (exists_representation G)
      ⟨_, _, representation_of_exclusive G _ f hf⟩

private theorem uniform_bound (G : SimpleGraph V) :
    exclusiveSumNumber G ≤ sumIndex G * 3 ^ (sumIndex G - 1) := by
  classical
  obtain ⟨f,hf,hk⟩ := Nat.find_spec (exists_sum_count G)
  let T := edgeSums G f
  let t : Fin T.card → ℤ := fun i => (T.equivFin.symm i).val
  have hc (u v : V) (huv : G.Adj u v) : ∃ i, f u + f v = t i := by
    have hm : f u + f v ∈ T := (mem_edgeSums G f _).mpr ⟨u,v,huv,rfl⟩
    exact ⟨T.equivFin ⟨_, hm⟩, by simp [t]⟩
  obtain ⟨g,hg,hsep,hcard⟩ := refine_label G f hf t hc
  obtain ⟨l,hl,_⟩ := translate_exclusive G g hg hsep
  rw [proposition_one_three]
  have hh := Nat.find_min' (exists_representation G)
    ⟨_, _, representation_of_exclusive G _ l hl⟩
  exact hh.trans (by simpa [T, hk, sumIndex] using hcard)

/-- Literal uniform existential in Question 5.4. Fin n represents every finite
simple graph by relabelling its finite vertex type. -/
@[expose] def claim : Prop :=
  ∃ K : ℕ, ∀ N : ℕ, ∃ n : ℕ, ∃ G : SimpleGraph (Fin n),
    sumIndex G ≤ K ∧ N < exclusiveSumNumber G

/-- No collection of finite graphs with bounded sum index has unbounded exclusive sum number. -/
theorem result : Not claim := by
  rintro ⟨K,hK⟩
  obtain ⟨n,G,hG,hlarge⟩ := hK (K * 3 ^ (K - 1))
  have hbound := uniform_bound G
  have hmono : sumIndex G * 3 ^ (sumIndex G - 1) ≤ K * 3 ^ (K - 1) :=
    Nat.mul_le_mul hG (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right hG 1))
  exact (not_lt_of_ge (hbound.trans hmono)) hlarge

end
end D5.S3.Combinatorics.EdgeLabeling.HaslegraveExclusiveSums
