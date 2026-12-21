/- GID: D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionSeven/Packing
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionSeven/Packing
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Recursive five-point blocks use each pair at most once and have an explicit depth-dependent count. -/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

public section

namespace D5.S3.Combinatorics.Graph.Distances.JoinAdjacencyDimension.Seven.FivePointPacking

set_option autoImplicit false

private def coeffA (i : Fin 5) : ℤ := ![1, 0, 1, 1, 1] i
private def coeffB (i : Fin 5) : ℤ := ![0, 1, 1, 2, 3] i

/-- Coordinates in group order: a, b, a+b, a+2b, a+3b. -/
private def coordinate {m : ℕ} (a b : ZMod m) : Fin 5 → ZMod m :=
  ![a, b, a + b, a + 2 * b, a + 3 * b]

private theorem coordinate_eq_linear {m : ℕ} (a b : ZMod m) (i : Fin 5) :
    coordinate a b i = (coeffA i : ZMod m) * a + (coeffB i : ZMod m) * b := by
  fin_cases i <;> norm_num [coordinate, coeffA, coeffB]

private def determinant (i j : Fin 5) : ℤ :=
  coeffA i * coeffB j - coeffA j * coeffB i

private theorem determinant_isUnit {m : ℕ} (hm : m.Coprime 6) {i j : Fin 5}
    (h : i ≠ j) : IsUnit (determinant i j : ZMod m) := by
  have htwo : Nat.Coprime 2 m := (hm.coprime_dvd_right (by decide : 2 ∣ 6)).symm
  have hthree : Nat.Coprime 3 m := (hm.coprime_dvd_right (by decide : 3 ∣ 6)).symm
  have u2 : IsUnit (2 : ZMod m) := (ZMod.isUnit_iff_coprime 2 m).2 htwo
  have u3 : IsUnit (3 : ZMod m) := (ZMod.isUnit_iff_coprime 3 m).2 hthree
  have hdet : ∀ i j : Fin 5, i ≠ j →
    determinant i j = 1 ∨ determinant i j = -1 ∨
    determinant i j = 2 ∨ determinant i j = -2 ∨
    determinant i j = 3 ∨ determinant i j = -3 := by decide
  rcases hdet i j h with hd | hd | hd | hd | hd | hd
  · simp [hd]
  · simp [hd]
  · simpa [hd] using u2
  · simpa [hd] using u2.neg
  · simpa [hd] using u3
  · simpa [hd] using u3.neg

private def solvePair {R : Type*} [CommRing R] (a b c d e : R) (q : R × R) :
    R × R := (e * (d * q.1 - b * q.2), e * (a * q.2 - c * q.1))

private theorem linearPair_bijective {R : Type*} [CommRing R] {a b c d : R}
    (h : IsUnit (a * d - c * b)) :
    Function.Bijective (fun p : R × R => (a * p.1 + b * p.2, c * p.1 + d * p.2)) := by
  obtain ⟨u, hu⟩ := h
  let e : R := ↑u⁻¹
  have he : e * (a * d - c * b) = 1 := by
    rw [← hu]
    exact u.inv_mul
  let f : R × R → R × R := fun p => (a * p.1 + b * p.2, c * p.1 + d * p.2)
  have left : Function.LeftInverse (solvePair a b c d e) f := by
    intro p
    apply Prod.ext
    · calc
        e * (d * (a * p.1 + b * p.2) - b * (c * p.1 + d * p.2)) =
            (e * (a * d - c * b)) * p.1 := by ring
        _ = p.1 := by rw [he, one_mul]
    · calc
        e * (a * (c * p.1 + d * p.2) - c * (a * p.1 + b * p.2)) =
            (e * (a * d - c * b)) * p.2 := by ring
        _ = p.2 := by rw [he, one_mul]
  have right : Function.RightInverse (solvePair a b c d e) f := by
    intro q
    apply Prod.ext
    · calc
        a * (e * (d * q.1 - b * q.2)) + b * (e * (a * q.2 - c * q.1)) =
            (e * (a * d - c * b)) * q.1 := by ring
        _ = q.1 := by rw [he, one_mul]
    · calc
        c * (e * (d * q.1 - b * q.2)) + d * (e * (a * q.2 - c * q.1)) =
            (e * (a * d - c * b)) * q.2 := by ring
        _ = q.2 := by rw [he, one_mul]
  exact ⟨left.injective, right.surjective⟩

private theorem coordinate_pair_bijective {m : ℕ} (hm : m.Coprime 6) {i j : Fin 5}
    (h : i ≠ j) :
    Function.Bijective (fun p : ZMod m × ZMod m =>
      (coordinate p.1 p.2 i, coordinate p.1 p.2 j)) := by
  simp only [coordinate_eq_linear]
  apply linearPair_bijective
  simpa only [determinant, Int.cast_sub, Int.cast_mul] using determinant_isUnit hm h

/-- Common size of the five children. For a node with fewer than five points, it is zero. -/
private def splitSize (n : ℕ) : ℕ :=
  let q := n / 5
  if q % 6 = 0 then q - 1 else if q % 6 = 5 then q else 6 * (q / 6) + 1

private theorem splitSize_le (n : ℕ) : 5 * splitSize n ≤ n := by
  simp only [splitSize]
  split
  · omega
  · split <;> omega

private theorem splitSize_remainder (n : ℕ) : n ≤ 5 * splitSize n + 19 := by
  simp only [splitSize]
  split
  · omega
  · split <;> omega

private theorem coprime_six_iff (m : ℕ) :
    m.Coprime 6 ↔ m % 6 = 1 ∨ m % 6 = 5 := by
  rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm m 6, Nat.gcd_rec 6]
  have h : m % 6 = 0 ∨ m % 6 = 1 ∨ m % 6 = 2 ∨
    m % 6 = 3 ∨ m % 6 = 4 ∨ m % 6 = 5 := by omega
  rcases h with h | h | h | h | h | h <;> rw [h] <;> decide

private theorem splitSize_coprime {n : ℕ} (h : 0 < splitSize n) : (splitSize n).Coprime 6 := by
  have hm : splitSize n % 6 = 1 ∨ splitSize n % 6 = 5 := by
    simp only [splitSize] at h ⊢
    by_cases h0 : n / 5 % 6 = 0
    · rw [ite_eq_left h0] at h ⊢
      omega
    · rw [ite_eq_right h0]
      split <;> omega
  exact (coprime_six_iff _).2 hm

/-- Embed the five groups as disjoint residue classes in the parent interval. -/
private def splitEmbedding (n : ℕ) : Fin 5 × Fin (splitSize n) ↪ Fin n where
  toFun p := ⟨5 * p.2.val + p.1.val, by
    have := splitSize_le n
    have := p.1.isLt
    have := p.2.isLt
    omega⟩
  inj' := by
    rintro ⟨i, x⟩ ⟨j, y⟩ h
    change (⟨5 * x.val + i.val, _⟩ : Fin n) = ⟨5 * y.val + j.val, _⟩ at h
    have he : 5 * x.val + i.val = 5 * y.val + j.val := congrArg Fin.val h
    have hi := i.isLt
    have hj := j.isLt
    have hij : i = j := Fin.ext (by omega)
    have hxy : x = y := Fin.ext (by omega)
    exact Prod.ext hij hxy

private def finCoordinate {m : ℕ} (p : Fin m × Fin m) (i : Fin 5) : Fin m :=
  letI : NeZero m := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt p.1.isLt)⟩
  let e := ZMod.finEquiv m
  e.symm (coordinate (e p.1) (e p.2) i)

private def transversal {m : ℕ} (p : Fin m × Fin m) : Finset (Fin 5 × Fin m) :=
  Finset.univ.image fun i => (i, finCoordinate p i)

private theorem card_transversal {m : ℕ} (p : Fin m × Fin m) : (transversal p).card = 5 := by
  rw [transversal, Finset.card_image_of_injective]
  · simp
  · intro i j h
    exact congrArg Prod.fst h

private theorem mem_transversal {m : ℕ} {p : Fin m × Fin m} {x : Fin 5 × Fin m} :
    x ∈ transversal p ↔ finCoordinate p x.1 = x.2 := by
  rcases x with ⟨i, x⟩
  simp [transversal, Prod.ext_iff]

private theorem finCoordinate_pair_injective {m : ℕ} (hm : m.Coprime 6)
    {i j : Fin 5} (hij : i ≠ j) {p q : Fin m × Fin m}
    (hi : finCoordinate p i = finCoordinate q i)
    (hj : finCoordinate p j = finCoordinate q j) : p = q := by
  let : NeZero m := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt p.1.isLt)⟩
  let e := ZMod.finEquiv m
  have eqCoord (k : Fin 5) (hk : finCoordinate p k = finCoordinate q k) :
      coordinate (e p.1) (e p.2) k = coordinate (e q.1) (e q.2) k := by
    simpa [finCoordinate, e] using congrArg e hk
  have eqPair := (coordinate_pair_bijective hm hij).1
    (a₁ := (e p.1, e p.2)) (a₂ := (e q.1, e q.2))
    (Prod.ext (eqCoord i hi) (eqCoord j hj) :
      (coordinate (e p.1) (e p.2) i, coordinate (e p.1) (e p.2) j) =
      (coordinate (e q.1) (e q.2) i, coordinate (e q.1) (e q.2) j))
  exact Prod.ext (e.injective (congrArg Prod.fst eqPair)) (e.injective (congrArg Prod.snd eqPair))

/-- Two distinct points determine at most one block index. -/
private def PairUnique {V I : Type*} (blocks : I → Finset V) : Prop :=
  ∀ ⦃x y : V⦄, x ≠ y → ∀ ⦃b c : I⦄,
    x ∈ blocks b → y ∈ blocks b → x ∈ blocks c → y ∈ blocks c → b = c

private theorem pairUnique_map {V W I : Type*} {blocks : I → Finset V}
    (h : PairUnique blocks) (e : V ↪ W) : PairUnique (fun b => (blocks b).map e) := by
  intro x y hxy b c hxb hyb hxc hyc
  change x ∈ (blocks b).map e at hxb
  change y ∈ (blocks b).map e at hyb
  change x ∈ (blocks c).map e at hxc
  change y ∈ (blocks c).map e at hyc
  obtain ⟨xb, hxb', rfl⟩ := Finset.mem_map.1 hxb
  obtain ⟨yb, hyb', rfl⟩ := Finset.mem_map.1 hyb
  obtain ⟨xc, hxc', hexc⟩ := Finset.mem_map.1 hxc
  obtain ⟨yc, hyc', heyc⟩ := Finset.mem_map.1 hyc
  rw [e.injective hexc] at hxc'
  rw [e.injective heyc] at hyc'
  exact h (fun he => hxy (congrArg e he)) hxb' hyb' hxc' hyc'

private def groupEmbedding (i : Fin 5) (m : ℕ) : Fin m ↪ Fin 5 × Fin m :=
  ⟨fun x => (i, x), fun _ _ h => congrArg Prod.snd h⟩

private theorem mem_group_map {m : ℕ} {i : Fin 5} {S : Finset (Fin m)}
    {x : Fin 5 × Fin m} : x ∈ S.map (groupEmbedding i m) ↔ x.1 = i ∧ x.2 ∈ S := by
  rcases x with ⟨j, x⟩
  rw [Finset.mem_map]
  change (∃ a ∈ S, (i, a) = (j, x)) ↔ j = i ∧ x ∈ S
  constructor
  · rintro ⟨a, ha, h⟩
    have hs : a = x := congrArg Prod.snd h
    exact ⟨(congrArg Prod.fst h).symm, hs ▸ ha⟩
  · rintro ⟨rfl, hx⟩
    exact ⟨x, hx, rfl⟩

private def stepBlock {m : ℕ} {I : Type*} (children : I → Finset (Fin m)) :
    (Fin m × Fin m) ⊕ (Fin 5 × I) → Finset (Fin 5 × Fin m)
  | .inl p => transversal p
  | .inr (i, b) => (children b).map (groupEmbedding i m)

private theorem pairUnique_step {m : ℕ} {I : Type*} {children : I → Finset (Fin m)}
    (hm : 0 < m → m.Coprime 6) (hchildren : PairUnique children) :
    PairUnique (stepBlock children) := by
  have differentGroups {p : Fin m × Fin m} {x y : Fin 5 × Fin m} (hxy : x ≠ y)
      (hx : x ∈ transversal p) (hy : y ∈ transversal p) : x.1 ≠ y.1 := by
    intro h
    apply hxy
    refine Prod.ext h ?_
    rw [← mem_transversal.1 hx, ← mem_transversal.1 hy, h]
  intro x y hxy b c hxb hyb hxc hyc
  rcases b with p | ⟨i, b⟩ <;> rcases c with q | ⟨j, c⟩
  · apply congrArg Sum.inl
    exact finCoordinate_pair_injective (hm (Nat.zero_lt_of_lt p.1.isLt))
      (differentGroups hxy hxb hyb)
      ((mem_transversal.1 hxb).trans (mem_transversal.1 hxc).symm)
      ((mem_transversal.1 hyb).trans (mem_transversal.1 hyc).symm)
  · obtain ⟨hx, _⟩ := mem_group_map.1 hxc
    obtain ⟨hy, _⟩ := mem_group_map.1 hyc
    exact (differentGroups hxy hxb hyb (hx.trans hy.symm)).elim
  · obtain ⟨hx, _⟩ := mem_group_map.1 hxb
    obtain ⟨hy, _⟩ := mem_group_map.1 hyb
    exact (differentGroups hxy hxc hyc (hx.trans hy.symm)).elim
  · obtain ⟨hxi, hxb⟩ := mem_group_map.1 hxb
    obtain ⟨hyi, hyb⟩ := mem_group_map.1 hyb
    obtain ⟨hxj, hxc⟩ := mem_group_map.1 hxc
    obtain ⟨_, hyc⟩ := mem_group_map.1 hyc
    exact congrArg Sum.inr (Prod.ext (hxi.symm.trans hxj)
      (hchildren (fun h => hxy (Prod.ext (hxi.trans hyi.symm) h)) hxb hyb hxc hyc))

/-- A block is either a transversal at the root or a block of one of the five children. -/
private def BlockIndex (n : ℕ) : ℕ → Type
  | 0 => Empty
  | d + 1 => (Fin (splitSize n) × Fin (splitSize n)) ⊕ (Fin 5 × BlockIndex (splitSize n) d)

private instance blockIndexFintype (n d : ℕ) : Fintype (BlockIndex n d) := by
  induction d generalizing n with
  | zero => change Fintype Empty; infer_instance
  | succ d ih =>
    letI := ih (splitSize n)
    change Fintype ((Fin (splitSize n) × Fin (splitSize n)) ⊕ (Fin 5 × BlockIndex (splitSize n) d))
    infer_instance

/-- Recursive packing on the original interval, expressed as an indexed family of finite sets. -/
private def block (n : ℕ) : (d : ℕ) → BlockIndex n d → Finset (Fin n)
  | 0, b => nomatch b
  | d + 1, b => (stepBlock (block (splitSize n) d) b).map (splitEmbedding n)

private theorem card_block (n d : ℕ) (b : BlockIndex n d) : (block n d b).card = 5 := by
  induction d generalizing n with
  | zero => exact Empty.elim b
  | succ d ih =>
    rcases b with p | ⟨i, b⟩
    · simpa only [block, Finset.card_map, stepBlock] using card_transversal p
    · simpa only [block, Finset.card_map, stepBlock] using ih (splitSize n) b

private theorem pairUnique_block (n d : ℕ) : PairUnique (block n d) := by
  induction d generalizing n with
  | zero =>
    intro _ _ _ b
    exact Empty.elim b
  | succ d ih =>
    exact pairUnique_map (pairUnique_step splitSize_coprime (ih (splitSize n))) (splitEmbedding n)

/-- Block count obtained by adding the root transversals and the five child packings. -/
private def blockCount (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | d + 1 => splitSize n * splitSize n + 5 * blockCount (splitSize n) d

private theorem card_blockIndex (n d : ℕ) : Fintype.card (BlockIndex n d) = blockCount n d := by
  induction d generalizing n with
  | zero => exact Fintype.card_empty
  | succ d ih =>
    change Fintype.card ((Fin (splitSize n) × Fin (splitSize n)) ⊕
      (Fin 5 × BlockIndex (splitSize n) d)) = _
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, ih]
    rfl

private theorem square_split_bound (n a : ℕ) (ha : a ≤ n) (hn : n ≤ a + 19) :
    n * n ≤ a * a + 38 * n := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le ha
  have hr : r ≤ 19 := by omega
  calc
    (a + r) * (a + r) = a * a + r * ((a + r) + a) := by ring
    _ ≤ a * a + 19 * (2 * (a + r)) :=
      Nat.add_le_add_left (Nat.mul_le_mul hr (by omega)) _
    _ = a * a + 38 * (a + r) := by ring

/-- Twenty times the block count, plus rounding and leaf errors, bounds the squared order. -/
private theorem square_le_blockCount (n d : ℕ) :
    n * n ≤ 20 * blockCount n d + 38 * d * n + n * (n / 5^d) := by
  induction d generalizing n with
  | zero => simp [blockCount]
  | succ d ih =>
    let m := splitSize n
    have hmn : 5 * m ≤ n := splitSize_le n
    have hquot : m / 5^d ≤ n / 5^(d + 1) := by
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
      exact Nat.div_le_div_right (by omega)
    have hdepth : 5 * (38 * d * m) ≤ 38 * d * n := by
      calc
        5 * (38 * d * m) = (38 * d) * (5 * m) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ hmn
    have hleaf : 5 * (m * (m / 5^d)) ≤ n * (n / 5^(d + 1)) := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul hmn hquot
    calc
      n * n ≤ (5 * m) * (5 * m) + 38 * n :=
        square_split_bound _ _ hmn (splitSize_remainder n)
      _ = 20 * (m * m) + 5 * (m * m) + 38 * n := by ring
      _ ≤ 20 * (m * m) + 5 * (20 * blockCount m d + 38 * d * m + m * (m / 5^d)) +
          38 * n :=
        Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 5 (ih m)) _) _
      _ = 20 * blockCount n (d + 1) + 5 * (38 * d * m) +
          5 * (m * (m / 5^d)) + 38 * n := by
        rw [blockCount]
        change _ = 20 * (m * m + 5 * blockCount m d) + _ + _ + _
        ring
      _ ≤ 20 * blockCount n (d + 1) + 38 * d * n + n * (n / 5^(d + 1)) + 38 * n :=
        Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_left hdepth _) hleaf) _
      _ = _ := by ring

private theorem block_injective (n d : ℕ) : Function.Injective (block n d) := by
  intro b c h
  have hcard : 1 < (block n d b).card := by rw [card_block]; decide
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 hcard
  exact pairUnique_block n d hxy hx hy (h ▸ hx) (h ▸ hy)

/-- The finite family of five-point blocks on `Fin n` after `d` subdivision levels. -/
def packing (n d : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.image (block n d)

private theorem card_packing (n d : ℕ) : (packing n d).card = blockCount n d := by
  rw [packing, Finset.card_image_of_injective _ (block_injective n d),
    Finset.card_univ, card_blockIndex]

theorem card_of_mem_packing {n d : ℕ} {B : Finset (Fin n)} (hB : B ∈ packing n d) :
    B.card = 5 := by
  obtain ⟨b, _, rfl⟩ := Finset.mem_image.1 hB
  exact card_block n d b

theorem eq_of_pair_mem_packing {n d : ℕ} {B C : Finset (Fin n)}
    (hB : B ∈ packing n d) (hC : C ∈ packing n d)
    {x y : Fin n} (hxy : x ≠ y)
    (hxB : x ∈ B) (hyB : y ∈ B) (hxC : x ∈ C) (hyC : y ∈ C) : B = C := by
  obtain ⟨b, _, rfl⟩ := Finset.mem_image.1 hB
  obtain ⟨c, _, rfl⟩ := Finset.mem_image.1 hC
  exact congrArg (block n d) (pairUnique_block n d hxy hxB hyB hxC hyC)

theorem packing_lower_bound (n d : ℕ) :
    n * n ≤ 20 * (packing n d).card + 38 * d * n + n * (n / 5^d) := by
  rw [card_packing]
  exact square_le_blockCount n d

end D5.S3.Combinatorics.Graph.Distances.JoinAdjacencyDimension.Seven.FivePointPacking
