/- GID: D5/S3/Arith/Additive/NathansonProblem13FiniteSpectrum
   generality: G
   mirror-B: D5/B/S3/Arith/Additive/NathansonProblem13FiniteSpectrum
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Every finite positive spectrum containing one is realized over the naturals. -/

import Mathlib

open scoped BigOperators

namespace D5.S3.Arith.Additive.NathansonProblem13FiniteSpectrum

/-- The sums of exactly `h` elements of `A`, with repetition. -/
private def fold (h : ℕ) (A : Set ℕ) : Set ℕ :=
  {x | ∃ f : Fin h → ℕ, (∀ i, f i ∈ A) ∧ (∑ i, f i) = x}

private theorem fold_zero (A : Set ℕ) : fold 0 A = {0} := by
  ext x
  constructor
  · rintro ⟨f, _, hsum⟩
    have hx : x = 0 := by simpa using hsum.symm
    exact Set.mem_singleton_iff.mpr hx
  · intro hx
    rcases Set.mem_singleton_iff.mp hx with rfl
    exact ⟨fun _ => 0, fun i => Fin.elim0 i, by simp⟩

private theorem mem_fold_succ {h x : ℕ} {A : Set ℕ} :
    x ∈ fold (h + 1) A ↔ ∃ a ∈ A, ∃ y ∈ fold h A, a + y = x := by
  constructor
  · rintro ⟨f, hf, rfl⟩
    refine ⟨f 0, hf 0, ∑ i : Fin h, f i.succ, ⟨fun i => f i.succ, ?_, rfl⟩, ?_⟩
    · intro i
      exact hf i.succ
    · exact (Fin.sum_univ_succ f).symm
  · rintro ⟨a, ha, y, ⟨f, hf, hsum⟩, rfl⟩
    refine ⟨Fin.cons a f, ?_, ?_⟩
    · intro i
      exact Fin.cases ha (fun j => hf j) i
    · simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, hsum]

private theorem fold_mono {h : ℕ} {A B : Set ℕ} (hAB : A ⊆ B) :
    fold h A ⊆ fold h B := by
  rintro x ⟨f, hf, hsum⟩
  exact ⟨f, fun i => hAB (hf i), hsum⟩

private theorem fold_subset_fold_of_le {j h : ℕ} {A : Set ℕ}
    (hzero : 0 ∈ A) (hj : j ≤ h) : fold j A ⊆ fold h A := by
  induction h with
  | zero =>
      have hj0 : j = 0 := by omega
      subst j
      intro x hx
      exact hx
  | succ h ih =>
      by_cases hjh : j ≤ h
      · intro x hx
        exact mem_fold_succ.mpr ⟨0, hzero, x, ih hjh hx, Nat.zero_add x⟩
      · have hj' : j = h + 1 := by omega
        subst j
        intro x hx
        exact hx

/-- Every integer between the sums of the lower and upper endpoints is attained. -/
private theorem fold_Icc (h a b : ℕ) (hab : a ≤ b) :
    fold h (Set.Icc a b) = Set.Icc (h * a) (h * b) := by
  induction h with
  | zero => simp only [fold_zero, Nat.zero_mul, Set.Icc_self]
  | succ h ih =>
      ext x
      rw [mem_fold_succ]
      constructor
      · rintro ⟨y, hy, z, hz, rfl⟩
        rw [ih] at hz
        obtain ⟨hya, hyb⟩ := Set.mem_Icc.mp hy
        obtain ⟨hza, hzb⟩ := Set.mem_Icc.mp hz
        apply Set.mem_Icc.mpr
        simp only [Nat.succ_mul]
        omega
      · intro hx
        obtain ⟨hlo, hhi⟩ := Set.mem_Icc.mp hx
        simp only [Nat.succ_mul] at hlo hhi
        -- Give the first summand as much of the surplus above the minimum as it can take.
        by_cases hcut : x - h * a ≤ b
        · refine ⟨x - h * a, Set.mem_Icc.mpr ⟨?_, hcut⟩, h * a, ?_, ?_⟩
          · omega
          · rw [ih]
            exact Set.mem_Icc.mpr ⟨le_rfl, Nat.mul_le_mul_left h hab⟩
          · omega
        · refine ⟨b, Set.mem_Icc.mpr ⟨hab, le_rfl⟩, x - b, ?_, ?_⟩
          · rw [ih]
            exact Set.mem_Icc.mpr ⟨by omega, by omega⟩
          · omega

/-- Padding with zero joins the intervals contributed by each positive number of summands. -/
private theorem Icc_subset_fold_of_zero_mem {u h : ℕ} {A : Set ℕ} (hzero : 0 ∈ A)
    (hIcc : Set.Icc u (2 * u) ⊆ A) (hh : 1 ≤ h) :
    Set.Icc u (h * (2 * u)) ⊆ fold h A := by
  induction h with
  | zero => omega
  | succ h ih =>
      intro x hx
      obtain ⟨hlo, hhi⟩ := Set.mem_Icc.mp hx
      by_cases hlow : x < (h + 1) * u
      · have hpos : 1 ≤ h := by
          by_contra hn
          have hh0 : h = 0 := by omega
          have hxlt : x < u := by simpa [hh0] using hlow
          exact (not_lt_of_ge hlo) hxlt
        have hoverlap : (h + 1) * u ≤ h * (2 * u) := calc
          (h + 1) * u ≤ (h + h) * u := Nat.mul_le_mul_right u (by omega)
          _ = h * (2 * u) := by simp only [Nat.two_mul, Nat.add_mul, Nat.mul_add]
        have hxprev : x ∈ Set.Icc u (h * (2 * u)) :=
          Set.mem_Icc.mpr ⟨hlo, hlow.le.trans hoverlap⟩
        exact mem_fold_succ.mpr ⟨0, hzero, x, ih hpos hxprev, Nat.zero_add x⟩
      · have hxfull : x ∈ fold (h + 1) (Set.Icc u (2 * u)) := by
          rw [fold_Icc (h + 1) u (2 * u) (by omega)]
          exact Set.mem_Icc.mpr ⟨le_of_not_gt hlow, hhi⟩
        exact fold_mono hIcc hxfull

private theorem mul_mem_fold {a j h : ℕ} {A : Set ℕ}
    (hzero : 0 ∈ A) (ha : a ∈ A) (hj : j ≤ h) : j * a ∈ fold h A :=
  fold_subset_fold_of_le hzero hj ⟨fun _ => a, fun _ => ha, by simp⟩

private theorem le_mul_of_mem_fold {h x m : ℕ} {A : Set ℕ} (hx : x ∈ fold h A)
    (hbound : ∀ a ∈ A, a ≤ x → a ≤ m) : x ≤ h * m := by
  rcases hx with ⟨f, hf, rfl⟩
  calc
    (∑ i, f i) ≤ ∑ _i : Fin h, m := by
      refine Finset.sum_le_sum fun i _ => hbound (f i) (hf i) ?_
      exact Finset.single_le_sum (f := f) (fun j _ => Nat.zero_le (f j)) (Finset.mem_univ i)
    _ = h * m := by simp

private theorem mul_mem_fold_iff {a k h : ℕ} {A : Set ℕ}
    (ha : 0 < a) (hzero : 0 ∈ A) (hdigit : a ∈ A)
    (hlow : ∀ b ∈ A, b ≤ k * a → b ≤ a) :
    k * a ∈ fold h A ↔ k ≤ h := by
  refine ⟨?_, mul_mem_fold hzero hdigit⟩
  intro hx
  have hbound := le_mul_of_mem_fold hx hlow
  exact le_of_not_gt fun hlt => (not_lt_of_ge hbound) (Nat.mul_lt_mul_of_pos_right hlt ha)

private theorem mem_fold_or_eq_of_mem_fold_insert {h t x : ℕ} {A : Set ℕ}
    (hx : x ∈ fold h (insert t A)) (hxt : x ≤ t) : x ∈ fold h A ∨ x = t := by
  induction h generalizing x with
  | zero =>
      exact Or.inl (by simpa only [fold_zero] using hx)
  | succ h ih =>
      obtain ⟨a, ha, y, hy, hsum⟩ := mem_fold_succ.mp hx
      rcases Set.mem_insert_iff.mp ha with rfl | ha
      · exact Or.inr (by omega)
      · rcases ih hy (by omega) with hyA | hyEq
        · exact Or.inl (mem_fold_succ.mpr ⟨a, ha, y, hyA, hsum⟩)
        · exact Or.inr (by omega)

/-- The common digit set, with the interval starting one above `d * (d + 1)`. -/
private def digitSet (d : ℕ) : Set ℕ :=
  {0, d} ∪ Set.Icc (d * (d + 1) + 1) (2 * (d * (d + 1) + 1))

/-- Adjoining the two extra digits produces a larger intersection exactly at order `d`. -/
private theorem fold_inter_eq_iff {d h : ℕ} (hd : 2 ≤ d) (hh : 1 ≤ h) :
    fold h (insert (d + 1) (digitSet d)) ∩
      fold h (insert (d * (d + 1)) (digitSet d)) = fold h (digitSet d) ↔ h ≠ d := by
  let t := d * (d + 1)
  let u := t + 1
  let A := digitSet d
  let B := insert (d + 1) A
  let C := insert t A
  change fold h B ∩ fold h C = fold h A ↔ h ≠ d
  have hA : A = ({0, d} : Set ℕ) ∪ Set.Icc u (2 * u) := rfl
  have hzero : 0 ∈ A := by
    rw [hA]
    exact Or.inl (Set.mem_insert_iff.mpr (Or.inl rfl))
  have hdigit : d ∈ A := by
    rw [hA]
    exact Or.inl (Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr rfl)))
  have hIcc : Set.Icc u (2 * u) ⊆ A := by
    intro a ha
    rw [hA]
    exact Or.inr ha
  have hAB : A ⊆ B := by
    intro a ha
    change a ∈ insert (d + 1) A
    exact Set.mem_insert_iff.mpr (Or.inr ha)
  have hAC : A ⊆ C := by
    intro a ha
    change a ∈ insert t A
    exact Set.mem_insert_iff.mpr (Or.inr ha)
  have hdt : d + 1 ≤ t := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (d + 1) (show 1 ≤ d by omega)
  have hA_cases {a : ℕ} (ha : a ∈ A) : a = 0 ∨ a = d ∨ a ∈ Set.Icc u (2 * u) := by
    change a ∈ ({0, d} : Set ℕ) ∨ a ∈ Set.Icc u (2 * u) at ha
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, or_assoc] using ha
  have hsmallA (a : ℕ) (ha : a ∈ A) (hat : a ≤ t) : a ≤ d := by
    rcases hA_cases ha with rfl | rfl | haIcc
    · exact Nat.zero_le _
    · exact le_rfl
    · have hlo : t + 1 ≤ a := (Set.mem_Icc.mp haIcc).1
      omega
  have hmaxB (a : ℕ) (ha : a ∈ B) : a ≤ 2 * u := by
    change a ∈ insert (d + 1) A at ha
    have hmax : d + 1 ≤ 2 * u := by
      change d + 1 ≤ 2 * (t + 1)
      omega
    rcases Set.mem_insert_iff.mp ha with rfl | ha
    · exact hmax
    · rcases hA_cases ha with rfl | rfl | haIcc
      · exact Nat.zero_le _
      · exact (Nat.le_succ _).trans hmax
      · exact (Set.mem_Icc.mp haIcc).2
  have htA : t ∈ fold h A ↔ d + 1 ≤ h := by
    rw [show t = (d + 1) * d from Nat.mul_comm d (d + 1)]
    refine mul_mem_fold_iff (by omega) hzero hdigit ?_
    intro a ha hat
    apply hsmallA a ha
    simpa only [Nat.mul_comm (d + 1) d] using hat
  have htB : t ∈ fold h B ↔ d ≤ h := by
    change d * (d + 1) ∈ fold h B ↔ d ≤ h
    have hnew : d + 1 ∈ B := Set.mem_insert_iff.mpr (Or.inl rfl)
    refine mul_mem_fold_iff (by omega) (hAB hzero) hnew ?_
    intro a ha hat
    change a ∈ insert (d + 1) A at ha
    rcases Set.mem_insert_iff.mp ha with rfl | ha
    · exact le_rfl
    · exact (hsmallA a ha hat).trans (Nat.le_succ d)
  have htC : t ∈ fold h C := by
    have hnew : t ∈ C := Set.mem_insert_iff.mpr (Or.inl rfl)
    simpa only [Nat.one_mul] using mul_mem_fold (hAC hzero) hnew hh
  constructor
  · intro heq hedh
    have htmem : t ∈ fold h B ∩ fold h C := ⟨htB.mpr (by omega), htC⟩
    rw [heq] at htmem
    have hlate := htA.mp htmem
    omega
  · intro hne
    apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨hxB, hxC⟩ := hx
      by_cases hxu : u ≤ x
      · have hupper := le_mul_of_mem_fold hxB (fun a ha _ => hmaxB a ha)
        exact Icc_subset_fold_of_zero_mem hzero hIcc hh (Set.mem_Icc.mpr ⟨hxu, hupper⟩)
      · change ¬ t + 1 ≤ x at hxu
        have hxt : x ≤ t := by omega
        change x ∈ fold h (insert t A) at hxC
        rcases mem_fold_or_eq_of_mem_fold_insert hxC hxt with hxA | rfl
        · exact hxA
        · have hearly := htB.mp hxB
          exact htA.mpr (by omega)
    · intro x hx
      exact ⟨fold_mono hAB hx, fold_mono hAC hx⟩

/-- Encode a low digit and a high digit as one natural number. -/
private def encode (base : ℕ) (p : ℕ × ℕ) : ℕ := p.1 + base * p.2

/-- The two digits range independently over `A` and `B`. -/
private def pack (base : ℕ) (A B : Set ℕ) : Set ℕ := encode base '' (A ×ˢ B)

/-- Read the low and high coordinates as remainder and quotient. -/
private def decode (base z : ℕ) : ℕ × ℕ := (z % base, z / base)

private theorem encode_sum {h : ℕ} (base : ℕ) (a b : Fin h → ℕ) :
    encode base ((∑ i, a i), (∑ i, b i)) = ∑ i, encode base (a i, b i) := by
  simp only [encode, Finset.sum_add_distrib, Finset.mul_sum]

/-- Taking tuple sums commutes with packing for every base. -/
private theorem fold_pack (h base : ℕ) (A B : Set ℕ) :
    fold h (pack base A B) = pack base (fold h A) (fold h B) := by
  ext z
  change (∃ f : Fin h → ℕ, (∀ i, f i ∈ pack base A B) ∧ (∑ i, f i) = z) ↔
    ∃ p ∈ fold h A ×ˢ fold h B, encode base p = z
  constructor
  · rintro ⟨f, hf, hsum⟩
    have hf' (i : Fin h) : ∃ p ∈ A ×ˢ B, encode base p = f i := hf i
    let digits (i : Fin h) : ℕ × ℕ := Classical.choose (hf' i)
    have hdigits (i : Fin h) : digits i ∈ A ×ˢ B ∧ encode base (digits i) = f i :=
      Classical.choose_spec (hf' i)
    refine ⟨((∑ i, (digits i).1), (∑ i, (digits i).2)), Set.mem_prod.mpr ⟨?_, ?_⟩, ?_⟩
    · exact ⟨fun i => (digits i).1, fun i => (Set.mem_prod.mp (hdigits i).1).1, rfl⟩
    · exact ⟨fun i => (digits i).2, fun i => (Set.mem_prod.mp (hdigits i).1).2, rfl⟩
    · calc
        encode base ((∑ i, (digits i).1), (∑ i, (digits i).2)) =
            ∑ i, encode base ((digits i).1, (digits i).2) :=
          encode_sum base (fun i => (digits i).1) (fun i => (digits i).2)
        _ = ∑ i, f i := Finset.sum_congr rfl (fun i _ => (hdigits i).2)
        _ = z := hsum
  · rintro ⟨⟨x, y⟩, hp, hxy⟩
    obtain ⟨a, ha, hx⟩ := (Set.mem_prod.mp hp).1
    obtain ⟨b, hb, hy⟩ := (Set.mem_prod.mp hp).2
    refine ⟨fun i => encode base (a i, b i), ?_, ?_⟩
    · intro i
      exact ⟨(a i, b i), Set.mem_prod.mpr ⟨ha i, hb i⟩, rfl⟩
    · calc
        (∑ i, encode base (a i, b i)) = encode base ((∑ i, a i), (∑ i, b i)) :=
          (encode_sum base a b).symm
        _ = z := by
          rw [hx, hy]
          exact hxy

/-- A single base above `H * (L - 1)` works for every fold length at most `H`. -/
private theorem fold_lt_base {h H L base x : ℕ} {A : Set ℕ}
    (hh : h ≤ H) (hbase : H * (L - 1) < base) (hA : ∀ a ∈ A, a < L)
    (hx : x ∈ fold h A) : x < base := by
  obtain ⟨f, hf, hsum⟩ := hx
  calc
    x = ∑ i, f i := hsum.symm
    _ ≤ ∑ _ : Fin h, (L - 1) :=
      Finset.sum_le_sum fun i _ => Nat.le_sub_one_of_lt (hA (f i) (hf i))
    _ = h * (L - 1) := by rw [Finset.sum_const, Finset.card_fin, Nat.nsmul_eq_mul]
    _ ≤ H * (L - 1) := Nat.mul_le_mul_right (L - 1) hh
    _ < base := hbase

private theorem decode_encode {base : ℕ} {p : ℕ × ℕ} (hp : p.1 < base) :
    decode base (encode base p) = p := by
  have hbase : 0 < base := Nat.zero_lt_of_lt hp
  apply Prod.ext
  · change (p.1 + base * p.2) % base = p.1
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp]
  · change (p.1 + base * p.2) / base = p.2
    rw [Nat.add_mul_div_left _ _ hbase, Nat.div_eq_of_lt hp, Nat.zero_add]

private theorem encode_injective {base : ℕ} {p q : ℕ × ℕ}
    (hp : p.1 < base) (hq : q.1 < base) (he : encode base p = encode base q) : p = q := by
  have hd := congrArg (decode base) he
  rwa [decode_encode (p := p) hp, decode_encode (p := q) hq] at hd

/-- Packing commutes with intersections on sets with bounded low coordinates. -/
private theorem pack_inter_pack {base : ℕ} {A₁ B₁ A₂ B₂ : Set ℕ}
    (h₁ : ∀ x ∈ A₁, x < base) (h₂ : ∀ x ∈ A₂, x < base) :
    pack base A₁ B₁ ∩ pack base A₂ B₂ = pack base (A₁ ∩ A₂) (B₁ ∩ B₂) := by
  change (encode base '' (A₁ ×ˢ B₁)) ∩ (encode base '' (A₂ ×ˢ B₂)) =
    encode base '' ((A₁ ∩ A₂) ×ˢ (B₁ ∩ B₂))
  rw [← Set.prod_inter_prod]
  symm
  apply Set.image_inter_on
  intro p hp q hq he
  exact encode_injective (h₂ p.1 (Set.mem_prod.mp hp).1) (h₁ q.1 (Set.mem_prod.mp hq).1) he

private theorem decode_pack {base : ℕ} {A B : Set ℕ} (hA : ∀ x ∈ A, x < base) :
    decode base '' pack base A B = A ×ˢ B := by
  calc
    decode base '' pack base A B = (fun p => decode base (encode base p)) '' (A ×ˢ B) :=
      Set.image_image (decode base) (encode base) (A ×ˢ B)
    _ = id '' (A ×ˢ B) :=
      Set.image_congr fun p hp => decode_encode (p := p) (hA p.1 (Set.mem_prod.mp hp).1)
    _ = A ×ˢ B := Set.image_id _

/-- Decode the intersection of the two packed `h`-fold outputs coordinate by coordinate. -/
private theorem decode_fold_pack_inter {h H L base : ℕ} {A₁ B₁ A₂ B₂ : Set ℕ}
    (hh : h ≤ H) (hbase : H * (L - 1) < base)
    (hA₁ : ∀ x ∈ A₁, x < L) (hA₂ : ∀ x ∈ A₂, x < L) :
    decode base '' (fold h (pack base A₁ B₁) ∩ fold h (pack base A₂ B₂)) =
      (fold h A₁ ∩ fold h A₂) ×ˢ (fold h B₁ ∩ fold h B₂) := by
  have h₁ (x : ℕ) (hx : x ∈ fold h A₁) : x < base := fold_lt_base hh hbase hA₁ hx
  have h₂ (x : ℕ) (hx : x ∈ fold h A₂) : x < base := fold_lt_base hh hbase hA₂ hx
  rw [fold_pack h base A₁ B₁, fold_pack h base A₂ B₂, pack_inter_pack h₁ h₂]
  exact decode_pack (fun x hx => h₁ x hx.1)

/-! The first two indices are reserved for the two given sets. -/
private def familySet (B C : Set ℕ) (M n : ℕ) : Set ℕ :=
  match n with
  | 0 => B
  | 1 => C
  | Nat.succ (Nat.succ n) => B ∪ {M + n}

/-! A surjection onto `ℕ`, obtained by reading the coordinate of a point in
the range of an embedding `ℕ ↪ Q` and sending all remaining points to `0`. -/
private noncomputable def indexMap {Q : Type*} (e : ℕ ↪ Q) : Q → ℕ := by
  classical
  exact fun q => if hq : q ∈ Set.range e then Classical.choose hq else 0

private lemma indexMap_surjective {Q : Type*} (e : ℕ ↪ Q) :
    Function.Surjective (indexMap e) := by
  intro n
  let q : Q := e n
  have hq : q ∈ Set.range e := ⟨n, rfl⟩
  refine ⟨q, ?_⟩
  unfold indexMap
  rw [dite_eq_left hq]
  apply e.injective
  simp [q]

/-! Every finite pair of subsets of `ℕ` has an infinite extension whose two
intersection spectra are exactly the original ones. -/
private theorem exists_infinite_family
    (B C : Set ℕ) (hB : B.Finite) (_hC : C.Finite)
    (Q : Type*) [Infinite Q] :
    ∃ A : Q → Set ℕ,
      (Set.range A).Infinite ∧
      (⋂ q, A q) = B ∩ C ∧
      (∀ h : ℕ, (⋂ q, fold h (A q)) = fold h B ∩ fold h C) := by
  obtain ⟨u, hu⟩ := hB.bddAbove
  let M : ℕ := u + 1
  have hM : ∀ b ∈ B, b < M := by
    intro b hb
    have hbu : b ≤ u := hu hb
    dsimp [M]
    omega
  let e : ℕ ↪ Q := Infinite.natEmbedding Q
  let p : Q → ℕ := indexMap e
  have hp : Function.Surjective p := by
    exact indexMap_surjective e
  let A : Q → Set ℕ := fun q => familySet B C M (p q)
  let g : ℕ → Set ℕ := fun n => B ∪ {M + n}
  have hg : Function.Injective g := by
    intro n m hnm
    have hnnot : M + n ∉ B := by
      intro hn
      have hlt : M + n < M := hM (M + n) hn
      exact (Nat.not_lt_of_ge (Nat.le_add_right M n)) hlt
    have hmem : M + n ∈ g m := by
      rw [← hnm]
      exact Or.inr rfl
    change M + n ∈ B ∪ {M + m} at hmem
    rcases hmem with hmem | hmem
    · exact (hnnot hmem).elim
    · exact Nat.add_left_cancel (Set.mem_singleton_iff.mp hmem)
  have hgrange : (Set.range g).Infinite := Set.infinite_range_of_injective hg
  have hsubset : Set.range g ⊆ Set.range A := by
    rintro _ ⟨n, rfl⟩
    obtain ⟨q, hq⟩ := hp (n + 2)
    refine ⟨q, ?_⟩
    change familySet B C M (p q) = g n
    rw [hq]
    rfl
  have hArange : (Set.range A).Infinite := hgrange.mono hsubset
  obtain ⟨q₀, hq₀⟩ := hp 0
  obtain ⟨q₁, hq₁⟩ := hp 1
  refine ⟨A, hArange, ?_, ?_⟩
  · ext x
    constructor
    · intro hx
      constructor
      · have hxq : x ∈ A q₀ := Set.mem_iInter.1 hx q₀
        simpa [A, familySet, hq₀] using hxq
      · have hxq : x ∈ A q₁ := Set.mem_iInter.1 hx q₁
        simpa [A, familySet, hq₁] using hxq
    · rintro ⟨hxB, hxC⟩
      refine Set.mem_iInter.2 (fun q => ?_)
      cases hq : p q with
      | zero =>
          simpa [A, familySet, hq] using hxB
      | succ n =>
          cases n with
          | zero =>
              simpa [A, familySet, hq] using hxC
          | succ n =>
              have hx' : x ∈ B ∪ {M + n} := Or.inl hxB
              simpa [A, familySet, hq] using hx'
  · intro h
    ext x
    constructor
    · intro hx
      constructor
      · have hxq : x ∈ fold h (A q₀) := Set.mem_iInter.1 hx q₀
        simpa [A, familySet, hq₀] using hxq
      · have hxq : x ∈ fold h (A q₁) := Set.mem_iInter.1 hx q₁
        simpa [A, familySet, hq₁] using hxq
    · rintro ⟨hxB, hxC⟩
      refine Set.mem_iInter.2 (fun q => ?_)
      cases hq : p q with
      | zero =>
          simpa [A, familySet, hq] using hxB
      | succ n =>
          cases n with
          | zero =>
              simpa [A, familySet, hq] using hxC
          | succ n =>
              have hsub : fold h B ⊆ fold h (B ∪ {M + n}) :=
                fold_mono (fun y hy => Or.inl hy)
              have hx' : x ∈ fold h (B ∪ {M + n}) := hsub hxB
              simpa [A, familySet, hq] using hx'

private theorem zero_mem_fold {A : Set ℕ} (hA : 0 ∈ A) (h : ℕ) :
    0 ∈ fold h A :=
  ⟨fun _ => 0, fun _ => hA, by simp⟩

private theorem fold_inter_subset (h : ℕ) (A B : Set ℕ) :
    fold h (A ∩ B) ⊆ fold h A ∩ fold h B :=
  fun _ hx => ⟨fold_mono (fun _ ha => ha.1) hx, fold_mono (fun _ ha => ha.2) hx⟩

private theorem finite_pack (base : ℕ) {A B : Set ℕ}
    (hA : A.Finite) (hB : B.Finite) : (pack base A B).Finite :=
  (hA.prod hB).image _

private theorem zero_mem_pack {base : ℕ} {A B : Set ℕ}
    (hA : 0 ∈ A) (hB : 0 ∈ B) : 0 ∈ pack base A B :=
  ⟨(0, 0), ⟨hA, hB⟩, by simp [encode]⟩

/-- When the low digit cannot carry, both coordinates contribute independent
intersection conditions. The zero elements ensure neither coordinate is empty. -/
private theorem packed_good_iff {h H L base : ℕ} {A₁ A₂ B₁ B₂ : Set ℕ}
    (hH : 1 ≤ H) (hh : h ≤ H) (hbase : H * (L - 1) < base)
    (hA₁ : ∀ a ∈ A₁, a < L) (hA₂ : ∀ a ∈ A₂, a < L)
    (hzA₁ : 0 ∈ A₁) (hzA₂ : 0 ∈ A₂) (hzB₁ : 0 ∈ B₁) (hzB₂ : 0 ∈ B₂) :
    fold h (pack base A₁ B₁ ∩ pack base A₂ B₂) =
      fold h (pack base A₁ B₁) ∩ fold h (pack base A₂ B₂) ↔
      (fold h (A₁ ∩ A₂) = fold h A₁ ∩ fold h A₂) ∧
      (fold h (B₁ ∩ B₂) = fold h B₁ ∩ fold h B₂) := by
  have hbound (a : ℕ) (ha : a < L) : a < base := by
    calc
      a ≤ L - 1 := Nat.le_sub_one_of_lt ha
      _ = 1 * (L - 1) := (Nat.one_mul _).symm
      _ ≤ H * (L - 1) := Nat.mul_le_mul_right _ hH
      _ < base := hbase
  have hraw := pack_inter_pack (B₁ := B₁) (B₂ := B₂)
    (fun a ha => hbound a (hA₁ a ha)) (fun a ha => hbound a (hA₂ a ha))
  have hleft : ∀ x ∈ fold h (A₁ ∩ A₂), x < base :=
    fun x hx => fold_lt_base hh hbase (fun a ha => hA₁ a ha.1) hx
  have hzA : 0 ∈ fold h A₁ ∩ fold h A₂ :=
    ⟨zero_mem_fold hzA₁ h, zero_mem_fold hzA₂ h⟩
  have hzB : 0 ∈ fold h B₁ ∩ fold h B₂ :=
    ⟨zero_mem_fold hzB₁ h, zero_mem_fold hzB₂ h⟩
  constructor
  · intro heq
    have hprod := congrArg (fun S : Set ℕ => decode base '' S) heq
    rw [decode_fold_pack_inter hh hbase hA₁ hA₂, hraw, fold_pack,
      decode_pack hleft] at hprod
    constructor
    · refine Set.Subset.antisymm (fold_inter_subset h A₁ A₂) ?_
      intro x hx
      have hp : (x, 0) ∈ (fold h A₁ ∩ fold h A₂) ×ˢ (fold h B₁ ∩ fold h B₂) :=
        ⟨hx, hzB⟩
      rw [← hprod] at hp
      exact hp.1
    · refine Set.Subset.antisymm (fold_inter_subset h B₁ B₂) ?_
      intro x hx
      have hp : (0, x) ∈ (fold h A₁ ∩ fold h A₂) ×ˢ (fold h B₁ ∩ fold h B₂) :=
        ⟨hzA, hx⟩
      rw [← hprod] at hp
      exact hp.2
  · rintro ⟨hA, hB⟩
    rw [hraw, fold_pack, fold_pack, fold_pack,
      pack_inter_pack (fun x hx => fold_lt_base hh hbase hA₁ hx)
        (fun x hx => fold_lt_base hh hbase hA₂ hx),
      hA, hB]

/-- Each finite digit pair excludes exactly one positive fold length. -/
private theorem exists_digit_pair {d : ℕ} (hd : 2 ≤ d) :
    ∃ A B : Set ℕ, A.Finite ∧ B.Finite ∧ 0 ∈ A ∧ 0 ∈ B ∧
      ∀ h : ℕ, 0 < h → (fold h (A ∩ B) = fold h A ∩ fold h B ↔ h ≠ d) := by
  let S := digitSet d
  let A := insert (d + 1) S
  let B := insert (d * (d + 1)) S
  have hS : S.Finite := by
    unfold S digitSet
    exact ((Set.finite_singleton d).insert 0).union (Set.finite_Icc _ _)
  have hz : 0 ∈ S := Or.inl (Set.mem_insert_iff.mpr (Or.inl rfl))
  have hlt : d + 1 < d * (d + 1) := by
    have ht := Nat.mul_lt_mul_of_pos_right (show 1 < d by omega) (show 0 < d + 1 by omega)
    simpa only [Nat.one_mul] using ht
  have hInter : A ∩ B = S := by
    ext x
    change (x ∈ insert (d + 1) S ∧ x ∈ insert (d * (d + 1)) S) ↔ x ∈ S
    simp only [Set.mem_insert_iff]
    constructor
    · rintro ⟨rfl | hx, ht | hx'⟩
      · exact (ne_of_lt hlt ht).elim
      · exact hx'
      · exact hx
      · exact hx
    · intro hx
      exact ⟨Or.inr hx, Or.inr hx⟩
  refine ⟨A, B, hS.insert _, hS.insert _, Set.mem_insert_of_mem _ hz,
    Set.mem_insert_of_mem _ hz, ?_⟩
  intro h hh
  rw [hInter, eq_comm]
  exact fold_inter_eq_iff hd hh

/-- Encode all the exclusions among the first `n` lengths, with correctness
for every positive fold length up to `H`. -/
private theorem exists_high_pair (X : Set ℕ) (hX : 1 ∈ X) (H : ℕ) (hH : 1 ≤ H)
    (n : ℕ) :
    ∃ A B : Set ℕ, A.Finite ∧ B.Finite ∧ 0 ∈ A ∧ 0 ∈ B ∧
      ∀ h : ℕ, 0 < h → h ≤ H →
        (fold h (A ∩ B) = fold h A ∩ fold h B ↔ (h ≤ n → h ∈ X)) := by
  induction n with
  | zero =>
    refine ⟨{0}, {0}, Set.finite_singleton _, Set.finite_singleton _, rfl, rfl, ?_⟩
    intro h hh _
    simp [show ¬ h ≤ 0 by omega]
  | succ n ih =>
    obtain ⟨A, B, hA, hB, hzA, hzB, hgood⟩ := ih
    by_cases hdX : n + 1 ∈ X
    · refine ⟨A, B, hA, hB, hzA, hzB, ?_⟩
      intro h hh hhH
      rw [hgood h hh hhH]
      constructor
      · intro hprev hle
        by_cases hn : h ≤ n
        · exact hprev hn
        · have he : h = n + 1 := by omega
          simpa [he] using hdX
      · exact fun hnew hn => hnew (by omega)
    · have hd : 2 ≤ n + 1 := by
        by_contra hn
        have he : n + 1 = 1 := by omega
        exact hdX (he.symm ▸ hX)
      obtain ⟨C, D, hC, hD, hzC, hzD, hdigit⟩ := exists_digit_pair hd
      obtain ⟨u, hu⟩ := (hC.union hD).bddAbove
      let base := H * u + 1
      have hbase : H * ((u + 1) - 1) < base := by simp [base]
      have hcBound : ∀ c ∈ C, c < u + 1 :=
        fun c hc => Nat.lt_succ_of_le (hu (Or.inl hc))
      have hdBound : ∀ c ∈ D, c < u + 1 :=
        fun c hc => Nat.lt_succ_of_le (hu (Or.inr hc))
      refine ⟨pack base C A, pack base D B, finite_pack base hC hA, finite_pack base hD hB,
        zero_mem_pack hzC hzA, zero_mem_pack hzD hzB, ?_⟩
      intro h hh hhH
      rw [packed_good_iff hH hhH hbase hcBound hdBound hzC hzD hzA hzB,
        hdigit h hh, hgood h hh hhH]
      constructor
      · rintro ⟨hne, hprev⟩ hle
        exact hprev (by omega)
      · intro hnew
        refine ⟨?_, fun hle => hnew (by omega)⟩
        intro he
        exact hdX (he ▸ hnew (by omega))

private theorem dvd_of_mem_fold {base h x : ℕ} {A : Set ℕ}
    (hA : ∀ a ∈ A, base ∣ a) (hx : x ∈ fold h A) : base ∣ x := by
  obtain ⟨f, hf, rfl⟩ := hx
  exact Finset.dvd_sum fun i _ => hA (f i) (hf i)

private theorem low_inter (H : ℕ) (hH : 1 ≤ H) :
    ({0, 1} : Set ℕ) ∩ {0, H + 1} = {0} := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

private theorem low_good (H h : ℕ) (hH : 1 ≤ H) (hh : h ≤ H) :
    fold h (({0, 1} : Set ℕ) ∩ {0, H + 1}) =
      fold h {0, 1} ∩ fold h {0, H + 1} := by
  refine Set.Subset.antisymm (fold_inter_subset h _ _) ?_
  rintro x ⟨hxA, hxB⟩
  have hxle : x ≤ h := by
    simpa using le_mul_of_mem_fold hxA (m := 1) (fun a ha _ => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
      omega)
  have hdiv : H + 1 ∣ x := dvd_of_mem_fold (fun a ha => by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl
    · exact dvd_zero _
    · exact dvd_refl _) hxB
  have hx0 : x = 0 := by
    by_contra hn
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdiv
    omega
  rw [hx0, low_inter H hH]
  exact zero_mem_fold (A := {0}) rfl h

/-- Put the cutoff digit in the lowest position, so it supplies a single
witness for all fold lengths above `H`, even when higher digits can carry. -/
private theorem exists_pair_spectrum (X : Set ℕ) (hX : X.Finite)
    (hzero : 0 ∉ X) (hone : 1 ∈ X) :
    ∃ P R : Set ℕ, P.Finite ∧ R.Finite ∧ 0 ∈ P ∧ 0 ∈ R ∧
      X = {h | 0 < h ∧ fold h (P ∩ R) = fold h P ∩ fold h R} := by
  obtain ⟨H, hbound⟩ := hX.bddAbove
  have hH : 1 ≤ H := hbound hone
  obtain ⟨A, B, hA, hB, hzA, hzB, hgood⟩ := exists_high_pair X hone H hH H
  let C : Set ℕ := {0, 1}
  let D : Set ℕ := {0, H + 1}
  let base := H * (H + 1) + 1
  have hbase : H * ((H + 2) - 1) < base := by simp [base]
  have hbaseLarge : H + 1 < base := by
    have hle := Nat.mul_le_mul_right (H + 1) hH
    simp only [Nat.one_mul] at hle
    dsimp [base]
    omega
  have hcBound : ∀ c ∈ C, c < H + 2 := by
    intro c hc
    simp only [C, Set.mem_insert_iff, Set.mem_singleton_iff] at hc
    omega
  have hdBound : ∀ c ∈ D, c < H + 2 := by
    intro c hc
    simp only [D, Set.mem_insert_iff, Set.mem_singleton_iff] at hc
    omega
  have hzC : 0 ∈ C := Set.mem_insert _ _
  have hzD : 0 ∈ D := Set.mem_insert _ _
  let P := pack base C A
  let R := pack base D B
  have hzP : 0 ∈ P := zero_mem_pack hzC hzA
  have hzR : 0 ∈ R := zero_mem_pack hzD hzB
  have hcutoff (h : ℕ) (hh : H < h) :
      fold h (P ∩ R) ≠ fold h P ∩ fold h R := by
    have h1 : 1 ∈ P := ⟨(1, 0), ⟨Set.mem_insert_of_mem _ rfl, hzA⟩, by simp [encode]⟩
    have h2 : H + 1 ∈ R := ⟨(H + 1, 0), ⟨Set.mem_insert_of_mem _ rfl, hzB⟩, by simp [encode]⟩
    have hwP : H + 1 ∈ fold h P := by
      simpa using mul_mem_fold hzP h1 (show H + 1 ≤ h by omega)
    have hwR : H + 1 ∈ fold h R := by
      simpa using mul_mem_fold hzR h2 (j := 1) (show 1 ≤ h by omega)
    have hraw : P ∩ R = pack base ({0} : Set ℕ) (A ∩ B) := by
      change pack base C A ∩ pack base D B = _
      rw [pack_inter_pack (fun c hc => by have := hcBound c hc; omega)
        (fun c hc => by have := hdBound c hc; omega)]
      rw [show C ∩ D = {0} from low_inter H hH]
    have hall (x : ℕ) (hx : x ∈ P ∩ R) : base ∣ x := by
      rw [hraw] at hx
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := hx
      have ha : a = 0 := hab.1
      simp [encode, ha]
    intro heq
    have hw : H + 1 ∈ fold h (P ∩ R) := heq.symm ▸ (show H + 1 ∈ fold h P ∩ fold h R from ⟨hwP, hwR⟩)
    have hle := Nat.le_of_dvd (Nat.succ_pos H) (dvd_of_mem_fold hall hw)
    omega
  refine ⟨P, R, finite_pack base ((Set.finite_singleton 1).insert 0) hA,
    finite_pack base ((Set.finite_singleton (H + 1)).insert 0) hB, hzP, hzR, ?_⟩
  ext h
  change h ∈ X ↔ 0 < h ∧ fold h (P ∩ R) = fold h P ∩ fold h R
  by_cases hhH : h ≤ H
  · have hlow := packed_good_iff hH hhH hbase hcBound hdBound hzC hzD hzA hzB
    change (fold h (P ∩ R) = fold h P ∩ fold h R ↔ _) at hlow
    constructor
    · intro hx
      have hh : 0 < h := by
        by_contra hn
        have he : h = 0 := by omega
        exact hzero (he ▸ hx)
      exact ⟨hh, hlow.mpr ⟨low_good H h hH hhH, (hgood h hh hhH).mpr (fun _ => hx)⟩⟩
    · rintro ⟨hh, heq⟩
      exact (hgood h hh hhH).mp (hlow.mp heq).2 hhH
  · constructor
    · intro hx
      exact (hhH (hbound hx)).elim
    · rintro ⟨_, heq⟩
      exact (hcutoff h (by omega) heq).elim

/-- Every finite set of positive integers containing one is the exact
intersection spectrum of an infinite-range family of subsets of `ℕ`. -/
theorem result (X : Set ℕ) (hX : X.Finite)
    (hzero : 0 ∉ X) (hone : 1 ∈ X) (Q : Type*) [Infinite Q] :
    ∃ A : Q → Set ℕ, (Set.range A).Infinite ∧
      X = {h | 0 < h ∧ fold h (⋂ q, A q) = ⋂ q, fold h (A q)} := by
  obtain ⟨P, R, hP, hR, _, _, hspectrum⟩ := exists_pair_spectrum X hX hzero hone
  obtain ⟨A, hA, hinter, hfold⟩ := exists_infinite_family P R hP hR Q
  refine ⟨A, hA, ?_⟩
  rw [hspectrum]
  ext h
  simp only [Set.mem_ofPred_eq, hinter, hfold]

end D5.S3.Arith.Additive.NathansonProblem13FiniteSpectrum
