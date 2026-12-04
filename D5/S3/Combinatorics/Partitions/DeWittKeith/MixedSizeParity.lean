/- GID: D5/S3/Combinatorics/Partitions/DeWittKeith/MixedSizeParity
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Partitions/DeWittKeith/MixedSizeParity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A norm representation parity controls the unrefined two-size partition total. -/

import D5.S3.Combinatorics.Partitions.DeWittKeith.EvenRank

/-!
# Mixed-size partitions and representations by x² + 2y²

At weight 2M with M odd, place the odd size first. Halve its multiplicity
and the other size. Swapping the resulting rows when both sizes are odd,
then swapping the factors within the surviving rows, leaves one fixed point
for each positive representation of M by x² + 2y².

Conjugation pairs the odd-rank partitions with mixed sizes with those of
equal size parity. The mixed-size even-rank partitions themselves occur in
conjugate pairs, so the same norm count controls the odd-rank congruence.
-/

namespace D5.S3.Combinatorics.Partitions.DeWittKeith

private abbrev MixedSizes (N : ℕ) :=
  {x : AtWeight N // x.val.a % 2 ≠ x.val.b % 2}

private structure RowPair (N : ℕ) where
  a : ℕ
  m : ℕ
  b : ℕ
  k : ℕ
  ha : 0 < a
  hm : 0 < m
  hb : 0 < b
  hk : 0 < k
  haOdd : a % 2 = 1
  hbEven : b % 2 = 0
  weight : a * m + b * k = N

private theorem RowPair.ext_fields {N} {x y : RowPair N}
    (ha : x.a = y.a) (hm : x.m = y.m) (hb : x.b = y.b) (hk : x.k = y.k) : x = y := by
  cases x
  cases y
  cases ha
  cases hm
  cases hb
  cases hk
  rfl

private def orientMixed {N : ℕ} (x : MixedSizes N) : RowPair N :=
  if ha : x.val.val.a % 2 = 1 then
    ⟨x.val.val.a, x.val.val.m, x.val.val.b, x.val.val.k,
      x.val.val.b_pos.trans x.val.val.size_lt, x.val.val.m_pos, x.val.val.b_pos, x.val.val.k_pos,
      ha, by have h := x.property; omega, x.val.property⟩
  else
    ⟨x.val.val.b, x.val.val.k, x.val.val.a, x.val.val.m,
      x.val.val.b_pos, x.val.val.k_pos, x.val.val.b_pos.trans x.val.val.size_lt, x.val.val.m_pos,
      by have h := x.property; omega, by omega, by
        rw [Nat.add_comm]
        exact x.val.property⟩

private def sortMixed {N : ℕ} (x : RowPair N) : MixedSizes N :=
  if h : x.b < x.a then
    ⟨⟨⟨x.a, x.b, x.m, x.k, h, x.hb, x.hm, x.hk⟩, x.weight⟩, by simp [x.haOdd, x.hbEven]⟩
  else
    have hn : x.a ≠ x.b := by
      intro he
      have ha := x.haOdd
      rw [he, x.hbEven] at ha
      contradiction
    ⟨⟨⟨x.b, x.a, x.k, x.m, by omega, x.ha, x.hk, x.hm⟩, by
      unfold Partition.weight
      rw [Nat.add_comm, x.weight]⟩, by simp [x.haOdd, x.hbEven]⟩

private def mixedEquiv (N : ℕ) : MixedSizes N ≃ RowPair N where
  toFun := orientMixed
  invFun := sortMixed
  left_inv x := by
    have hl := x.val.val.size_lt
    have hp := x.property
    unfold orientMixed
    split
    · apply Subtype.ext
      apply Subtype.ext
      ext <;> simp [sortMixed, hl]
    · have hn : ¬ x.val.val.a < x.val.val.b := by omega
      apply Subtype.ext
      apply Subtype.ext
      ext <;> simp [sortMixed, hn]
  right_inv x := by
    unfold sortMixed
    split
    · apply RowPair.ext_fields <;> simp [orientMixed, x.haOdd]
    · apply RowPair.ext_fields <;> simp [orientMixed, x.hbEven]

private theorem card_involution_modEq {α : Type*} [Finite α] (f : α → α)
    (hf : Function.Involutive f) :
    Nat.card α ≡ Nat.card (Function.fixedPoints f) [MOD 2] := by
  classical
  let := Fintype.ofFinite α
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let g : Function.End α := f
  have hp : g ^ (2 ^ 1) = 1 := by
    funext x
    change f (f x) = x
    exact hf x
  have h := Equiv.Perm.card_fixedPoints_modEq (p := 2) (n := 1) hp
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at h
  exact h

private theorem card_even_of_involution {α : Type*} [Fintype α] (f : α → α)
    (hf : Function.Involutive f) (hn : ∀ x, f x ≠ x) : Fintype.card α % 2 = 0 := by
  have : IsEmpty (Function.fixedPoints f) := ⟨fun x => hn x.val x.property⟩
  have h := card_involution_modEq f hf
  rw [Nat.card_eq_fintype_card, Nat.card_of_isEmpty] at h
  exact h

private def conjugateWeight {N : ℕ} (x : AtWeight N) : AtWeight N :=
  ⟨x.val.conjugate, x.val.weight_conjugate.trans x.property⟩

private theorem conjugateWeight_involutive {N : ℕ} :
    Function.Involutive (@conjugateWeight N) :=
  fun x => Subtype.ext (Partition.conjugate_involutive x.val)

private theorem conjugateWeight_ne {N : ℕ} (hN : N % 4 = 2) (x : AtWeight N) :
    conjugateWeight x ≠ x := by
  intro he
  have ha : x.val.m + x.val.k = x.val.a :=
    congrArg (fun y : AtWeight N => y.val.a) he
  have hb : x.val.m = x.val.b :=
    congrArg (fun y : AtWeight N => y.val.b) he
  have hw : x.val.a * x.val.m + x.val.b * x.val.k = N := x.property
  rw [← ha, ← hb] at hw
  have hsq : (x.val.m + x.val.k) ^ 2 = N + x.val.k ^ 2 := by
    calc
      _ = ((x.val.m + x.val.k) * x.val.m + x.val.m * x.val.k) + x.val.k ^ 2 := by ring
      _ = _ := congrArg (· + x.val.k ^ 2) hw
  have hm (a : ℕ) : a ^ 2 % 4 = 0 ∨ a ^ 2 % 4 = 1 := by
    rw [pow_two, Nat.mul_mod a a 4]
    have hr := Nat.mod_lt a (by decide : 0 < 4)
    interval_cases (a % 4) <;> decide
  have h := congrArg (· % 4) hsq
  rw [Nat.add_mod, hN] at h
  rcases hm (x.val.m + x.val.k) with h₁ | h₁ <;>
    rcases hm x.val.k with h₂ | h₂ <;> omega

private theorem rank_parity_conjugate {N : ℕ} (x : AtWeight N) :
    (conjugateWeight x).val.rankTwo % 2 = x.val.rankTwo % 2 := by
  change x.val.conjugate.rankTwo % 2 = x.val.rankTwo % 2
  rw [x.val.rankTwo_conjugate]
  omega

private theorem mixed_conjugate_iff {N : ℕ} (x : AtWeight N) :
    (conjugateWeight x).val.a % 2 ≠ (conjugateWeight x).val.b % 2 ↔
      x.val.k % 2 = 1 := by
  change (x.val.m + x.val.k) % 2 ≠ x.val.m % 2 ↔ _
  omega

private theorem mixed_rank_iff (x : Partition) :
    (x.a % 2 ≠ x.b % 2) ↔ (x.rankTwo % 2 = 0 ↔ x.k % 2 = 1) := by
  simp only [Partition.rankTwo]
  omega

private abbrev MixedEven (N : ℕ) := {x : MixedSizes N // x.val.val.rankTwo % 2 = 0}
private abbrev MixedOdd (N : ℕ) := {x : MixedSizes N // x.val.val.rankTwo % 2 ≠ 0}
private abbrev OddRank (N : ℕ) := {x : AtWeight N // x.val.rankTwo % 2 ≠ 0}

private def conjugateMixedEven {N : ℕ} (x : MixedEven N) : MixedEven N :=
  ⟨⟨conjugateWeight x.val.val, (mixed_conjugate_iff _).mpr
    (((mixed_rank_iff _).mp x.val.property).mp x.property)⟩,
    (rank_parity_conjugate _).trans x.property⟩

private theorem mixedOdd_even {N : ℕ} (hN : N % 4 = 2)
    (ht : Fintype.card (MixedSizes N) % 2 = 0) :
    Fintype.card (MixedOdd N) % 2 = 0 := by
  classical
  have he : Fintype.card (MixedEven N) % 2 = 0 := by
    apply card_even_of_involution conjugateMixedEven
    · intro x
      exact Subtype.ext (Subtype.ext (conjugateWeight_involutive x.val.val))
    · intro x hx
      exact conjugateWeight_ne hN x.val.val
        (congrArg (fun y : MixedEven N => y.val.val) hx)
  have hsplit := Fintype.card_congr (Equiv.sumCompl (fun x : MixedSizes N => x.val.val.rankTwo % 2 = 0))
  change Fintype.card (MixedEven N ⊕ MixedOdd N) = Fintype.card (MixedSizes N) at hsplit
  rw [Fintype.card_sum] at hsplit
  omega

private def conjugateOdd {N : ℕ} (x : OddRank N) : OddRank N :=
  ⟨conjugateWeight x.val, (rank_parity_conjugate x.val).symm ▸ x.property⟩

private theorem conjugateOdd_involutive {N : ℕ} :
    Function.Involutive (@conjugateOdd N) :=
  fun x => Subtype.ext (conjugateWeight_involutive x.val)

private def conjugateOddEquiv {N : ℕ} :
    {x : OddRank N // x.val.val.a % 2 = x.val.val.b % 2} ≃ MixedOdd N where
  toFun x := by
    let y := conjugateOdd x.val
    refine ⟨⟨y.val, (mixed_conjugate_iff x.val.val).mpr ?_⟩, y.property⟩
    by_contra hn
    have hiff : x.val.val.val.rankTwo % 2 = 0 ↔ x.val.val.val.k % 2 = 1 :=
      ⟨fun he => (x.val.property he).elim, fun hk => (hn hk).elim⟩
    exact ((mixed_rank_iff _).mpr hiff) x.property
  invFun x := by
    let y := conjugateOdd ⟨x.val.val, x.property⟩
    refine ⟨y, ?_⟩
    by_contra hn
    exact x.property
      (((mixed_rank_iff _).mp x.val.property).mpr ((mixed_conjugate_iff x.val.val).mp hn))
  left_inv x := by
    apply Subtype.ext
    exact conjugateOdd_involutive x.val
  right_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    exact conjugateWeight_involutive x.val.val

private theorem oddRank_mod_four {N : ℕ} (hN : N % 4 = 2)
    (hmixed : Fintype.card (MixedSizes N) % 2 = 0) :
    Fintype.card (OddRank N) % 4 = 0 := by
  classical
  let e : {x : OddRank N // x.val.val.a % 2 ≠ x.val.val.b % 2} ≃ MixedOdd N :=
    { toFun := fun x => ⟨⟨x.val.val, x.property⟩, x.val.property⟩
      invFun := fun x => ⟨⟨x.val.val, x.property⟩, x.val.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hc := Fintype.card_congr ((Equiv.sumCompl
    (fun x : OddRank N => x.val.val.a % 2 = x.val.val.b % 2)).symm.trans
      (Equiv.sumCongr conjugateOddEquiv e))
  rw [Fintype.card_sum] at hc
  have h := mixedOdd_even hN hmixed
  omega

/-- Positive representations by the quadratic form `x² + 2y²`. -/
def NormRep (M : ℕ) := {xy : ℕ × ℕ // 0 < xy.1 ∧ 0 < xy.2 ∧ xy.1 ^ 2 + 2 * xy.2 ^ 2 = M}

instance (M : ℕ) : Finite (NormRep M) :=
  Finite.of_injective (fun x : NormRep M =>
    let h := x.property.2.2
    ((⟨x.val.1, by nlinarith [x.property.1]⟩, ⟨x.val.2, by nlinarith [x.property.2.1]⟩) :
      Fin (M + 1) × Fin (M + 1))) (by
    intro x y he
    exact Subtype.ext (Prod.ext (congrArg (fun z => z.1.val) he)
      (congrArg (fun z => z.2.val) he)))

private structure HalfRows (M : ℕ) where
  a : ℕ
  u : ℕ
  b : ℕ
  v : ℕ
  ha : 0 < a
  hu : 0 < u
  hb : 0 < b
  hv : 0 < v
  haOdd : a % 2 = 1
  weight : a * u + b * v = M
  deriving DecidableEq

private theorem HalfRows.ext_fields {M} {x y : HalfRows M}
    (ha : x.a = y.a) (hu : x.u = y.u) (hb : x.b = y.b) (hv : x.v = y.v) : x = y := by
  cases x
  cases y
  cases ha
  cases hu
  cases hb
  cases hv
  rfl

private theorem RowPair.mult_even {M : ℕ} (x : RowPair (2 * M)) : x.m % 2 = 0 := by
  have h := congrArg (· % 2) x.weight
  rw [Nat.add_mod, Nat.mul_mod x.a x.m, Nat.mul_mod x.b x.k, x.haOdd, x.hbEven] at h
  simpa using h

private def halfRowsEquiv (M : ℕ) : RowPair (2 * M) ≃ HalfRows M where
  toFun x := by
    have hb : x.b = 2 * (x.b / 2) := by have := x.hbEven; omega
    have hm : x.m = 2 * (x.m / 2) := by have := x.mult_even; omega
    refine ⟨x.a, x.m / 2, x.b / 2, x.k, x.ha, ?_, ?_, x.hk, x.haOdd, ?_⟩
    · have := x.hm
      omega
    · have := x.hb
      omega
    · have hw := x.weight
      conv at hw => lhs; rw [hm, hb]
      have hr : x.a * (2 * (x.m / 2)) + 2 * (x.b / 2) * x.k =
          2 * (x.a * (x.m / 2) + (x.b / 2) * x.k) := by ring
      rw [hr] at hw
      omega
  invFun x :=
    ⟨x.a, 2 * x.u, 2 * x.b, x.v, x.ha, by have := x.hu; omega, by have := x.hb; omega,
      x.hv, x.haOdd, by omega, by
        calc
          _ = 2 * (x.a * x.u + x.b * x.v) := by ring
          _ = 2 * M := congrArg (2 * ·) x.weight⟩
  left_inv x := by
    have hm := x.mult_even
    have hb := x.hbEven
    exact RowPair.ext_fields rfl (by dsimp; omega) (by dsimp; omega) rfl
  right_inv x := by
    exact HalfRows.ext_fields rfl (by dsimp; omega) (by dsimp; omega) rfl

private def HalfRows.swapRows {M : ℕ} (x : HalfRows M) : HalfRows M :=
  if h : x.b % 2 = 1 then
    ⟨x.b, x.v, x.a, x.u, x.hb, x.hv, x.ha, x.hu, h, (add_comm _ _).trans x.weight⟩
  else x

private theorem HalfRows.swapRows_involutive {M : ℕ} : Function.Involutive (@HalfRows.swapRows M) := by
  intro x
  unfold HalfRows.swapRows
  split
  · simp [x.haOdd]
  · simp_all

private theorem HalfRows.swapRows_fixed {M : ℕ} (hM : M % 2 = 1) (x : HalfRows M) :
    x.swapRows = x ↔ x.b % 2 = 0 := by
  unfold HalfRows.swapRows
  split
  · rename_i hb
    refine ⟨fun he => ?_, by omega⟩
    have ha : x.b = x.a := congrArg HalfRows.a he
    have hu : x.v = x.u := congrArg HalfRows.u he
    have hw := congrArg (· % 2) x.weight
    rw [ha, hu, ← two_mul, Nat.mul_mod_right, hM] at hw
    contradiction
  · rename_i h
    have : x.b % 2 = 0 := by omega
    simp [this]

private abbrev EvenSecond (M : ℕ) := {x : HalfRows M // x.b % 2 = 0}

private theorem HalfRows.u_odd {M : ℕ} (hM : M % 2 = 1) (x : EvenSecond M) :
    x.val.u % 2 = 1 := by
  have hw := congrArg (· % 2) x.val.weight
  rw [Nat.add_mod, Nat.mul_mod x.val.a x.val.u, Nat.mul_mod x.val.b x.val.v,
    x.val.haOdd, x.property, hM] at hw
  simpa using hw

private def swapFactors {M : ℕ} (hM : M % 2 = 1) (x : EvenSecond M) : EvenSecond M :=
  let t := x.val
  if t.a ≠ t.u then
    ⟨⟨t.u, t.a, t.b, t.v, t.hu, t.ha, t.hb, t.hv, HalfRows.u_odd hM x, by
      rw [Nat.mul_comm t.u t.a, t.weight]⟩, x.property⟩
  else
    ⟨⟨t.a, t.u, 2 * t.v, t.b / 2, t.ha, t.hu, by have := t.hv; omega, by
      have := t.hb
      have : t.b % 2 = 0 := x.property
      omega, t.haOdd, by
        have hb : t.b = 2 * (t.b / 2) := by have : t.b % 2 = 0 := x.property; omega
        calc
          _ = t.a * t.u + (2 * (t.b / 2)) * t.v := by ring
          _ = M := by conv_lhs => rw [← hb]; exact t.weight⟩, by change (2 * t.v) % 2 = 0; omega⟩

private theorem swapFactors_involutive {M : ℕ} (hM : M % 2 = 1) :
    Function.Involutive (swapFactors hM) := by
  intro x
  have hb := x.property
  by_cases h : x.val.a = x.val.u
  · simp only [swapFactors, h, ne_eq, not_true_eq_false, ↓reduceIte]
    exact Subtype.ext (HalfRows.ext_fields h.symm rfl (by dsimp; omega) (by dsimp; omega))
  · have h' := Ne.symm h
    simp only [swapFactors, ite_eq_left h, ite_eq_left h']

private theorem swapFactors_fixed {M : ℕ} (hM : M % 2 = 1) (x : EvenSecond M) :
    swapFactors hM x = x ↔ x.val.a = x.val.u ∧ x.val.b = 2 * x.val.v := by
  dsimp only [swapFactors]
  split
  · rename_i h
    refine ⟨fun he => ?_, fun he => (h he.1).elim⟩
    exact (h (congrArg (fun x : EvenSecond M => x.val.a) he).symm).elim
  · rename_i h
    push Not at h
    refine ⟨fun he => ⟨h, (congrArg (fun x : EvenSecond M => x.val.b) he).symm⟩, ?_⟩
    rintro ⟨_, hb⟩
    exact Subtype.ext (HalfRows.ext_fields rfl rfl hb.symm (by dsimp; omega))

private def fixedFactorsEquiv {M : ℕ} (hM : M % 2 = 1) :
    Function.fixedPoints (swapFactors hM) ≃ NormRep M where
  toFun x := by
    have h := (swapFactors_fixed hM x.val).mp x.property
    have hw := x.val.val.weight
    rw [← h.1, h.2] at hw
    exact ⟨(x.val.val.a, x.val.val.v), x.val.val.ha, x.val.val.hv,
      by simpa only [pow_two, Nat.mul_assoc] using hw⟩
  invFun x := by
    have h := x.property.2.2
    have ha : x.val.1 % 2 = 1 := by
      have hw := congrArg (· % 2) h
      rw [Nat.add_mod, Nat.mul_mod_right, add_zero, Nat.mod_mod, pow_two,
        Nat.mul_mod x.val.1 x.val.1, hM] at hw
      by_contra hn
      have hzero : x.val.1 % 2 = 0 := by omega
      simp [hzero] at hw
    refine ⟨⟨⟨x.val.1, x.val.1, 2 * x.val.2, x.val.2, x.property.1, x.property.1,
      by have := x.property.2.1; omega, x.property.2.1, ha, ?_⟩, by change (2 * x.val.2) % 2 = 0; omega⟩, ?_⟩
    · simpa only [pow_two, Nat.mul_assoc] using h
    · exact (swapFactors_fixed hM _).mpr ⟨rfl, rfl⟩
  left_inv x := by
    have h := (swapFactors_fixed hM x.val).mp x.property
    exact Subtype.ext (Subtype.ext (HalfRows.ext_fields rfl h.1 h.2.symm rfl))
  right_inv x := Subtype.ext rfl

private theorem mixedSizes_modEq_normRep {M : ℕ} (hM : M % 2 = 1) :
    Fintype.card (MixedSizes (2 * M)) ≡ Nat.card (NormRep M) [MOD 2] := by
  let e := (mixedEquiv (2 * M)).trans (halfRowsEquiv M)
  have : Finite (HalfRows M) := Finite.of_equiv _ e
  have hcard := Nat.card_congr e
  rw [Nat.card_eq_fintype_card] at hcard
  have h1 := card_involution_modEq HalfRows.swapRows HalfRows.swapRows_involutive (α := HalfRows M)
  let ef : Function.fixedPoints (@HalfRows.swapRows M) ≃ EvenSecond M :=
    Equiv.subtypeEquivRight (HalfRows.swapRows_fixed hM)
  rw [Nat.card_congr ef] at h1
  have h2 := card_involution_modEq (swapFactors hM) (swapFactors_involutive hM)
  rw [Nat.card_congr (fixedFactorsEquiv hM)] at h2
  rw [hcard]
  exact h1.trans h2

/-- The proposed rank's odd count is divisible by four if the norm count is even. -/
private theorem rankTwo_odd_subtype_mod_four_of_normRep {M : ℕ}
    (hM : M % 2 = 1) (hrep : Nat.card (NormRep M) % 2 = 0) :
    Fintype.card (OddRank (2 * M)) % 4 = 0 := by
  have hm := mixedSizes_modEq_normRep hM
  change Fintype.card (MixedSizes (2 * M)) % 2 = Nat.card (NormRep M) % 2 at hm
  exact oddRank_mod_four (by omega) (hm.trans hrep)

/-- The total is divisible by four if the norm count is even and the even-rank count is divisible by four. -/
theorem total_mod_four_of_normRep {M : ℕ}
    (hM : M % 2 = 1) (hrep : Nat.card (NormRep M) % 2 = 0)
    (he : rankCount (2 * M) Partition.rankTwo 0 % 4 = 0) :
    Fintype.card (AtWeight (2 * M)) % 4 = 0 := by
  classical
  have ho := rankTwo_odd_subtype_mod_four_of_normRep hM hrep
  have hsplit := Fintype.card_congr (Equiv.sumCompl
    (fun x : AtWeight (2 * M) => x.val.rankTwo % 2 = 0))
  rw [Fintype.card_sum] at hsplit
  change rankCount (2 * M) Partition.rankTwo 0 + Fintype.card (OddRank (2 * M)) =
    Fintype.card (AtWeight (2 * M)) at hsplit
  omega

end D5.S3.Combinatorics.Partitions.DeWittKeith
