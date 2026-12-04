/- GID: D5/S3/Combinatorics/IntegerTilings/IntegerSignature
   generality: I
   mirror-B: D5/B/S3/Combinatorics/IntegerTilings/IntegerSignature
   mirror-E: none(waiver:symbolic-proof)
   anchors: []
   utility: kind=none
   digest: Characterize finite integer tiles by a compressed graph of difference valuations. -/
import D5.S3.Combinatorics.IntegerTilings.CRTWords
import D5.S3.Combinatorics.IntegerTilings.SignatureCompression

namespace BKT

open BKTCyclic DigitDeletion Finset Function
open D5.S3.Combinatorics.IntegerTilings.PowerOfTwoTile (Tiles)
open scoped BigOperators

abbrev Primes (k : ℕ) := k.primeFactors
abbrev Signature (k : ℕ) := Finset (Primes k → ℕ)
abbrev primeBase (k : ℕ) (p : Primes k) : ℕ := p

noncomputable def accepted (k : ℕ) (F : Signature k) : Prop :=
  k * (signatureGraph (primeBase k) (fun p => (depths F p).card) (ranks F)).indepNum =
    graphOrder (primeBase k) (fun p => (depths F p).card)

def intLabel (k : ℕ) (a b : ℤ) : Primes k → ℕ :=
  fun p => (a - b).natAbs.factorization p

noncomputable def integerSignature (k : ℕ) (S : Finset ℤ) : Signature k := by
  classical
  exact ((S.product S).filter fun x => x.1 ≠ x.2).image fun x => intLabel k x.1 x.2

theorem mem_integerSignature {k : ℕ} {S : Finset ℤ} {f : Primes k → ℕ} :
    f ∈ integerSignature k S ↔ ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ intLabel k a b = f := by
  classical
  simp only [integerSignature, mem_image, mem_filter]
  exact ⟨fun ⟨(a, b), ⟨hm, hne⟩, he⟩ =>
    ⟨a, (mem_product.mp hm).1, b, (mem_product.mp hm).2, hne, he⟩,
    fun ⟨a, ha, b, hb, hne, he⟩ => ⟨(a, b), ⟨mem_product.mpr ⟨ha, hb⟩, hne⟩, he⟩⟩

private theorem gcd_nonzero {N : ℕ} (hN : N ≠ 0) (z : ZMod N) : differenceGcd z ≠ 0 :=
  (Nat.gcd_pos_of_pos_right z.val (Nat.pos_of_ne_zero hN)).ne'

private theorem gcd_dvd_modulus {N : ℕ} (z : ZMod N) : differenceGcd z ∣ N :=
  Nat.gcd_dvd_right _ _

theorem gcd_intCast {N : ℕ} (hN : N ≠ 0) (a : ℤ) :
    differenceGcd (a : ZMod N) = a.natAbs.gcd N := by
  let : NeZero N := ⟨hN⟩
  have test (d : ℕ) (hd : d ∣ N) : d ∣ (a : ZMod N).val ↔ d ∣ a.natAbs := by
    let red := ZMod.castHom hd (ZMod d)
    have hred : red (a : ZMod N) = ((a : ZMod N).val : ZMod d) := by
      rw [ZMod.castHom_apply, ZMod.cast_eq_val]
    rw [← ZMod.natCast_eq_zero_iff, ← hred, map_intCast, ← Int.cast_zero, ZMod.intCast_eq_intCast_iff_dvd_sub, zero_sub, dvd_neg,
      ← Int.dvd_natAbs, Int.natCast_dvd_natCast]
  apply Nat.dvd_antisymm
  · have hd := gcd_dvd_modulus (a : ZMod N)
    exact Nat.dvd_gcd ((test _ hd).mp (Nat.gcd_dvd_left _ _)) hd
  · exact Nat.dvd_gcd ((test _ (Nat.gcd_dvd_right _ _)).mpr (Nat.gcd_dvd_left _ _))
      (Nat.gcd_dvd_right _ _)

private theorem factorization_gcd_cast {N : ℕ} (hN : N ≠ 0) {a b : ℤ} (hne : a ≠ b)
    (p : ℕ) :
    divisorLabel ((a : ZMod N) - (b : ZMod N)) p =
      min ((a - b).natAbs.factorization p) (N.factorization p) := by
  have hd : (a - b).natAbs ≠ 0 := by simp [Int.natAbs_eq_zero, sub_eq_zero, hne]
  rw [divisorLabel, ← Int.cast_sub, gcd_intCast hN, Nat.factorization_gcd hd hN]
  rfl

private def supportEquiv {k N : ℕ} (hk : k ≠ 0) (hN : N ≠ 0)
    (support : ∀ p : ℕ, p.Prime → (p ∣ N ↔ p ∣ k)) : Primes k ≃ Primes N where
  toFun p := ⟨p, by
    obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp p.property
    exact Nat.mem_primeFactors.mpr ⟨hp, (support p hp).mpr hd, hN⟩⟩
  invFun p := ⟨p, by
    obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp p.property
    exact Nat.mem_primeFactors.mpr ⟨hp, (support p hp).mp hd, hk⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def wordsAt {k N : ℕ} (hk : k ≠ 0) (hN : N ≠ 0)
    (support : ∀ p : ℕ, p.Prime → (p ∣ N ↔ p ∣ k)) :
    ZMod N ≃ Words (primeBase k) (fun p => N.factorization p) :=
  (crtWords hN).trans (Equiv.piCongrLeft
    (fun (p : Primes N) => Fin (N.factorization p) → Fin (p : ℕ))
    (supportEquiv hk hN support)).symm

private theorem wordsAt_prefix {k N : ℕ} (hk : k ≠ 0) (hN : N ≠ 0)
    (support : ∀ p : ℕ, p.Prime → (p ∣ N ↔ p ∣ k)) (x y : ZMod N) :
    prefixLengths (wordsAt hk hN support x) (wordsAt hk hN support y) =
      fun (p : Primes k) => divisorLabel (x - y) p :=
  funext fun p => crtWords_prefix hN x y (supportEquiv hk hN support p)

private theorem gcd_labels_iff {k N : ℕ} (hk : k ≠ 0) (hN : N ≠ 0)
    (support : ∀ p : ℕ, p.Prime → (p ∣ N ↔ p ∣ k)) (x y : ZMod N) :
    (fun p : Primes k => divisorLabel x p) = (fun p : Primes k => divisorLabel y p) ↔
      differenceGcd x = differenceGcd y := by
  refine ⟨fun h => ?_, fun h => by simp [divisorLabel, h]⟩
  apply Nat.factorization_inj (gcd_nonzero hN x) (gcd_nonzero hN y)
  ext p
  by_cases hp : p ∈ k.primeFactors
  · exact congrFun h ⟨p, hp⟩
  · have hz : N.factorization p = 0 := by
      by_contra hh
      have hm := Nat.support_factorization N ▸ Finsupp.mem_support_iff.mpr hh
      obtain ⟨hp', hd, _⟩ := Nat.mem_primeFactors.mp hm
      exact hp (Nat.mem_primeFactors.mpr ⟨hp', (support p hp').mp hd, hk⟩)
    have zero (z : ZMod N) : (differenceGcd z).factorization p = 0 := by
      apply Nat.eq_zero_of_le_zero
      simpa only [hz] using ((Nat.factorization_le_iff_dvd (gcd_nonzero hN z) hN).mpr
        (gcd_dvd_modulus z) p)
    rw [zero x, zero y]

theorem pullback_complement {S : Finset ℤ} {N : ℕ} {B : Finset (ZMod N)}
    (hB : Bijective fun x : S × B => ((x.1 : ℤ) : ZMod N) + x.2) :
    ∀ x : ℤ, ∃ s : ℤ, (s ∈ S ∧ ((x - s : ℤ) : ZMod N) ∈ B) ∧
      ∀ u : ℤ, (u ∈ S ∧ ((x - u : ℤ) : ZMod N) ∈ B) → u = s := by
  intro x
  obtain ⟨⟨a, b⟩, hab⟩ := hB.2 (x : ZMod N)
  change ((a : ℤ) : ZMod N) + b.val = (x : ZMod N) at hab
  refine ⟨a, ⟨a.property, ?_⟩, ?_⟩
  · rw [Int.cast_sub, ← hab, add_sub_cancel_left]
    exact b.property
  · rintro u ⟨hu, hb⟩
    have he := hB.1 (a₁ := (⟨u, hu⟩, ⟨_, hb⟩)) (a₂ := (a, b)) (by
      change (u : ZMod N) + ((x - u : ℤ) : ZMod N) = ((a : ℤ) : ZMod N) + b.val
      rw [Int.cast_sub, add_sub_cancel, hab])
    exact congrArg (fun x : S × B => (x.1 : ℤ)) he

private theorem enlarge {S : Finset ℤ} {N H : ℕ} (hN : N ≠ 0) (hk : S.card ≠ 0)
    {B : Finset (ZMod N)} (hB : Bijective fun x : S × B => ((x.1 : ℤ) : ZMod N) + x.2) :
    ∃ C : Finset (ZMod (N * S.card ^ H)),
      Bijective fun x : S × C => ((x.1 : ℤ) : ZMod (N * S.card ^ H)) + x.2 := by
  let T : Set ℤ := {t | (t : ZMod N) ∈ B}
  have hp : Periodic (fun t : ℤ => t ∈ T) (N : ℤ) := by
    intro x
    simp [T, Int.cast_add]
  have hp' : Periodic (fun t : ℤ => t ∈ T) ((N * S.card ^ H : ℕ) : ℤ) := by
    simpa [Nat.cast_mul, mul_comm] using hp.nat_mul (S.card ^ H)
  let : NeZero (N * S.card ^ H) := ⟨mul_ne_zero hN (pow_ne_zero _ hk)⟩
  obtain ⟨C, _, hC⟩ := factorization_of_periodic_complement hp' (pullback_complement hB)
  exact ⟨C, hC⟩

private theorem factor_iff_accepted {S : Finset ℤ} (hs : 1 < S.card)
    {N : ℕ} (hN : N ≠ 0) (support : ∀ p : ℕ, p.Prime → (p ∣ N ↔ p ∣ S.card))
    (bounded : ∀ f ∈ integerSignature S.card S, ∀ p, f p < N.factorization p) :
    (∃ B : Finset (ZMod N),
      Bijective fun x : S × B => ((x.1 : ℤ) : ZMod N) + x.2) ↔
        accepted S.card (integerSignature S.card S) := by
  classical
  let : NeZero N := ⟨hN⟩
  have hk : S.card ≠ 0 := by omega
  let base := primeBase S.card
  let height (p : Primes S.card) := N.factorization p
  let F := integerSignature S.card S
  let G := signatureGraph base height F
  let e := wordsAt hk hN support
  let red (a : ℤ) := (a : ZMod N)
  let A := S.image red
  have hsig {a b : ℤ} (ha : a ∈ S) (hb : b ∈ S) (hne : a ≠ b) :
      (fun p : Primes S.card => divisorLabel (red a - red b) p) = intLabel S.card a b := by
    have hmem : intLabel S.card a b ∈ F := mem_integerSignature.mpr ⟨a, ha, b, hb, hne, rfl⟩
    funext p
    exact (factorization_gcd_cast hN hne p).trans (min_eq_left (bounded _ hmem p).le)
  have hinj : Set.InjOn red (S : Set ℤ) := by
    intro a ha b hb hr
    by_contra hne
    have hmem : intLabel S.card a b ∈ F := mem_integerSignature.mpr ⟨a, ha, b, hb, hne, rfl⟩
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (show S.card ≠ 1 by omega)
    let q : Primes S.card := ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpd, hk⟩⟩
    have he := congrFun (hsig ha hb hne) q
    rw [hr, sub_self] at he
    have hz : divisorLabel (0 : ZMod N) p = N.factorization p := by
      simp [divisorLabel, differenceGcd, ZMod.val_zero]
    have hlt := bounded _ hmem q
    change divisorLabel (0 : ZMod N) p = intLabel S.card a b q at he
    rw [hz] at he
    exact (not_lt_of_ge he.le) hlt
  have hcard : A.card = S.card := card_image_of_injOn hinj
  have matchLabels (x y : ZMod N) :
      prefixLengths (e x) (e y) ∈ F ↔
        ∃ a a' : A, a ≠ a' ∧ differenceGcd (x - y) =
          differenceGcd ((a : ZMod N) - (a' : ZMod N)) := by
    rw [show prefixLengths (e x) (e y) = _ from wordsAt_prefix hk hN support x y,
      mem_integerSignature]
    constructor
    · rintro ⟨a, ha, b, hb, hne, hl⟩
      refine ⟨⟨red a, mem_image_of_mem red ha⟩, ⟨red b, mem_image_of_mem red hb⟩,
        fun h => hne (hinj ha hb (congrArg Subtype.val h)), ?_⟩
      exact (gcd_labels_iff hk hN support _ _).mp (hl.symm.trans (hsig ha hb hne).symm)
    · rintro ⟨u, v, hne, hg⟩
      obtain ⟨a, ha, hea⟩ := mem_image.mp u.property
      obtain ⟨b, hb, heb⟩ := mem_image.mp v.property
      have hab : a ≠ b := fun h => hne (Subtype.ext (hea.symm.trans (h ▸ heb)))
      refine ⟨a, ha, b, hb, hab, (hsig ha hb hab).symm.trans ?_⟩
      apply (gcd_labels_iff hk hN support _ _).mpr
      rw [hea, heb, hg]
  have compatible (B : Finset (ZMod N)) :
      ExcludesMatchingDifferences A B ↔ G.IsIndepSet (B.map e.toEmbedding : Finset _) := by
    constructor
    · intro h u hu v hv hne edge
      have hum := mem_map_equiv.mp hu
      have hvm := mem_map_equiv.mp hv
      have he : prefixLengths (e (e.symm u)) (e (e.symm v)) ∈ F := by
        simpa using edge.2
      obtain ⟨a, a', ha, hg⟩ := (matchLabels _ _).mp he
      exact h a a' ⟨e.symm u, hum⟩ ⟨e.symm v, hvm⟩ ha
        (fun h => hne (e.symm.injective (congrArg Subtype.val h))) hg.symm
    · intro h a a' b b' ha hb hg
      apply h (mem_map_of_mem _ b.property) (mem_map_of_mem _ b'.property)
        (fun he => hb (Subtype.ext (e.injective he)))
      exact ⟨fun he => hb (Subtype.ext (e.injective he)), (matchLabels _ _).mpr ⟨a, a', ha, hg.symm⟩⟩
  have compatible' (U : Finset (Words base height)) :
      ExcludesMatchingDifferences A (U.map e.symm.toEmbedding) ↔ G.IsIndepSet U := by
    have hm : (U.map e.symm.toEmbedding).map e.toEmbedding = U := by
      ext x
      simp only [mem_map_equiv, Equiv.symm_symm, Equiv.apply_symm_apply]
    rw [← hm]
    simpa only [hm] using compatible (U.map e.symm.toEmbedding)
  have horder : graphOrder base height = N := by
    rw [← ZMod.card N, Fintype.card_congr e, Fintype.card_pi]
    unfold graphOrder
    apply prod_congr rfl
    intro p _
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hcomp := compressed_acceptance base height F S.card
    (fun p => (Nat.prime_of_mem_primeFactors p.property).pos) bounded
  unfold accepted
  rw [← hcomp, horder]
  constructor
  · rintro ⟨B, hB⟩
    have hfac := (indexed_iff_factors_image red).mp hB
    have ⟨hprod, hexc⟩ := (factors_iff_card_and_excludes A B).mp hfac.2
    rw [hcard] at hprod
    obtain ⟨U, hU⟩ := G.exists_isNIndepSet_indepNum
    have hu := (compatible' U).mpr hU.isIndepSet
    have bound : S.card * G.indepNum ≤ N := by
      have hi : Injective (fun x : A × (U.map e.symm.toEmbedding) =>
          x.1.val + x.2.val) := by
        rintro ⟨a, b⟩ ⟨a', b'⟩ he
        change a.val + b.val = a'.val + b'.val at he
        by_cases ha : a = a'
        · subst a'
          exact Prod.ext rfl (Subtype.ext (add_left_cancel he))
        · have hb : b' ≠ b := fun hb => ha (Subtype.ext (add_right_cancel (hb ▸ he)))
          have hd : a.val - a'.val = b'.val - b.val := by
            apply (sub_eq_sub_iff_add_eq_add).mpr
            simpa [add_comm] using he
          exact (hu a a' b' b ha hb (congrArg differenceGcd hd)).elim
      have he := Fintype.card_le_of_injective _ hi
      rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, hcard,
        card_map, hU.card_eq, ZMod.card] at he
      exact he
    have lower := (compatible B).mp hexc |>.card_le_indepNum
    have hbc : B.card ≤ G.indepNum := by simpa using lower
    exact le_antisymm bound (hprod ▸ Nat.mul_le_mul_left _ hbc)
  · intro h
    obtain ⟨U, hU⟩ := G.exists_isNIndepSet_indepNum
    let B := U.map e.symm.toEmbedding
    refine ⟨B, (indexed_iff_factors_image red).mpr ⟨hinj,
      (factors_iff_card_and_excludes A B).mpr ⟨?_, (compatible' U).mpr hU.isIndepSet⟩⟩⟩
    simpa [B, hcard, hU.card_eq] using h

private theorem large_height {k N H : ℕ} (hk : k ≠ 0) (hN : N ≠ 0) (p : Primes k) :
    H ≤ (N * k ^ H).factorization p := by
  have hp := Nat.prime_of_mem_primeFactors p.property
  have hd : (p : ℕ) ∣ k := (Nat.mem_primeFactors.mp p.property).2.1
  exact (hp.pow_dvd_iff_le_factorization (mul_ne_zero hN (pow_ne_zero _ hk))).mp
    ((pow_dvd_pow_of_dvd hd H).trans (dvd_mul_left _ _))

theorem integer_tiles_iff_accepted (S : Finset ℤ) (hs : 1 < S.card) :
    Tiles S ↔ accepted S.card (integerSignature S.card S) := by
  classical
  have hk : S.card ≠ 0 := by omega
  let F := integerSignature S.card S
  let H := (univ : Finset (Primes S.card)).sup (fun p => F.sup (fun f => f p)) + 1
  have hH : 0 < H := Nat.succ_pos _
  have bound (f) (hf : f ∈ F) (p : Primes S.card) : f p < H :=
    Nat.lt_succ_of_le ((le_sup (f := fun f => f p) hf).trans (le_sup (f := fun q : Primes S.card => F.sup (fun g => g q)) (mem_univ p)))
  have support {N : ℕ} (h : ∀ p : ℕ, p.Prime → (p ∣ N ↔ p ∣ S.card)) :
      ∀ p : ℕ, p.Prime → (p ∣ N * S.card ^ H ↔ p ∣ S.card) := by
    intro p hp
    exact ⟨fun hd => (hp.dvd_mul.mp hd).elim (h p hp).mp hp.dvd_of_dvd_pow,
      fun hd => dvd_mul_of_dvd_right (hd.trans (dvd_pow_self _ hH.ne')) _⟩
  have ht (N : ℕ) (hN : N ≠ 0)
      (h : ∀ p : ℕ, p.Prime → (p ∣ N ↔ p ∣ S.card)) :=
    factor_iff_accepted hs (mul_ne_zero hN (pow_ne_zero H hk)) (support h)
      (fun f hf p => (bound f hf p).trans_le (large_height hk hN p))
  constructor
  · intro tiling
    obtain ⟨N, hN, hsupport, _, B, hB⟩ := Tiles.exists_prime_support_factorization tiling
    exact (ht N hN.ne' hsupport).mp (enlarge (H := H) hN.ne' hk hB)
  · intro h
    obtain ⟨B, hB⟩ := (ht S.card hk (fun _ _ => Iff.rfl)).mpr h
    exact tiles_of_cyclic_factorization hB

/-- The product with one digit beyond the largest occurring depth at each prime. -/
noncomputable def canonicalModulus (S : Finset ℤ) : ℕ :=
  ∏ p : Primes S.card, (p : ℕ) ^ ((integerSignature S.card S).sup (fun f => f p) + 1)

theorem integer_tiles_iff_canonical_factorization (S : Finset ℤ) (hs : 1 < S.card) :
    Tiles S ↔ ∃ B : Finset (ZMod (canonicalModulus S)),
      Bijective fun x : S × B => ((x.1 : ℤ) : ZMod (canonicalModulus S)) + x.2 := by
  classical
  let F := integerSignature S.card S
  let height (p : Primes S.card) := F.sup (fun f => f p) + 1
  let M := canonicalModulus S
  have hk : S.card ≠ 0 := by omega
  have hn (p : Primes S.card) (_ : p ∈ univ) : (p : ℕ) ^ height p ≠ 0 :=
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.property).ne_zero
  have hM : M ≠ 0 := prod_ne_zero_iff.mpr hn
  have fac (p : Primes S.card) : M.factorization p = height p := by
    rw [show M = ∏ q : Primes S.card, (q : ℕ) ^ height q from rfl,
      Nat.factorization_prod_apply hn, sum_eq_single p]
    · simp [(Nat.prime_of_mem_primeFactors p.property).factorization_pow]
    · intro q _ hq
      have hne : (q : ℕ) ≠ (p : ℕ) := fun h => hq (Subtype.ext h)
      simp [(Nat.prime_of_mem_primeFactors q.property).factorization_pow, hne.symm]
    · simp
  have support (p : ℕ) (hp : p.Prime) : p ∣ M ↔ p ∣ S.card := by
    constructor
    · intro hd
      by_contra hpk
      have hzero : M.factorization p = 0 := by
        rw [show M = ∏ q : Primes S.card, (q : ℕ) ^ height q from rfl,
          Nat.factorization_prod_apply hn]
        apply sum_eq_zero
        intro q _
        have hne : (q : ℕ) ≠ p := fun h => hpk (h ▸ (Nat.mem_primeFactors.mp q.property).2.1)
        simp [(Nat.prime_of_mem_primeFactors q.property).factorization_pow, hne.symm]
      have hpos := (hp.dvd_iff_one_le_factorization hM).mp hd
      omega
    · intro hd
      let q : Primes S.card := ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hd, hk⟩⟩
      apply (hp.dvd_iff_one_le_factorization hM).mpr
      change 1 ≤ M.factorization q
      rw [fac]
      exact Nat.succ_pos _
  exact (integer_tiles_iff_accepted S hs).trans
    (factor_iff_accepted hs hM support (fun f hf p => by
      rw [fac]
      exact Nat.lt_succ_of_le (le_sup (f := fun g => g p) hf))).symm

end BKT
