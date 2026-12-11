/- GID: D5/S3/Quantum/Dynamics/CompleteGraphProducts/FourCertificateSupport
   generality: I
   mirror-B: D5/B/S3/Quantum/Dynamics/CompleteGraphProducts/FourCertificateSupport
   mirror-E: none(waiver:kernel-checked-bezout-certificates)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Quantum/Dynamics/CompleteGraphProducts/FourCertificate.fourCertificateEvidence; instance=D5/S3/Quantum/Dynamics/CompleteGraphProducts/FourCertificateData/Sieve00.triple_2_2_2_5
   digest: Sparse reciprocal polynomial bridges for the arity-four certificate. -/

import D5.S3.Quantum.Dynamics.CompleteGraphProducts.FiniteCertificate
import D5.S3.Quantum.Dynamics.CompleteGraphProducts.FourFactorPolynomial
import Batteries.Tactic.OpenPrivate

/-! Sparse polynomials and exact modular certificate verification. -/

set_option autoImplicit false
open Polynomial

open private eq_of_eval_eq eval_ofCoeffList
  from D5.S3.Quantum.Dynamics.CompleteGraphProducts.FiniteCertificate
open private reverse_expand
  from D5.S3.Quantum.Dynamics.CompleteGraphProducts.FourFactorPolynomial

namespace D5.S3.Quantum.Dynamics.CompleteGraphProducts.FourCertificate

private def radix : ℕ := 2 ^ 38

/-- Unpack n ordinary digits and one final quotient. -/
def blockDigits : ℕ → ℕ → List ℕ
  | 0, x => [x]
  | n+1, x => x % radix :: blockDigits n (x / radix)

def blockSum : ℕ → ℕ → ℕ
  | 0, x => x
  | n+1, x => x % radix + blockSum n (x / radix)

theorem blockDigits_atOne (n x : ℕ) : Nat.ofDigits 1 (blockDigits n x) = blockSum n x := by
  induction n generalizing x with
  | zero => simp [blockDigits, blockSum]
  | succ n ih => simp [blockDigits, blockSum, ih]

theorem blockDigits_atRadix (n x : ℕ) : Nat.ofDigits radix (blockDigits n x) = x := by
  induction n generalizing x with
  | zero => simp [blockDigits]
  | succ n ih =>
    rw [blockDigits, Nat.ofDigits_cons, ih]
    exact Nat.mod_add_div x radix

def blockMask : ℕ → ℕ → ℕ
  | 0, cap => cap
  | n+1, cap => cap + radix * blockMask n cap

theorem blockSum_le (n x cap : ℕ) (hcap : cap < radix)
    (hfit : x &&& blockMask n cap = x) : blockSum n x ≤ (n+1) * cap := by
  induction n generalizing x with
  | zero =>
    change x &&& cap = x at hfit
    simpa [blockSum] using hfit.symm.le.trans Nat.and_le_right
  | succ n ih =>
    have hm := congrArg (· % radix) hfit
    have hd := congrArg (· / radix) hfit
    change (x &&& blockMask (n+1) cap) % radix = x % radix at hm
    change (x &&& blockMask (n+1) cap) / radix = x / radix at hd
    have hm' : (x % radix) &&& cap = x % radix := by
      rwa [show (x &&& blockMask (n+1) cap) % radix =
        (x % radix) &&& (blockMask (n+1) cap % radix) from Nat.and_mod_two_pow,
        blockMask, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hcap] at hm
    have hd' : (x / radix) &&& blockMask n cap = x / radix := by
      rwa [show (x &&& blockMask (n+1) cap) / radix =
        (x / radix) &&& (blockMask (n+1) cap / radix) from Nat.and_div_two_pow,
        blockMask, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hcap,
        zero_add] at hd
    have hhead : x % radix ≤ cap := hm'.symm.le.trans Nat.and_le_right
    change x % radix + blockSum n (x / radix) ≤ (n + 1 + 1) * cap
    rw [Nat.add_mul, one_mul, Nat.add_comm ((n + 1) * cap) cap]
    exact Nat.add_le_add hhead (ih (x / radix) hd')

/-- Leaves give base-radix digits. A branch adds the high polynomial shifted by n. -/
inductive Packed where
  | leaf (digits : ℕ)
  | branch (n : ℕ) (low high : Packed)

noncomputable def Packed.poly : Packed → ℕ[X]
  | .leaf digits => ofCoeffList (blockDigits 63 digits)
  | .branch n low high => low.poly + X ^ n * high.poly

def Packed.blocks : Packed → ℕ
  | .leaf _ => 1
  | .branch _ low high => low.blocks + high.blocks

def Packed.fits (cap : ℕ) : Packed → Bool
  | .leaf digits => decide (digits &&& blockMask 63 cap = digits)
  | .branch _ low high => low.fits cap && high.fits cap

def Packed.atRadix : Packed → ℕ
  | .leaf digits => digits
  | .branch n low high => low.atRadix + (high.atRadix <<< (38 * n))

theorem Packed.eval_one_le (value : Packed) (cap : ℕ) (hcap : cap < radix)
    (hfit : value.fits cap = true) : value.poly.eval 1 ≤ value.blocks * (64 * cap) := by
  induction value with
  | leaf digits =>
    change decide (digits &&& blockMask 63 cap = digits) = true at hfit
    change (ofCoeffList (blockDigits 63 digits)).eval 1 ≤ 1 * (64 * cap)
    rw [eval_ofCoeffList, blockDigits_atOne, one_mul]
    exact blockSum_le 63 digits cap hcap (of_decide_eq_true hfit)
  | branch n low high hl hh =>
    change (low.fits cap && high.fits cap) = true at hfit
    simp only [Bool.and_eq_true] at hfit
    simpa [Packed.poly, Packed.blocks, Nat.add_mul] using
      Nat.add_le_add (hl hfit.1) (hh hfit.2)

theorem Packed.eval_radix (value : Packed) : value.poly.eval radix = value.atRadix := by
  induction value with
  | leaf digits =>
    change (ofCoeffList (blockDigits 63 digits)).eval radix = digits
    rw [eval_ofCoeffList, blockDigits_atRadix]
  | branch n low high hl hh =>
    simp only [Packed.poly, Packed.atRadix, eval_add, eval_mul, eval_pow, eval_X, hl, hh]
    rw [Nat.shiftLeft_eq, radix, ← pow_mul, Nat.mul_comm (Packed.atRadix high)]

def spectrum : List ℕ → List (ℤ × ℕ)
  | [] => [(1, 1)]
  | a :: rest => (spectrum rest).flatMap
      (fun (e, w) => [((a : ℤ) * e, w), (-e, a * w)])

def shift (orders : List ℕ) : ℕ := orders.tail.prod

def stride (orders : List ℕ) : ℕ := (orders.map (· + 1)).foldl Nat.gcd 0

def topDegree (orders : List ℕ) : ℕ := (orders.prod + shift orders) / stride orders

def terms (orders : List ℕ) : List (ℕ × ℕ) :=
  (spectrum orders).map fun (e, w) => ((e + (shift orders : ℤ)).toNat / stride orders, w)

def reverseTerms (n : ℕ) (ts : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  ts.map fun (i, w) => (revAt n i, w)

noncomputable def sparsePoly (ts : List (ℕ × ℕ)) : ℕ[X] :=
  (ts.map fun (i, w) => monomial i w).sum

def sparseAtOne (ts : List (ℕ × ℕ)) : ℕ := (ts.map Prod.snd).sum

def sparseAtRadix (ts : List (ℕ × ℕ)) : ℕ :=
  (ts.map fun (i, w) => w <<< (38 * i)).sum

theorem sparse_eval_one (ts : List (ℕ × ℕ)) :
    (sparsePoly ts).eval 1 = sparseAtOne ts := by
  induction ts with
  | nil => simp [sparsePoly, sparseAtOne]
  | cons head tail ih =>
    rcases head with ⟨i, w⟩
    simpa [sparsePoly, sparseAtOne] using congrArg (w + ·) ih

theorem sparse_eval_radix (ts : List (ℕ × ℕ)) :
    (sparsePoly ts).eval radix = sparseAtRadix ts := by
  induction ts with
  | nil => simp [sparsePoly, sparseAtRadix]
  | cons head tail ih =>
    rcases head with ⟨i, w⟩
    change (monomial i w + sparsePoly tail).eval radix =
      (w <<< (38 * i)) + sparseAtRadix tail
    rw [eval_add, eval_monomial, ih, Nat.shiftLeft_eq, radix, ← pow_mul]

theorem sparse_reflect (n : ℕ) (ts : List (ℕ × ℕ)) :
    reflect n (sparsePoly ts) = sparsePoly (reverseTerms n ts) := by
  induction ts with
  | nil => simp [sparsePoly, reverseTerms]
  | cons head tail ih =>
    rcases head with ⟨i, w⟩
    simp [sparsePoly, reverseTerms] at ih ⊢
    rw [ih, ← C_mul_X_pow_eq_monomial, reflect_C_mul_X_pow,
      C_mul_X_pow_eq_monomial]

def sparseCoeff (ts : List (ℕ × ℕ)) (i : ℕ) : ℕ :=
  (ts.map fun (j, w) => if j = i then w else 0).sum

theorem sparse_coeff (ts : List (ℕ × ℕ)) (i : ℕ) :
    (sparsePoly ts).coeff i = sparseCoeff ts i := by
  induction ts with
  | nil => simp [sparsePoly, sparseCoeff]
  | cons head tail ih =>
    rcases head with ⟨j, w⟩
    change (monomial j w + sparsePoly tail).coeff i =
      (if j = i then w else 0) + sparseCoeff tail i
    simp only [coeff_add, coeff_monomial, ih]

theorem sparse_degree_monic (n : ℕ) (ts : List (ℕ × ℕ))
    (hbound : ts.all (fun term => decide (term.1 ≤ n)) = true)
    (hlead : sparseCoeff ts n = 1) :
    (sparsePoly ts).natDegree = n ∧ (sparsePoly ts).Monic := by
  have hdegree : (sparsePoly ts).natDegree ≤ n := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    rw [sparse_coeff, sparseCoeff, List.sum_eq_zero_iff_forall_eq_nat]
    intro c hc
    obtain ⟨⟨i, w⟩, hi, rfl⟩ := List.mem_map.mp hc
    have hin : i ≤ n := of_decide_eq_true ((List.all_eq_true.mp hbound) (i, w) hi)
    simp [ne_of_lt (hin.trans_lt hk)]
  have hcoeff : (sparsePoly ts).coeff n = 1 := (sparse_coeff ts n).trans hlead
  have h : (sparsePoly ts).natDegree = n :=
    natDegree_eq_of_le_of_coeff_ne_zero hdegree (by simp [hcoeff])
  exact ⟨h, by rwa [Monic, leadingCoeff, h]⟩

private def coefficientMask (p : ℕ) : ℕ := if p ≤ 32 then 31 else 1023

def check (p : ℕ) (left right : List (ℕ × ℕ)) (u v w : Packed) : Bool :=
  (u.fits (coefficientMask p) && v.fits (coefficientMask p) && w.fits 131071) &&
  (decide (u.blocks * (64 * coefficientMask p) * sparseAtOne left +
    v.blocks * (64 * coefficientMask p) * sparseAtOne right < radix) &&
   decide (1 + p * (w.blocks * (64 * 131071)) < radix)) &&
  decide (u.atRadix * sparseAtRadix left + v.atRadix * sparseAtRadix right =
    1 + p * w.atRadix)

theorem check_sound (p : ℕ) (left right : List (ℕ × ℕ)) (u v w : Packed)
    (cert : check p left right u v w = true) :
    IsCoprime ((sparsePoly left).map (Nat.castRingHom (ZMod p)))
      ((sparsePoly right).map (Nat.castRingHom (ZMod p))) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, ← Packed.eval_radix,
    ← sparse_eval_one, ← sparse_eval_radix] at cert
  have hcap : coefficientMask p < radix := by unfold coefficientMask; split <;> decide
  have hu := u.eval_one_le _ hcap cert.1.1.1.1
  have hv := v.eval_one_le _ hcap cert.1.1.1.2
  have hw := w.eval_one_le 131071 (by decide) cert.1.1.2
  let lhs := u.poly * sparsePoly left + v.poly * sparsePoly right
  let rhs : ℕ[X] := 1 + C p * w.poly
  have hl : lhs.eval 1 < radix := by
    simp only [lhs, eval_add, eval_mul]
    exact (Nat.add_le_add (Nat.mul_le_mul_right _ hu) (Nat.mul_le_mul_right _ hv)).trans_lt
      cert.1.2.1
  have hr : rhs.eval 1 < radix := by
    simp only [rhs, eval_add, eval_one, eval_mul, eval_C]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ hw) _).trans_lt cert.1.2.2
  have he : lhs = rhs := eq_of_eval_eq (base := radix) (by decide) hl hr
    (by simpa [lhs, rhs] using cert.2)
  let reduce := Polynomial.mapRingHom (Nat.castRingHom (ZMod p))
  have hr := congrArg reduce he
  have hc : reduce (C p) = 0 := by
    change (C p : ℕ[X]).map (Nat.castRingHom (ZMod p)) = 0
    rw [map_C]
    change C (p : ZMod p) = 0
    rw [ZMod.natCast_self, C_0]
  change reduce lhs = reduce rhs at hr
  simp only [lhs, rhs, map_add, map_mul, map_one, hc, zero_mul, add_zero] at hr
  exact ⟨reduce u.poly, reduce v.poly, hr⟩

noncomputable def numerator (orders : List ℕ) : ℤ[X] :=
  (sparsePoly (terms orders)).map (Nat.castRingHom ℤ)

theorem certify (orders : List ℕ) (p : ℕ) (u v w : Packed)
    (hdegree : (sparsePoly (terms orders)).natDegree = topDegree orders)
    (hmonic : (sparsePoly (terms orders)).Monic)
    (h : check p (terms orders) (reverseTerms (topDegree orders) (terms orders)) u v w = true) :
    IsCoprime ((numerator orders).map (Int.castRingHom (ZMod p)))
      ((numerator orders).reverse.map (Int.castRingHom (ZMod p))) := by
  have hcast : (Int.castRingHom (ZMod p)).comp (Nat.castRingHom ℤ) =
      Nat.castRingHom (ZMod p) := Subsingleton.elim _ _
  have hr : (numerator orders).reverse =
      (sparsePoly (reverseTerms (topDegree orders) (terms orders))).map
        (Nat.castRingHom ℤ) := by
    rw [numerator, reverse, hmonic.natDegree_map, hdegree, reflect_map, sparse_reflect]
  rw [hr, numerator, map_map, map_map, hcast]
  exact check_sound _ _ _ _ _ _ h


/-- The eight terms in the symbolic triple numerator. Repeated exponents
contribute separately to the coefficient sum. -/
def tripleTerms (a b c : ℕ) : List (ℕ × ℕ) :=
  [(CompleteGraphProducts.topDegree a b c, 1), (0, a), (b*c - a*c, b), (b*c - a*b, c),
    (b*c + c, a*b), (b*c + b, a*c), (b*c + a, b*c), (b*c - 1, a*b*c)]

private theorem triple_eq_sparse {a b c : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) :
    tripleNumerator a b c = (sparsePoly (tripleTerms a b c)).map (Nat.castRingHom ℤ) := by
  rw [tripleNumerator, numeratorNat_eq_terms ha hab hbc]
  congr 1
  simp only [tripleTerms, sparsePoly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, add_assoc]

def stretch (k : ℕ) (ts : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  ts.map fun (i, w) => (i*k, w)

def fourTerms (a b c d : ℕ) : List (ℕ × ℕ) :=
  let ts := tripleTerms a b c
  stretch d ts ++ ((reverseTerms (CompleteGraphProducts.topDegree a b c) ts).map
    fun (i, w) => (b*c*(d-a) + i, d*w))

private theorem sparse_stretch (k : ℕ) (ts : List (ℕ × ℕ)) :
    sparsePoly (stretch k ts) = expand ℕ k (sparsePoly ts) := by
  induction ts with
  | nil => simp [stretch, sparsePoly]
  | cons t ts ih =>
    rcases t with ⟨i, w⟩
    simp only [stretch, sparsePoly, List.map_cons, List.sum_cons, map_add, expand_monomial] at ih ⊢
    rw [ih]

private theorem sparse_shift_scale (n k : ℕ) (ts : List (ℕ × ℕ)) :
    sparsePoly (ts.map (fun (i,w) => (n + i, k*w))) =
      monomial n k * sparsePoly ts := by
  induction ts with
  | nil => simp [sparsePoly]
  | cons t ts ih =>
    rcases t with ⟨i, w⟩
    simp only [sparsePoly, List.map_cons, List.sum_cons, mul_add, monomial_mul_monomial] at ih ⊢
    rw [ih]

private theorem four_eq_sparse {a b c d : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) :
    fourNumerator a b c d = (sparsePoly (fourTerms a b c d)).map (Nat.castRingHom ℤ) := by
  have hd : (tripleNumerator a b c).natDegree = CompleteGraphProducts.topDegree a b c := by
    obtain ⟨hd, hm⟩ := numeratorNat_natDegree_monic ha hab hbc
    exact (hm.natDegree_map _).trans hd
  have hr : (tripleNumerator a b c).reverse =
      (sparsePoly (reverseTerms (CompleteGraphProducts.topDegree a b c) (tripleTerms a b c))).map
        (Nat.castRingHom ℤ) := by
    rw [reverse, hd, triple_eq_sparse ha hab hbc, reflect_map, sparse_reflect]
  rw [fourNumerator, hr, triple_eq_sparse ha hab hbc]
  simp only [fourTerms, sparsePoly, List.map_append, List.sum_append]
  change _ = (sparsePoly (stretch d (tripleTerms a b c)) +
    sparsePoly ((reverseTerms (CompleteGraphProducts.topDegree a b c) (tripleTerms a b c)).map
      fun (i,w) => (b*c*(d-a)+i,d*w))).map (Nat.castRingHom ℤ)
  rw [sparse_stretch, sparse_shift_scale, Polynomial.map_add, Polynomial.map_expand,
    Polynomial.map_mul, map_monomial, ← C_mul_X_pow_eq_monomial]
  rfl

private theorem sparse_perm {ts us : List (ℕ × ℕ)} (h : ts.Perm us) :
    sparsePoly ts = sparsePoly us :=
  (h.map _).sum_eq

private theorem reverse_bridge {P Q : ℤ[X]} {k : ℕ} (hk : 0 < k)
    (h : P = expand ℤ k Q) : P.reverse = expand ℤ k Q.reverse := by
  rw [h, reverse_expand _ k hk]

private theorem coprime_expand {P Q : ℤ[X]} {k p : ℕ} (hk : 0 < k)
    (h : P = expand ℤ k Q)
    (hc : IsCoprime (Q.map (Int.castRingHom (ZMod p)))
      (Q.reverse.map (Int.castRingHom (ZMod p)))) :
    IsCoprime (P.map (Int.castRingHom (ZMod p)))
      (P.reverse.map (Int.castRingHom (ZMod p))) := by
  rw [reverse_bridge hk h, h, Polynomial.map_expand, Polynomial.map_expand]
  exact hc.map (expand (ZMod p) k).toRingHom

/-- Stretch the compressed triple numerator and its integral reciprocal before
reducing modulo the certificate prime. -/
theorem triple_coprime {a b c p : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hk : 0 < stride [a,b,c])
    (ht : (tripleTerms a b c).Perm (stretch (stride [a,b,c]) (terms [a,b,c])))
    (hc : IsCoprime ((numerator [a,b,c]).map (Int.castRingHom (ZMod p)))
      ((numerator [a,b,c]).reverse.map (Int.castRingHom (ZMod p)))) :
    IsCoprime ((tripleNumerator a b c).map (Int.castRingHom (ZMod p)))
      ((tripleNumerator a b c).reverse.map (Int.castRingHom (ZMod p))) := by
  apply coprime_expand hk _ hc
  rw [triple_eq_sparse ha hab hbc, sparse_perm ht, sparse_stretch, Polynomial.map_expand, numerator]

/-- Stretch the compressed arity-four numerator and its integral reciprocal
before reduction. This also applies when the reduced reciprocal loses degree. -/
theorem four_coprime {a b c d p : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hk : 0 < stride [a,b,c,d])
    (ht : (fourTerms a b c d).Perm (stretch (stride [a,b,c,d]) (terms [a,b,c,d])))
    (hc : IsCoprime ((numerator [a,b,c,d]).map (Int.castRingHom (ZMod p)))
      ((numerator [a,b,c,d]).reverse.map (Int.castRingHom (ZMod p)))) :
    IsCoprime ((fourNumerator a b c d).map (Int.castRingHom (ZMod p)))
      ((fourNumerator a b c d).reverse.map (Int.castRingHom (ZMod p))) := by
  apply coprime_expand hk _ hc
  rw [four_eq_sparse ha hab hbc, sparse_perm ht, sparse_stretch, Polynomial.map_expand, numerator]

end D5.S3.Quantum.Dynamics.CompleteGraphProducts.FourCertificate

namespace D5.S3.Quantum.Dynamics.CompleteGraphProducts.FourCertificate

def TripleWitness (a b c p : ℕ) : Prop :=
  Nat.Prime p ∧ IsCoprime ((tripleNumerator a b c).map (Int.castRingHom (ZMod p)))
    ((tripleNumerator a b c).reverse.map (Int.castRingHom (ZMod p)))

def QuarticWitness (a b c d p : ℕ) : Prop :=
  Nat.Prime p ∧ IsCoprime ((fourNumerator a b c d).map (Int.castRingHom (ZMod p)))
    ((fourNumerator a b c d).reverse.map (Int.castRingHom (ZMod p)))

theorem checked_triple (a b c p : ℕ) (w : Packed × Packed × Packed)
    (horder : 2 ≤ a ∧ a ≤ b ∧ b ≤ c) (hp : Nat.Prime p)
    (hk : 0 < stride [a,b,c])
    (ht : (tripleTerms a b c).Perm (stretch (stride [a,b,c]) (terms [a,b,c])))
    (hb : (terms [a,b,c]).all (fun t => decide (t.1 ≤ topDegree [a,b,c])) = true)
    (hl : sparseCoeff (terms [a,b,c]) (topDegree [a,b,c]) = 1)
    (hw : check p (terms [a,b,c]) (reverseTerms (topDegree [a,b,c]) (terms [a,b,c]))
      w.1 w.2.1 w.2.2 = true) : TripleWitness a b c p := by
  obtain ⟨hd, hm⟩ := sparse_degree_monic _ _ hb hl
  exact ⟨hp, triple_coprime horder.1 horder.2.1 horder.2.2 hk ht
    (certify _ p w.1 w.2.1 w.2.2 hd hm hw)⟩

theorem checked_four (a b c d p : ℕ) (w : Packed × Packed × Packed)
    (horder : 2 ≤ a ∧ a ≤ b ∧ b ≤ c) (hp : Nat.Prime p)
    (hk : 0 < stride [a,b,c,d])
    (ht : (fourTerms a b c d).Perm (stretch (stride [a,b,c,d]) (terms [a,b,c,d])))
    (hb : (terms [a,b,c,d]).all (fun t => decide (t.1 ≤ topDegree [a,b,c,d])) = true)
    (hl : sparseCoeff (terms [a,b,c,d]) (topDegree [a,b,c,d]) = 1)
    (hw : check p (terms [a,b,c,d]) (reverseTerms (topDegree [a,b,c,d]) (terms [a,b,c,d]))
      w.1 w.2.1 w.2.2 = true) : QuarticWitness a b c d p := by
  obtain ⟨hd, hm⟩ := sparse_degree_monic _ _ hb hl
  exact ⟨hp, four_coprime horder.1 horder.2.1 horder.2.2 hk ht
    (certify _ p w.1 w.2.1 w.2.2 hd hm hw)⟩

/- Two consecutive coefficient lists, packed least significant bit first in
six-bit digits. The bit width is determined by the prime. The elaborator
constructs the carry-free integer quotient as a candidate. The kernel
validates the resulting three polynomials with `check`. -/
open Lean Meta Elab Term in
elab "bezoutCofactors% " "[" orders:num,* "]" prime:num nu:num nv:num
    "[" chunks:str,* "]" : term => do
  let orders := orders.getElems.toList.map (·.getNat)
  let p := prime.getNat
  let nu := nu.getNat
  let nv := nv.getNat
  let width := Nat.log2 (p - 1) + 1
  let mask := 2 ^ width - 1
  let mut buf := 0
  let mut bits := 0
  let mut coeffs := #[]
  for chunk in chunks.getElems do
    for c in chunk.getString.toList do
      let digit ←
        if 'A' ≤ c && c ≤ 'Z' then pure (c.toNat - 'A'.toNat)
        else if 'a' ≤ c && c ≤ 'z' then pure (26 + c.toNat - 'a'.toNat)
        else if '0' ≤ c && c ≤ '9' then pure (52 + c.toNat - '0'.toNat)
        else if c = '+' then pure 62
        else if c = '/' then pure 63
        else throwError "invalid coefficient digit"
      buf := buf + (digit <<< bits)
      bits := bits + 6
      while bits ≥ width && coeffs.size < nu + nv do
        coeffs := coeffs.push (buf &&& mask)
        buf := buf >>> width
        bits := bits - width
  if coeffs.size != nu + nv || nu == 0 || nv == 0 || bits ≥ 6 || buf != 0 then
    throwError "invalid coefficient payload length or padding"

  let pack (start count : Nat) : Array Nat := Id.run do
    let mut blocks := #[]
    for i in [:((count + 63) / 64)] do
      let mut word := 0
      for j in [:min 64 (count - 64*i)] do
        word := word + (coeffs[start + 64*i + j]! <<< (38*j))
      blocks := blocks.push word
    return blocks
  let atRadix (blocks : Array Nat) : Nat := Id.run do
    let mut value := 0
    for i in [:blocks.size] do
      value := value + (blocks[i]! <<< (38*64*i))
    return value
  let left := terms orders
  let right := reverseTerms (topDegree orders) left
  let u := pack 0 nu
  let v := pack nu nv
  let lhs := atRadix u * sparseAtRadix left + atRadix v * sparseAtRadix right
  if lhs == 0 || (lhs - 1) % p != 0 then throwError "invalid integer Bézout quotient"
  let mut quotient := (lhs - 1) / p
  let mut w := #[]
  let blockMask := 2 ^ (38*64) - 1
  repeat
    w := w.push (quotient &&& blockMask)
    quotient := quotient >>> (38*64)
    if quotient == 0 then break

  let rec tree (row : Array Nat) (i n : Nat) : TermElabM Expr := do
    if n ≤ 1 then
      return mkApp (mkConst ``Packed.leaf) (mkNatLit row[i]!)
    let half := n / 2
    let low ← tree row i half
    let high ← tree row (i + half) (n - half)
    return mkApp3 (mkConst ``Packed.branch) (mkNatLit (64*half)) low high
  let tail ← mkAppM ``Prod.mk #[← tree v 0 v.size, ← tree w 0 w.size]
  mkAppM ``Prod.mk #[← tree u 0 u.size, tail]

end D5.S3.Quantum.Dynamics.CompleteGraphProducts.FourCertificate
