/- GID: D5/S3/Combinatorics/Graph/Chromatic/EaglesStar/Coloring
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Chromatic/EaglesStar/Coloring
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Maps, lit/eagles2022hchromatic]
   utility: none
   digest: Labeled star homomorphism sums lift through ordinary monomials to unique rational power-sum coordinates. -/

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Fintype.Perm
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Labeled star homomorphism sums lift through ordinary monomials to unique rational power-sum coordinates. -/

set_option Elab.async false

namespace D5.S3.Combinatorics.Graph.Chromatic.EaglesStar

open Finset MvPolynomial
open scoped BigOperators

noncomputable section

variable {σ : Type*}

def exponentDegree (d : σ →₀ ℕ) : ℕ := d.sum fun _ a => a

def exponentParts (d : σ →₀ ℕ) : Multiset ℕ := d.support.val.map d

@[simp] theorem exponentParts_card (d : σ →₀ ℕ) :
    (exponentParts d).card = d.support.card := by simp [exponentParts]

@[simp] theorem exponentParts_sum (d : σ →₀ ℕ) :
    (exponentParts d).sum = exponentDegree d := rfl

theorem exponentParts_pos (d : σ →₀ ℕ) {k : ℕ} (hk : k ∈ exponentParts d) :
    0 < k := by
  obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hk
  exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)

variable [Fintype σ] [DecidableEq σ]

omit [Fintype σ] in
private theorem parts_of_sym {n : ℕ} (s : Sym σ n) :
    (Nat.Partition.ofSym s).parts = exponentParts (Sym.equivNatSum σ n s).1 := by
  let d := (Sym.equivNatSum σ n s).1
  have hd : d.toMultiset = s.1 := by
    have h := Sym.coe_equivNatSum_symm_apply (α := σ) (n := n)
      (Sym.equivNatSum σ n s)
    simpa using h.symm
  change s.1.dedup.map s.1.count = d.support.val.map d
  rw [← hd]
  simp [Finsupp.toFinset_toMultiset, ← Multiset.toFinset_val]

abbrev Shape (σ : Type*) (n : ℕ) (p : n.Partition) :=
  {d : σ →₀ ℕ // exponentDegree d = n ∧ exponentParts d = p.parts}

private def symShapeEquiv {n : ℕ} (p : n.Partition) :
    {s : Sym σ n // Nat.Partition.ofSym s = p} ≃ Shape σ n p :=

    { toFun := fun ⟨s, hs⟩ =>
        ⟨(Sym.equivNatSum σ n s).1, (Sym.equivNatSum σ n s).2,
          (parts_of_sym s).symm.trans (congrArg Nat.Partition.parts hs)⟩
      invFun := fun ⟨d, hn, hp⟩ =>
        ⟨(Sym.equivNatSum σ n).symm ⟨d, hn⟩, Nat.Partition.ext (by
          rw [parts_of_sym, Equiv.apply_symm_apply]
          exact hp)⟩
      left_inv := fun s => Subtype.ext (Equiv.symm_apply_apply _ s.1)
      right_inv := fun d => by
        apply Subtype.ext
        exact congrArg (fun x => x.1)
          (Equiv.apply_symm_apply (Sym.equivNatSum σ n) ⟨d.1, d.2.1⟩) }

instance {n : ℕ} (p : n.Partition) : Fintype (Shape σ n p) :=
  Fintype.ofEquiv _ (symShapeEquiv p)

theorem msymm_eq_sum {n : ℕ} (p : n.Partition) :
    msymm σ ℚ p = ∑ d : Shape σ n p, monomial d.1 1 := by
  rw [msymm]
  let e := symShapeEquiv (σ := σ) p
  apply Fintype.sum_equiv e
  intro s
  change (s.1.1.map (X (R := ℚ))).prod = monomial (e s).1 1
  have hd : (e s).1.toMultiset = s.1.1 := by
    change ((Sym.equivNatSum σ n s.1).1).toMultiset = _
    have h := Sym.coe_equivNatSum_symm_apply (α := σ) (n := n) (Sym.equivNatSum σ n s.1)
    simpa using h.symm
  rw [← hd, Finsupp.toMultiset_apply]
  change (Multiset.mapAddMonoidHom (X (R := ℚ))
    (∑ i ∈ (e s).1.support, (e s).1 i • ({i} : Multiset σ))).prod = _
  rw [map_sum]
  rw [Multiset.prod_sum]
  simp only [Multiset.mapAddMonoidHom_apply, Multiset.map_nsmul, Multiset.map_singleton,
    Multiset.prod_nsmul, Multiset.prod_singleton]
  rw [prod_X_pow]
  congr 2
  ext i
  by_cases hi : i ∈ (e s).1.support
  · simp [Finsupp.indicator_apply, hi]
  · simp [Finsupp.indicator_apply, hi, Finsupp.notMem_support_iff.mp hi]

theorem coeff_msymm {n : ℕ} (p : n.Partition) (d : σ →₀ ℕ) :
    (msymm σ ℚ p).coeff d =
      if exponentDegree d = n ∧ exponentParts d = p.parts then 1 else 0 := by
  classical
  rw [msymm_eq_sum, MvPolynomial.coeff_sum]
  split_ifs with h
  · let x : {a : σ →₀ ℕ // exponentDegree a = n ∧ exponentParts a = p.parts} := ⟨d, h⟩
    rw [Finset.sum_eq_single x]
    · simp [x, MvPolynomial.coeff_monomial]
    · intro b _ hbx
      simp [MvPolynomial.coeff_monomial, show d ≠ b.1 from
        fun he => hbx (Subtype.ext he.symm), eq_comm]
    · simp
  · apply Finset.sum_eq_zero
    intro b _
    have hb : d ≠ b.1 := fun h' => h (h' ▸ b.2)
    simp [MvPolynomial.coeff_monomial, Ne.symm hb]

theorem parts_card_le_degree {n : ℕ} (p : n.Partition) : p.parts.card ≤ n := by
  have haux (l : Multiset ℕ) (h : ∀ k ∈ l, 0 < k) : l.card ≤ l.sum := by
    induction l using Multiset.induction_on with
    | empty => simp
    | cons a l ih =>
      simp only [Multiset.card_cons, Multiset.sum_cons]
      have ha := h a (Multiset.mem_cons_self _ _)
      have hl := ih (fun k hk => h k (Multiset.mem_cons_of_mem hk))
      omega
  exact (haux p.parts fun _ hk => p.parts_pos hk).trans_eq p.parts_sum

/-- Pad a partition by zero exponents in a variable alphabet large enough for its length. -/
def representative {n m : ℕ} (p : n.Partition) (_h : p.parts.card ≤ m) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i =>
    if hi : i.val < p.parts.toList.length then p.parts.toList[i.val] else 0

theorem representative_parts {n m : ℕ} (p : n.Partition) (h : p.parts.card ≤ m) :
    exponentParts (representative p h) = p.parts := by
  classical
  let l := p.parts.toList
  have hl : l.length ≤ m := by simpa [l] using h
  let e : Fin l.length ↪ Fin m := Fin.castLEEmb hl
  let d := representative p h
  have hd (i : Fin m) : d i = if hi : i.val < l.length then l[i.val] else 0 := rfl
  have hsupport : d.support = Finset.univ.map e := by
    ext i
    simp only [Finsupp.mem_support_iff, hd, Finset.mem_map, Finset.mem_univ, true_and]
    split_ifs with hi
    · have hp : l[i.val] ∈ p.parts := by
        rw [← Multiset.coe_toList p.parts]
        exact List.getElem_mem hi
      exact iff_of_true (p.parts_pos hp).ne' ⟨⟨i.val, hi⟩, rfl⟩
    · refine iff_of_false (by simp) ?_
      rintro ⟨j, rfl⟩
      exact hi j.isLt
  change d.support.val.map d = _
  rw [hsupport]
  simp only [Finset.map_val, Multiset.map_coe, Finset.val_univ_fin, List.map_map]
  have he : d ∘ e = l.get := by
    funext i
    rw [Function.comp_apply, hd]
    exact dite_eq_left i.isLt
  rw [he, ← List.ofFn_eq_map, List.ofFn_get]
  exact Multiset.coe_toList p.parts

theorem representative_degree {n m : ℕ} (p : n.Partition) (h : p.parts.card ≤ m) :
    exponentDegree (representative p h) = n := by
  rw [← exponentParts_sum, representative_parts, p.parts_sum]

omit [DecidableEq σ] in
private theorem fullExponents_eq {d e : σ →₀ ℕ} (h : exponentParts d = exponentParts e) :
    Finset.univ.val.map d = Finset.univ.val.map e := by
  classical
  have hsplit (a : σ →₀ ℕ) :
      Finset.univ.val.map a = exponentParts a +
        Multiset.replicate (Fintype.card σ - a.support.card) 0 := by
    have hs : Finset.univ.filter (fun i => a i ≠ 0) = a.support := by
      ext i
      simp [Finsupp.mem_support_iff]
    let z := Finset.univ.filter (fun i => ¬ a i ≠ 0)
    have hsplit := Multiset.filter_add_not (fun i : σ => a i ≠ 0) (Finset.univ : Finset σ).val
    change (Finset.univ.filter (fun i => a i ≠ 0)).val + z.val = _ at hsplit
    rw [hs] at hsplit
    have hz := congrArg Multiset.card hsplit
    simp only [Multiset.card_add, ← Finset.card_def, Finset.card_univ] at hz
    have hzc : z.card = Fintype.card σ - a.support.card := by omega
    rw [← hsplit, Multiset.map_add]
    congr 1
    rw [← hzc, Finset.card_def, ← Multiset.card_map (f := a) (s := z.val)]
    apply Multiset.eq_replicate_card.mpr
    intro i hi
    obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.mp hi
    exact not_ne_iff.mp (Finset.mem_filter.mp hj).2
  have hcard := congrArg Multiset.card h
  simp only [exponentParts_card] at hcard
  rw [hsplit, hsplit, h, hcard]

theorem exists_perm_exponent {d e : σ →₀ ℕ} (h : exponentParts d = exponentParts e) :
    ∃ π : Equiv.Perm σ, ∀ i, e (π i) = d i := by
  classical
  have hcount (a : σ →₀ ℕ) (k : ℕ) :
      (Finset.univ.val.map a).count k = Fintype.card {i // a i = k} := by
    rw [Multiset.count_map, Fintype.card_subtype]
    congr 1
    ext i
    simp [eq_comm]
  have hc (k : ℕ) : Fintype.card {i // d i = k} = Fintype.card {i // e i = k} := by
    rw [← hcount, ← hcount, fullExponents_eq h]
  exact ⟨Equiv.ofFiberEquiv (fun k => Fintype.equivOfCardEq (hc k)),
    Equiv.ofFiberEquiv_map _⟩

theorem coeff_same_parts (P : MvPolynomial σ ℚ) (hP : P.IsSymmetric)
    {d e : σ →₀ ℕ} (h : exponentParts d = exponentParts e) : P.coeff d = P.coeff e := by
  obtain ⟨π, hπ⟩ := exists_perm_exponent h
  have he : d.mapDomain π = e := by
    ext i
    obtain ⟨x, rfl⟩ := π.surjective i
    rw [Finsupp.mapDomain_apply_of_injective π.injective, hπ]
  rw [← he, ← hP π]
  rw [MvPolynomial.coeff_rename_mapDomain _ π.injective, hP π]

/-- Degree-`n` monomial coordinates extracted from (L) variables and extended by zero. -/
def monomialCoordinates {n L : ℕ} (P : MvPolynomial (Fin L) ℚ) (p : n.Partition) : ℚ :=
  if h : p.parts.card ≤ L then P.coeff (representative p h) else 0

def ofMonomialCoordinates {n : ℕ} (a : n.Partition → ℚ) (σ : Type*) [Fintype σ]
    [DecidableEq σ] : MvPolynomial σ ℚ :=
  ∑ p, C (a p) * msymm σ ℚ p

theorem coeff_ofMonomialCoordinates {n : ℕ} (a : n.Partition → ℚ)
    (d : σ →₀ ℕ) :
    (ofMonomialCoordinates a σ).coeff d =
      if h : exponentDegree d = n then
        a ⟨exponentParts d, exponentParts_pos d, (exponentParts_sum d).trans h⟩ else 0 := by
  classical
  unfold ofMonomialCoordinates
  simp only [MvPolynomial.coeff_sum, coeff_C_mul, coeff_msymm]
  split_ifs with h
  · let p : n.Partition :=
      ⟨exponentParts d, exponentParts_pos d, (exponentParts_sum d).trans h⟩
    rw [Finset.sum_eq_single p]
    · simp [p, h]
    · intro q _ hn
      have hp : exponentParts d ≠ q.parts := fun he => hn (Nat.Partition.ext he.symm)
      simp [hp]
    · simp
  · simp [h]

/-- A finite symmetric polynomial supported in degree `n` is recovered from
its ordinary monomial coordinates at the original alphabet. -/
theorem ofMonomialCoordinates_eq {n L : ℕ} (P : MvPolynomial (Fin L) ℚ)
    (hP : P.IsSymmetric)
    (hdegree : ∀ d, exponentDegree d ≠ n → P.coeff d = 0) :
    ofMonomialCoordinates (monomialCoordinates (n := n) P) (Fin L) = P := by
  ext d
  rw [coeff_ofMonomialCoordinates]
  split_ifs with h
  · let p : n.Partition :=
      ⟨exponentParts d, exponentParts_pos d, (exponentParts_sum d).trans h⟩
    have hp : p.parts.card ≤ L := by
      simpa [p] using (Finset.card_le_univ d.support)
    rw [show (⟨exponentParts d, exponentParts_pos d,
      (exponentParts_sum d).trans h⟩ : n.Partition) = p from rfl]
    rw [monomialCoordinates, dite_eq_left hp]
    exact coeff_same_parts P hP (representative_parts p hp)
  · exact (hdegree d h).symm

/-- Extend the labeling sum by preserving ordinary monomial coefficients. -/
def liftPolynomial {n L : ℕ} (P : MvPolynomial (Fin L) ℚ) (σ : Type*) [Fintype σ]
    [DecidableEq σ] : MvPolynomial σ ℚ :=
  ofMonomialCoordinates (monomialCoordinates (n := n) P) σ

theorem monomialCoordinates_lift {n L m : ℕ} (P : MvPolynomial (Fin L) ℚ)
    (p : n.Partition) (h : p.parts.card ≤ m) :
    (liftPolynomial (n := n) P (Fin m)).coeff (representative p h) =
      monomialCoordinates P p := by
  rw [liftPolynomial, coeff_ofMonomialCoordinates, dite_eq_left (representative_degree p h)]
  apply congrArg (monomialCoordinates P)
  apply Nat.Partition.ext
  exact representative_parts p h

end

end D5.S3.Combinatorics.Graph.Chromatic.EaglesStar

namespace D5.S3.Combinatorics.Graph.Chromatic.EaglesStar

open Finset MvPolynomial
open scoped BigOperators

noncomputable section

variable {V : Type*} [Fintype V]

/-- The star on `l + 1` vertices, with center zero. -/
def star (l : ℕ) : SimpleGraph (Fin (l + 1)) :=
  (⊤ : SimpleGraph Bool).comap fun i => decide (i = 0)

/-- The paper's finite sum uses every graph homomorphism and every labeling. -/
def finiteLabelSum {L : ℕ} (G : SimpleGraph V) (H : SimpleGraph (Fin L)) :
    MvPolynomial (Fin L) ℚ := by
  classical
  letI := Fintype.ofFinite (G →g H)
  exact ∑ f : G →g H, ∑ π : Equiv.Perm (Fin L), ∏ v, X (π (f v))

theorem finiteLabelSum_symmetric {L : ℕ} (G : SimpleGraph V) (H : SimpleGraph (Fin L)) :
    (finiteLabelSum G H).IsSymmetric := by
  classical
  intro e
  let := Fintype.ofFinite (G →g H)
  unfold finiteLabelSum
  simp only [map_sum, map_prod, rename_X]
  refine Finset.sum_congr rfl fun f _ => ?_
  exact Fintype.sum_equiv
    (Equiv.mulLeft (G := Equiv.Perm (Fin L)) e)
    _ _ (fun π => rfl)

theorem monomial_term_degree {L : ℕ} (f : V → Fin L) (d : Fin L →₀ ℕ)
    (hd : exponentDegree d ≠ Fintype.card V) :
    (∏ v, (X (f v) : MvPolynomial (Fin L) ℚ)).coeff d = 0 := by
  classical
  let e : Fin L →₀ ℕ := ∑ v, Finsupp.single (f v) 1
  have he : exponentDegree e = Fintype.card V := by
    unfold exponentDegree
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    simp only [e, Finsupp.finsetSum_apply]
    rw [Finset.sum_comm]
    simp [Finsupp.single_apply]
  have hprod : (∏ v, (X (f v) : MvPolynomial (Fin L) ℚ)) = monomial e 1 := by
    change _ = monomial (∑ v, Finsupp.single (f v) 1) 1
    rw [monomial_sum_one]
    rfl
  rw [hprod, MvPolynomial.coeff_monomial]
  have hne : e ≠ d := fun h => hd (h ▸ he)
  exact ite_eq_right hne

theorem finiteLabelSum_degree {L : ℕ} (G : SimpleGraph V) (H : SimpleGraph (Fin L))
    (d : Fin L →₀ ℕ) (h : exponentDegree d ≠ Fintype.card V) :
    (finiteLabelSum G H).coeff d = 0 := by
  classical
  let := Fintype.ofFinite (G →g H)
  unfold finiteLabelSum
  simp only [MvPolynomial.coeff_sum]
  apply Finset.sum_eq_zero
  intro f _
  apply Finset.sum_eq_zero
  intro π _
  exact monomial_term_degree (fun v => π (f v)) d h

/-- Evaluation of the ordinary monomial lift in any finite variable alphabet. -/
def chromatic {L : ℕ} (G : SimpleGraph V) (H : SimpleGraph (Fin L))
    (σ : Type*) [Fintype σ] [DecidableEq σ] : MvPolynomial σ ℚ :=
  liftPolynomial (n := Fintype.card V) (finiteLabelSum G H) σ

theorem chromatic_at_target {L : ℕ} (G : SimpleGraph V) (H : SimpleGraph (Fin L)) :
    chromatic G H (Fin L) = finiteLabelSum G H :=
  ofMonomialCoordinates_eq _ (finiteLabelSum_symmetric G H) (finiteLabelSum_degree G H)

theorem chromatic_coeff {L m : ℕ} (G : SimpleGraph V) (H : SimpleGraph (Fin L))
    (p : (Fintype.card V).Partition) (h : p.parts.card ≤ m) :
    (chromatic G H (Fin m)).coeff (representative p h) =
      monomialCoordinates (finiteLabelSum G H) p :=
  monomialCoordinates_lift _ p h

theorem chromatic_zero_of_no_bipartition (G : SimpleGraph V) (l : ℕ)
    (hG : ¬ Nonempty (G →g (⊤ : SimpleGraph Bool)))
    (σ : Type*) [Fintype σ] [DecidableEq σ] :
    chromatic G (star l) σ = 0 := by
  classical
  have hhom : IsEmpty (G →g star l) := ⟨fun f => hG ⟨{
    toFun := fun v => decide (f v = 0)
    map_rel' := fun h => f.map_rel' h }⟩⟩
  have hsum : finiteLabelSum G (star l) = 0 := by
    unfold finiteLabelSum
    simp
  simp [chromatic, hsum, liftPolynomial, ofMonomialCoordinates, monomialCoordinates]

end

end D5.S3.Combinatorics.Graph.Chromatic.EaglesStar

namespace D5.S3.Combinatorics.Graph.Chromatic.EaglesStar

open Finset MvPolynomial
open scoped BigOperators

noncomputable section

variable {ι σ : Type*} [Fintype ι] [Fintype σ] [DecidableEq σ]

def weightedExponent (w : ι → ℕ) (f : ι → σ) : σ →₀ ℕ :=
  ∑ i, Finsupp.single (f i) (w i)

theorem weightedExponent_degree (w : ι → ℕ) (f : ι → σ) :
    exponentDegree (weightedExponent w f) = ∑ i, w i := by
  classical
  unfold exponentDegree weightedExponent
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  simp only [Finsupp.finsetSum_apply]
  rw [Finset.sum_comm]
  simp [Finsupp.single_apply]

omit [Fintype σ] in
theorem weightedExponent_support (w : ι → ℕ) (hw : ∀ i, 0 < w i) (f : ι → σ) :
    (weightedExponent w f).support = Finset.univ.image f := by
  classical
  ext j
  rw [Finsupp.mem_support_iff, Finset.mem_image]
  simp only [mem_univ, true_and]
  constructor
  · contrapose!
    intro h
    simp [weightedExponent, Finsupp.finsetSum_apply, h]
  · rintro ⟨i, rfl⟩ h
    have hle : w i ≤ weightedExponent w f (f i) := by
      simp only [weightedExponent, Finsupp.finsetSum_apply]
      simpa using (Finset.single_le_sum (s := univ)
        (f := fun j => (Finsupp.single (f j) (w j) : σ →₀ ℕ) (f i))
        (fun j _ => Nat.zero_le _) (mem_univ i))
    exact (Nat.ne_of_gt ((hw i).trans_le hle)) h

omit [Fintype σ] in
theorem weightedExponent_parts_of_injective (w : ι → ℕ) (hw : ∀ i, 0 < w i)
    (f : ι → σ) (hf : Function.Injective f) :
    exponentParts (weightedExponent w f) = Finset.univ.val.map w := by
  classical
  have hval (i : ι) : weightedExponent w f (f i) = w i := by
    simp [weightedExponent, Finsupp.finsetSum_apply, Finsupp.single_apply, hf.eq_iff]
  unfold exponentParts
  rw [weightedExponent_support w hw]
  let e : ι ↪ σ := ⟨f, hf⟩
  change Multiset.map _ (Finset.univ.image (e : ι → σ)).val = _
  rw [← Finset.map_eq_image, Finset.map_val, Multiset.map_map]
  congr 1
  exact funext hval

omit [Fintype σ] [DecidableEq σ] in
theorem weightedExponent_relabel {τ : Type*} (w : ι → ℕ)
    (f : ι → σ) (e : σ → τ) :
    (weightedExponent w f).mapDomain e = weightedExponent w (e ∘ f) := by
  change (Finsupp.mapDomain.addMonoidHom e) (∑ i, Finsupp.single (f i) (w i)) = _
  simp [weightedExponent]

omit [DecidableEq σ] in
theorem prod_psum_eq_assignments [DecidableEq ι] (w : ι → ℕ) :
    (∏ i, psum σ ℚ (w i)) =
      ∑ f : ι → σ, monomial (weightedExponent w f) 1 := by
  classical
  simp only [psum, Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro f _
  simp_rw [X_pow_eq_monomial]
  rw [weightedExponent, monomial_sum_one]

def partWeight {n : ℕ} (p : n.Partition) (i : Fin p.parts.toList.length) : ℕ :=
  p.parts.toList.get i

theorem partWeight_pos {n : ℕ} (p : n.Partition) (i : Fin p.parts.toList.length) :
    0 < partWeight p i := by
  apply p.parts_pos
  rw [← Multiset.coe_toList p.parts]
  exact List.getElem_mem i.isLt

theorem partWeight_parts {n : ℕ} (p : n.Partition) :
    Finset.univ.val.map (partWeight p) = p.parts := by
  simp only [Finset.val_univ_fin, Multiset.map_coe]
  rw [← List.ofFn_eq_map]
  change (↑(List.ofFn p.parts.toList.get) : Multiset ℕ) = _
  rw [List.ofFn_get]
  exact Multiset.coe_toList p.parts

omit [DecidableEq σ] in
theorem psumPart_eq_assignments {n : ℕ} (p : n.Partition) :
    psumPart σ ℚ p =
      ∑ f : Fin p.parts.toList.length → σ, monomial (weightedExponent (partWeight p) f) 1 := by
  rw [← prod_psum_eq_assignments]
  unfold psumPart
  conv_lhs => rw [← partWeight_parts p, Multiset.map_map]
  rfl

private theorem assignment_degree {n : ℕ} (p : n.Partition)
    (f : Fin p.parts.toList.length → σ) :
    exponentDegree (weightedExponent (partWeight p) f) = n := by
  rw [weightedExponent_degree]
  change (Finset.univ.val.map (partWeight p)).sum = n
  rw [partWeight_parts, p.parts_sum]

theorem psumPart_degree {n : ℕ} (p : n.Partition) (d : σ →₀ ℕ)
    (h : exponentDegree d ≠ n) : (psumPart σ ℚ p).coeff d = 0 := by
  classical
  rw [psumPart_eq_assignments, MvPolynomial.coeff_sum]
  apply Finset.sum_eq_zero
  intro f _
  rw [MvPolynomial.coeff_monomial, ite_eq_right]
  intro he
  exact h (he ▸ assignment_degree p f)

theorem psumPart_symmetric {n : ℕ} (p : n.Partition) :
    (psumPart σ ℚ p).IsSymmetric := by
  classical
  intro e
  rw [psumPart_eq_assignments, map_sum]
  apply Fintype.sum_equiv (Equiv.piCongrRight (fun _ => e))
  intro f
  rw [rename_monomial, weightedExponent_relabel]
  rfl

/-- Entry in the actual monomial-to-power-sum coefficient equations. -/
def transition {n : ℕ} (p q : n.Partition) : ℚ :=
  (psumPart (Fin n) ℚ q).coeff (representative p (parts_card_le_degree p))

theorem transition_zero {n : ℕ} (p q : n.Partition)
    (hle : q.parts.card ≤ p.parts.card) (hne : p ≠ q) : transition p q = 0 := by
  classical
  unfold transition
  rw [psumPart_eq_assignments, MvPolynomial.coeff_sum]
  apply Finset.sum_eq_zero
  intro f _
  rw [MvPolynomial.coeff_monomial, ite_eq_right]
  intro hd
  have hparts := representative_parts p (parts_card_le_degree p)
  rw [← hd] at hparts
  have hc := congrArg Multiset.card hparts
  simp only [exponentParts_card, weightedExponent_support _ (partWeight_pos q)] at hc
  have hfin : (Finset.univ : Finset (Fin q.parts.toList.length)).card = q.parts.card := by simp
  have hinj : Function.Injective f := by
    have hle' := Finset.card_image_le (s := (Finset.univ : Finset (Fin q.parts.toList.length)))
      (f := f)
    have heq : (Finset.univ.image f).card = (Finset.univ : Finset (Fin q.parts.toList.length)).card := by omega
    exact fun _ _ hj => Finset.card_image_iff.mp heq (by simp) (by simp) hj
  exact hne (Nat.Partition.ext (hparts.symm.trans
    ((weightedExponent_parts_of_injective _ (partWeight_pos q) _ hinj).trans (partWeight_parts q))))

theorem transition_diagonal_pos {n : ℕ} (p : n.Partition) : 0 < transition p p := by
  classical
  let e : Fin p.parts.toList.length ↪ Fin n :=
    Fin.castLEEmb (by simpa using parts_card_le_degree p)
  let d := representative p (parts_card_le_degree p)
  have hp : exponentParts (weightedExponent (partWeight p) e) = exponentParts d := by
    rw [representative_parts, weightedExponent_parts_of_injective _ (partWeight_pos p) _ e.injective,
      partWeight_parts]
  obtain ⟨π, hπ⟩ := exists_perm_exponent hp
  have hd : weightedExponent (partWeight p) (π ∘ e) = d := by
    rw [← weightedExponent_relabel]
    ext i
    obtain ⟨j, rfl⟩ := π.surjective i
    rw [Finsupp.mapDomain_apply_of_injective π.injective, hπ]
  unfold transition
  rw [psumPart_eq_assignments, MvPolynomial.coeff_sum]
  refine lt_of_lt_of_le (show 0 < (1 : ℚ) by norm_num)
    (le_trans ?_ (Finset.single_le_sum
      (f := fun f => (monomial (weightedExponent (partWeight p) f) (1 : ℚ)).coeff d)
      (fun f _ => by rw [MvPolynomial.coeff_monomial]; split <;> norm_num)
      (Finset.mem_univ (π ∘ e))))
  simp [hd, MvPolynomial.coeff_monomial]

/-- Solve the coefficient equations by descending partition length. -/
def powerCoordinates {n : ℕ} (a : n.Partition → ℚ) (p : n.Partition) : ℚ :=
  (a p - ∑ q ∈ (Finset.univ.filter (fun q : n.Partition => p.parts.card < q.parts.card)).attach,
    powerCoordinates a q.1 * transition p q.1) / transition p p
termination_by n - p.parts.card
decreasing_by
  have h := (Finset.mem_filter.mp q.2).2
  have hq := parts_card_le_degree q.1
  simp_wf
  omega

theorem powerCoordinates_equations {n : ℕ} (a : n.Partition → ℚ) (p : n.Partition) :
    ∑ q, powerCoordinates a q * transition p q = a p := by
  classical
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ p)]
  have he : (∑ q ∈ Finset.univ.erase p, powerCoordinates a q * transition p q) =
      ∑ q ∈ Finset.univ.filter (fun q : n.Partition => p.parts.card < q.parts.card),
        powerCoordinates a q * transition p q := by
    symm
    apply Finset.sum_subset
    · intro q hq
      have h := (Finset.mem_filter.mp hq).2
      exact Finset.mem_erase.mpr ⟨fun heq => (heq ▸ h).false, Finset.mem_univ q⟩
    · intro q hq hq'
      rw [transition_zero p q (by simpa using hq')
        (Ne.symm (Finset.mem_erase.mp hq).1), mul_zero]
  rw [he]
  have heq := powerCoordinates.eq_def a p
  have hatt := Finset.sum_attach
    (Finset.univ.filter (fun q : n.Partition => p.parts.card < q.parts.card))
    (fun q => powerCoordinates a q * transition p q)
  rw [hatt] at heq
  conv_lhs => enter [2, 1]; rw [heq]
  rw [div_mul_cancel₀ _ (ne_of_gt (transition_diagonal_pos p))]
  ring

/-- Evaluating in `n` variables realizes the change to actual power sums in degree `n`. -/
theorem powerCoordinates_expansion {n : ℕ} (a : n.Partition → ℚ) :
    (∑ q, C (powerCoordinates a q) * psumPart (Fin n) ℚ q) =
      ofMonomialCoordinates a (Fin n) := by
  classical
  ext d
  rw [MvPolynomial.coeff_sum, coeff_ofMonomialCoordinates]
  by_cases hd : exponentDegree d = n
  · rw [dite_eq_left hd]
    let p : n.Partition := ⟨exponentParts d, exponentParts_pos d, (exponentParts_sum d).trans hd⟩
    change _ = a p
    rw [← powerCoordinates_equations a p]
    apply Finset.sum_congr rfl
    intro q _
    rw [MvPolynomial.coeff_C_mul, transition, coeff_same_parts _ (psumPart_symmetric q)
      (representative_parts p (parts_card_le_degree p)).symm]
  · rw [dite_eq_right hd]
    simp [coeff_C_mul, psumPart_degree _ _ hd]

theorem powerCoordinates_unique {n : ℕ} (a b : n.Partition → ℚ)
    (he : (∑ q, C (b q) * psumPart (Fin n) ℚ q) = ofMonomialCoordinates a (Fin n)) :
    b = powerCoordinates a := by
  classical
  funext p
  have hcoef (p : n.Partition) : ∑ q, b q * transition p q = a p := by
    have h := congrArg (fun P : MvPolynomial (Fin n) ℚ =>
      P.coeff (representative p (parts_card_le_degree p))) he
    simpa [coeff_ofMonomialCoordinates, representative_degree, representative_parts, transition,
      MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, Nat.Partition.ext_iff] using h
  suffices ht : ∀ (k : ℕ) (p : n.Partition), n - p.parts.card = k →
      b p = powerCoordinates a p by exact ht _ _ rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro p hp
    have hsum := (hcoef p).trans (powerCoordinates_equations a p).symm
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ p),
      ← Finset.sum_erase_add _ _ (Finset.mem_univ p)] at hsum
    have hall : ∀ q ∈ Finset.univ.erase p,
        b q * transition p q = powerCoordinates a q * transition p q := by
      intro q hq
      by_cases h : p.parts.card < q.parts.card
      · rw [ih (n - q.parts.card) (by have := parts_card_le_degree q; omega) q rfl]
      · rw [transition_zero p q (by omega) (Ne.symm (Finset.mem_erase.mp hq).1),
          mul_zero, mul_zero]
    rw [Finset.sum_congr rfl hall, add_right_inj] at hsum
    exact mul_right_cancel₀ (ne_of_gt (transition_diagonal_pos p)) hsum

end

end D5.S3.Combinatorics.Graph.Chromatic.EaglesStar

namespace D5.S3.Combinatorics.Graph.Chromatic.EaglesStar

open Finset MvPolynomial
open scoped BigOperators

noncomputable section

variable {V : Type*} [Fintype V]

/-- Actual coefficients of the degreewise lift in Mathlib's power sums. -/
def starPowerCoeff (G : SimpleGraph V) (l : ℕ) : (Fintype.card V).Partition → ℚ :=
  powerCoordinates (monomialCoordinates (finiteLabelSum G (star l)))

theorem starPowerCoeff_expansion (G : SimpleGraph V) (l : ℕ) :
    (∑ p, C (starPowerCoeff G l p) * psumPart (Fin (Fintype.card V)) ℚ p) =
      chromatic G (star l) (Fin (Fintype.card V)) :=
  powerCoordinates_expansion _

theorem starPowerCoeff_unique (G : SimpleGraph V) (l : ℕ)
    (b : (Fintype.card V).Partition → ℚ)
    (hb : (∑ p, C (b p) * psumPart (Fin (Fintype.card V)) ℚ p) =
      chromatic G (star l) (Fin (Fintype.card V))) :
    b = starPowerCoeff G l :=
  powerCoordinates_unique _ b hb

/-- The standard involution multiplies each degree-`N` power-sum coefficient
by `(-1)^(N - ℓ(p))`. -/
def omegaCoeff (G : SimpleGraph V) (l : ℕ) (p : (Fintype.card V).Partition) : ℚ :=
  (-1) ^ (Fintype.card V - p.parts.card) * starPowerCoeff G l p

theorem pMonotone_of_common_sign (G : SimpleGraph V) (l j : ℕ)
    (h : ∀ p, 0 ≤ (-1 : ℚ) ^ j * omegaCoeff G l p) :
    (∀ p, 0 ≤ omegaCoeff G l p) ∨ (∀ p, omegaCoeff G l p ≤ 0) := by
  have hsign : ∀ k : ℕ, (-1 : ℚ) ^ k = 1 ∨ (-1 : ℚ) ^ k = -1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rcases ih with hs | hs <;> simp [pow_succ, hs]
  rcases hsign j with hs | hs
  · exact Or.inl fun p => by simpa [hs] using h p
  · exact Or.inr fun p => by simpa [hs] using h p

theorem omegaCoeff_zero_of_no_bipartition (G : SimpleGraph V) (l : ℕ)
    (hG : ¬ Nonempty (G →g (⊤ : SimpleGraph Bool))) (p : (Fintype.card V).Partition) :
    omegaCoeff G l p = 0 := by
  have h := starPowerCoeff_unique G l (fun _ => 0) (by
    rw [chromatic_zero_of_no_bipartition _ _ hG]
    simp)
  simp [omegaCoeff, ← h]


end

end D5.S3.Combinatorics.Graph.Chromatic.EaglesStar
