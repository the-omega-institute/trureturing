/- GID: D5/S3/ArithUnits/MinacNguyenTanRemark514
   generality: I
   mirror-B: D5/B/S3/ArithUnits/MinacNguyenTanRemark514
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/ArithUnits/MinacNguyenTanRemark514.claim; result=D5/S3/ArithUnits/MinacNguyenTanRemark514.result; claim=D5/S3/ArithUnits/MinacNguyenTanRemark514.claim
   digest: Cubic quotient coordinates give isomorphic gcd-graphs at a fixed modulus with factor degrees 1, 2, and 3. -/

/-
proof_shape: result: content via the Chinese remainder theorem and the coefficient vectors of cubic remainders.
escape_witness: none claimed for admission.
admission_basis: open-problem-resolution (#45159)
-/

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.FinCases

namespace D5.S3.ArithUnits.MinacNguyenTanRemark514

noncomputable section

open Polynomial
open scoped Ideal

private local instance {K : Type*} [Field K] : NormalizationMonoid K := by
  classical
  infer_instance

private local instance {K : Type*} [Field K] : NormalizedGCDMonoid K[X] := by
  classical
  exact normalizedGCDMonoidOfExistsGCD fun p q =>
    ⟨EuclideanDomain.gcd p q, fun d =>
      ⟨fun h => EuclideanDomain.dvd_gcd h.1 h.2,
        fun h => ⟨h.trans (EuclideanDomain.gcd_dvd_left _ _),
          h.trans (EuclideanDomain.gcd_dvd_right _ _)⟩⟩⟩

private abbrev principal {R : Type*} [CommRing R] (f : R) : Ideal R :=
  Ideal.span {f}

private abbrev Residue {R : Type*} [CommRing R] (f : R) :=
  R ⧸ principal f

private theorem mk_eq_iff_dvd {R : Type*} [CommRing R] {f a b : R} :
    Ideal.Quotient.mk (principal f) a = Ideal.Quotient.mk (principal f) b ↔ f ∣ a - b :=
  Ideal.Quotient.eq.trans Ideal.mem_span_singleton

private def remEquiv {K : Type*} [Field K] {f : K[X]} (hf : f.Monic) :
    Residue f ≃ {r : K[X] // r.degree < f.degree} where
  toFun := Quotient.lift
    (fun a => ⟨a %ₘ f, degree_modByMonic_lt _ hf⟩)
    (fun _ _ h => Subtype.ext (modByMonic_eq_of_dvd_sub hf
      (mk_eq_iff_dvd.mp (Quotient.sound h))))
  invFun r := Ideal.Quotient.mk _ r.val
  left_inv := fun a => Quotient.inductionOn' a (fun p =>
    mk_eq_iff_dvd.mpr (dvd_modByMonic_sub p f))
  right_inv r := Subtype.ext ((modByMonic_eq_self_iff hf).mpr r.property)

private def residueGcd {K : Type*} [Field K] {f : K[X]} (hf : f.Monic)
    (x : Residue f) : K[X] :=
  GCDMonoid.gcd ((remEquiv hf x).val) f

private theorem residueGcd_mk {K : Type*} [Field K] {f : K[X]} (hf : f.Monic)
    (a : K[X]) : residueGcd hf (Ideal.Quotient.mk _ a) = GCDMonoid.gcd a f := by
  change GCDMonoid.gcd (a %ₘ f) f = GCDMonoid.gcd a f
  apply dvd_antisymm_of_normalize_eq (normalize_gcd _ _) (normalize_gcd _ _)
  · apply dvd_gcd _ (gcd_dvd_right _ _)
    have h := dvd_sub (gcd_dvd_left (a %ₘ f) f)
      ((gcd_dvd_right (a %ₘ f) f).trans (dvd_modByMonic_sub a f))
    simpa using h
  · apply dvd_gcd _ (gcd_dvd_right _ _)
    -- A common divisor of a and f also divides the remainder.
    rw [modByMonic_eq_sub_mul_div]
    exact dvd_sub (gcd_dvd_left _ _) ((gcd_dvd_right _ _).mul_right _)

private def gcdGraph {K : Type*} [Field K] {f : K[X]} (hf : f.Monic)
    (D : Set K[X]) (hD : f ∉ D) : SimpleGraph (Residue f) where
  Adj x y := residueGcd hf (x - y) ∈ D
  symm := by
    constructor
    intro x y
    induction x using Quotient.inductionOn' with | h a =>
    induction y using Quotient.inductionOn' with | h b =>
    change residueGcd hf (Ideal.Quotient.mk _ a - Ideal.Quotient.mk _ b) ∈ D →
      residueGcd hf (Ideal.Quotient.mk _ b - Ideal.Quotient.mk _ a) ∈ D
    rw [← map_sub, ← map_sub, residueGcd_mk, residueGcd_mk,
      ← neg_sub a b, neg_gcd]
    exact id
  loopless := by
    constructor
    intro x
    rw [sub_self, ← map_zero (Ideal.Quotient.mk (principal f)), residueGcd_mk,
      gcd_zero_left, hf.normalize_eq_self]
    exact hD

private theorem gcdGraph_adj_mk {K : Type*} [Field K] {f : K[X]} (hf : f.Monic)
    {D : Set K[X]} (hD : f ∉ D) (p q : K[X]) :
    (gcdGraph hf D hD).Adj (Ideal.Quotient.mk _ p) (Ideal.Quotient.mk _ q) ↔
      GCDMonoid.gcd (p - q) f ∈ D := by
  change residueGcd hf (Ideal.Quotient.mk _ p - Ideal.Quotient.mk _ q) ∈ D ↔ _
  rw [← map_sub, residueGcd_mk]

/-- The assertion in Remark 5.14. Monic representatives encode divisors up to associates. -/
def claim : Prop :=
  ∀ (K : Type) [Field K] [Finite K] (f : K[X]) (hf : f.Monic), ¬ IsUnit f →
    (∀ p q : K[X], p.Monic → q.Monic → Irreducible p → Irreducible q →
      p ∣ f → q ∣ f → p ≠ q → p.natDegree ≠ q.natDegree) →
    ∀ D₁ D₂ : Set K[X],
      D₁ ⊆ {d | d.Monic ∧ d ∣ f} → D₂ ⊆ {d | d.Monic ∧ d ∣ f} →
      ∀ (h₁ : f ∉ D₁) (h₂ : f ∉ D₂), D₁ ≠ D₂ →
        ¬ Nonempty (gcdGraph hf D₁ h₁ ≃g gcdGraph hf D₂ h₂)

private abbrev F := ZMod 2
private local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
private abbrev P := F[X]

private def a : P := X
private theorem monic_a : a.Monic := monic_X

private def b : P := X ^ 2 + (X + 1)
private def c : P := X ^ 3 + (X + 1)

private theorem degree_linear : (X + 1 : P).degree = 1 := by
  simpa using (degree_X_add_C (1 : F))

private theorem degree_b : b.degree = 2 := by
  unfold b
  rw [degree_add_eq_left_of_degree_lt (by rw [degree_linear, degree_X_pow]; decide)]
  simp

private theorem degree_c : c.degree = 3 := by
  unfold c
  rw [degree_add_eq_left_of_degree_lt (by rw [degree_linear, degree_X_pow]; decide)]
  simp

private theorem monic_b : b.Monic := by
  apply monic_X_pow_add
  rw [degree_linear]
  decide

private theorem monic_c : c.Monic := by
  apply monic_X_pow_add
  rw [degree_linear]
  decide

private theorem irr_b : Irreducible b := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [natDegree_eq_of_degree_eq_some degree_b]
    decide
  · intro x
    change ¬ b.eval x = 0
    rw [b, eval_add, eval_X_pow, eval_add, eval_X, eval_one]
    fin_cases x <;> decide

private theorem irr_c : Irreducible c := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [natDegree_eq_of_degree_eq_some degree_c]
    decide
  · intro x
    change ¬ c.eval x = 0
    rw [c, eval_add, eval_X_pow, eval_add, eval_X, eval_one]
    fin_cases x <;> decide

private def f : P := a * b * c

private theorem monic_f : f.Monic := (monic_a.mul monic_b).mul monic_c

private theorem degree_a_nat : a.natDegree = 1 := natDegree_X
private theorem degree_b_nat : b.natDegree = 2 := natDegree_eq_of_degree_eq_some degree_b
private theorem degree_c_nat : c.natDegree = 3 := natDegree_eq_of_degree_eq_some degree_c

private theorem degree_ab_nat : (a * b).natDegree = 3 := by
  rw [natDegree_mul monic_a.ne_zero monic_b.ne_zero, degree_a_nat, degree_b_nat]

private theorem degree_f_nat : f.natDegree = 6 := by
  rw [f, natDegree_mul (monic_a.mul monic_b).ne_zero monic_c.ne_zero,
    degree_ab_nat, degree_c_nat]

private theorem f_nonunit : ¬ IsUnit f := by
  intro h
  have hd := natDegree_eq_zero_of_isUnit h
  rw [degree_f_nat] at hd
  contradiction

private theorem irr_a : Irreducible a := irreducible_X

private theorem monic_of_ne_zero_f2 {p : P} (hp : p ≠ 0) : p.Monic := by
  have h : ∀ x : F, x = 0 ∨ x = 1 := by
    intro x
    fin_cases x
    · exact Or.inl rfl
    · exact Or.inr rfl
  exact (h p.leadingCoeff).resolve_left (leadingCoeff_ne_zero.mpr hp)

private theorem dvd_irreducible_f2 {p d : P} (hp : Irreducible p) (hd : d ∣ p) :
    d = 1 ∨ d = p := by
  have hm := monic_of_ne_zero_f2 (ne_zero_of_dvd_ne_zero hp.ne_zero hd)
  rcases hp.dvd_iff.mp hd with hu | ha
  · exact Or.inl (hm.isUnit_iff.mp hu)
  · exact Or.inr (eq_of_monic_of_associated hm (monic_of_ne_zero_f2 hp.ne_zero) ha.symm)

private theorem irr_factor {p : P} (hp : Irreducible p) (hd : p ∣ f) :
    p = a ∨ p = b ∨ p = c := by
  rcases hp.prime.dvd_mul.mp hd with hab | hc
  · rcases hp.prime.dvd_mul.mp hab with ha | hb
    · exact Or.inl ((dvd_irreducible_f2 irr_a ha).resolve_left (fun h => hp.not_isUnit (h ▸ isUnit_one)))
    · exact Or.inr (Or.inl ((dvd_irreducible_f2 irr_b hb).resolve_left (fun h => hp.not_isUnit (h ▸ isUnit_one))))
  · exact Or.inr (Or.inr ((dvd_irreducible_f2 irr_c hc).resolve_left (fun h => hp.not_isUnit (h ▸ isUnit_one))))

private theorem distinct_degrees (p q : P) (_ : p.Monic) (_ : q.Monic)
    (hp : Irreducible p) (hq : Irreducible q) (hpf : p ∣ f) (hqf : q ∣ f) (hne : p ≠ q) :
    p.natDegree ≠ q.natDegree := by
  rcases irr_factor hp hpf with rfl | rfl | rfl <;>
    rcases irr_factor hq hqf with rfl | rfl | rfl <;>
    simp_all only [degree_a_nat, degree_b_nat, degree_c_nat, ne_eq] <;> decide

private theorem divisor_cases {d : P} (hd : d ∣ f) :
    d = 1 ∨ d = a ∨ d = b ∨ d = a * b ∨
      d = c ∨ d = a * c ∨ d = b * c ∨ d = f := by
  obtain ⟨u, v, hu, hv, rfl⟩ := dvd_mul.mp hd
  obtain ⟨r, s, hr, hs, rfl⟩ := dvd_mul.mp hu
  rcases dvd_irreducible_f2 irr_a hr with rfl | rfl <;>
    rcases dvd_irreducible_f2 irr_b hs with rfl | rfl <;>
    rcases dvd_irreducible_f2 irr_c hv with rfl | rfl <;>
    simp [f]

private def divisors₁ : Set P := {1, a, b, a * b}
private def divisors₂ : Set P := {1, a, b, c, a * c, b * c}

private theorem a_dvd_ab : a ∣ a * b := dvd_mul_right _ _
private theorem b_dvd_ab : b ∣ a * b := dvd_mul_left _ _
private theorem ab_dvd_f : a * b ∣ f := dvd_mul_right _ _
private theorem c_dvd_f : c ∣ f := dvd_mul_left _ _

private theorem ac_dvd_f : a * c ∣ f := by
  exact mul_dvd_mul a_dvd_ab (dvd_refl c)

private theorem bc_dvd_f : b * c ∣ f := by
  exact mul_dvd_mul b_dvd_ab (dvd_refl c)

private theorem divisors₁_valid : divisors₁ ⊆ {d | d.Monic ∧ d ∣ f} := by
  intro d hd
  simp only [divisors₁, Set.mem_insert_iff, Set.mem_singleton_iff] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · exact ⟨monic_one, one_dvd _⟩
  · exact ⟨monic_a, a_dvd_ab.trans ab_dvd_f⟩
  · exact ⟨monic_b, b_dvd_ab.trans ab_dvd_f⟩
  · exact ⟨monic_a.mul monic_b, ab_dvd_f⟩

private theorem divisors₂_valid : divisors₂ ⊆ {d | d.Monic ∧ d ∣ f} := by
  intro d hd
  simp only [divisors₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨monic_one, one_dvd _⟩
  · exact ⟨monic_a, a_dvd_ab.trans ab_dvd_f⟩
  · exact ⟨monic_b, b_dvd_ab.trans ab_dvd_f⟩
  · exact ⟨monic_c, c_dvd_f⟩
  · exact ⟨monic_a.mul monic_c, ac_dvd_f⟩
  · exact ⟨monic_b.mul monic_c, bc_dvd_f⟩

private theorem c_not_dvd_ab : ¬ c ∣ a * b := by
  intro h
  rcases irr_c.prime.dvd_mul.mp h with ha | hb
  · have hle := monic_c.natDegree_le_of_dvd monic_a.ne_zero ha
    rw [degree_c_nat, degree_a_nat] at hle
    contradiction
  · have hle := monic_c.natDegree_le_of_dvd monic_b.ne_zero hb
    rw [degree_c_nat, degree_b_nat] at hle
    contradiction

private theorem ab_not_dvd_ac : ¬ a * b ∣ a * c := by
  intro h
  have hbc := (mul_dvd_mul_iff_left monic_a.ne_zero).mp h
  have heq := (dvd_irreducible_f2 irr_c hbc).resolve_left (fun h => irr_b.not_isUnit (h ▸ isUnit_one))
  have hdeg := congrArg natDegree heq
  rw [degree_b_nat, degree_c_nat] at hdeg
  contradiction

private theorem ab_not_dvd_bc : ¬ a * b ∣ b * c := by
  rw [mul_comm a b]
  intro h
  have hac := (mul_dvd_mul_iff_left monic_b.ne_zero).mp h
  have heq := (dvd_irreducible_f2 irr_c hac).resolve_left (fun h => irr_a.not_isUnit (h ▸ isUnit_one))
  have hdeg := congrArg natDegree heq
  rw [degree_a_nat, degree_c_nat] at hdeg
  contradiction

private theorem ab_not_dvd_c : ¬ a * b ∣ c := by
  intro h
  rcases dvd_irreducible_f2 irr_c h with hu | he
  · exact irr_a.not_dvd_one (hu ▸ a_dvd_ab)
  · exact c_not_dvd_ab (he ▸ dvd_refl c)

private theorem mem_divisors₁_iff {d : P} (hd : d ∣ f) :
    d ∈ divisors₁ ↔ ¬ c ∣ d := by
  constructor
  · exact fun hm h => c_not_dvd_ab (h.trans (by
      simp only [divisors₁, Set.mem_insert_iff, Set.mem_singleton_iff] at hm
      rcases hm with rfl | rfl | rfl | rfl
      exacts [one_dvd _, a_dvd_ab, b_dvd_ab, dvd_refl _]))
  · intro h
    rcases divisor_cases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [divisors₁]
    · simp [divisors₁]
    · simp [divisors₁]
    · simp [divisors₁]
    · exact (h (dvd_refl _)).elim
    · exact (h (dvd_mul_left _ _)).elim
    · exact (h (dvd_mul_left _ _)).elim
    · exact (h c_dvd_f).elim

private theorem mem_divisors₂_iff {d : P} (hd : d ∣ f) :
    d ∈ divisors₂ ↔ ¬ a * b ∣ d := by
  constructor
  · intro h
    simp only [divisors₂, Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact fun h => irr_a.not_dvd_one (a_dvd_ab.trans h)
    · exact fun h => ab_not_dvd_ac (h.trans (dvd_mul_right _ _))
    · exact fun h => ab_not_dvd_bc (h.trans (dvd_mul_right _ _))
    · exact ab_not_dvd_c
    · exact ab_not_dvd_ac
    · exact ab_not_dvd_bc
  · intro h
    rcases divisor_cases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [divisors₂]
    · simp [divisors₂]
    · simp [divisors₂]
    · exact (h (dvd_refl _)).elim
    · simp [divisors₂]
    · simp [divisors₂]
    · simp [divisors₂]
    · exact (h ab_dvd_f).elim

private theorem f_not_mem₁ : f ∉ divisors₁ :=
  mt (mem_divisors₁_iff (dvd_refl _)).mp (not_not_intro c_dvd_f)

private theorem f_not_mem₂ : f ∉ divisors₂ :=
  mt (mem_divisors₂_iff (dvd_refl _)).mp (not_not_intro ab_dvd_f)

private theorem divisors_ne : divisors₁ ≠ divisors₂ := by
  intro h
  have hc : c ∈ divisors₂ := by simp [divisors₂]
  rw [← h] at hc
  exact (mem_divisors₁_iff c_dvd_f).mp hc (dvd_refl _)

private theorem coprime_ab_c : IsCoprime (a * b) c := by
  exact (irr_c.prime.coprime_iff_not_dvd.mpr c_not_dvd_ab).symm

private def coordinates : Residue f ≃+* Residue (a * b) × Residue c :=
  (Ideal.quotEquivOfEq (Ideal.span_singleton_mul_span_singleton (a * b) c).symm).trans
    (Ideal.quotientMulEquivQuotientProd _ _ ((Ideal.isCoprime_span_singleton_iff _ _).mpr coprime_ab_c))

private theorem coordinates_fst_mk (p : P) :
    (coordinates (Ideal.Quotient.mk (principal f) p)).1 = Ideal.Quotient.mk _ p := rfl

private theorem coordinates_snd_mk (p : P) :
    (coordinates (Ideal.Quotient.mk (principal f) p)).2 = Ideal.Quotient.mk _ p := rfl

private theorem adj₁ (x y : Residue f) :
    (gcdGraph monic_f divisors₁ f_not_mem₁).Adj x y ↔ (coordinates x).2 ≠ (coordinates y).2 := by
  induction x using Quotient.inductionOn' with | h p =>
  induction y using Quotient.inductionOn' with | h q =>
  change (gcdGraph monic_f divisors₁ f_not_mem₁).Adj
      (Ideal.Quotient.mk _ p) (Ideal.Quotient.mk _ q) ↔
    (coordinates (Ideal.Quotient.mk _ p)).2 ≠ (coordinates (Ideal.Quotient.mk _ q)).2
  rw [gcdGraph_adj_mk, mem_divisors₁_iff (gcd_dvd_right _ _),
    coordinates_snd_mk, coordinates_snd_mk, ne_eq, mk_eq_iff_dvd, dvd_gcd_iff]
  simp [c_dvd_f]

private theorem adj₂ (x y : Residue f) :
    (gcdGraph monic_f divisors₂ f_not_mem₂).Adj x y ↔ (coordinates x).1 ≠ (coordinates y).1 := by
  induction x using Quotient.inductionOn' with | h p =>
  induction y using Quotient.inductionOn' with | h q =>
  change (gcdGraph monic_f divisors₂ f_not_mem₂).Adj
      (Ideal.Quotient.mk _ p) (Ideal.Quotient.mk _ q) ↔
    (coordinates (Ideal.Quotient.mk _ p)).1 ≠ (coordinates (Ideal.Quotient.mk _ q)).1
  rw [gcdGraph_adj_mk, mem_divisors₂_iff (gcd_dvd_right _ _),
    coordinates_fst_mk, coordinates_fst_mk, ne_eq, mk_eq_iff_dvd, dvd_gcd_iff]
  simp [ab_dvd_f]

private def cubicCoefficients {p : P} (hp : p.Monic) (hd : p.degree = 3) :
    Residue p ≃ (Fin 3 → F) :=
  (remEquiv hp).trans ((Equiv.subtypeEquivRight fun _ => hd ▸ mem_degreeLT.symm).trans
    (degreeLTEquiv F 3).toEquiv)

private def cubicEquiv : Residue (a * b) ≃ Residue c :=
  (cubicCoefficients (monic_a.mul monic_b) (by
    rw [degree_eq_natDegree (monic_a.mul monic_b).ne_zero, degree_ab_nat]
    rfl)).trans (cubicCoefficients monic_c degree_c).symm

private def swapCoordinates : Residue f ≃ Residue f :=
  coordinates.toEquiv.trans (Equiv.prodComm _ _ |>.trans
    ((Equiv.prodCongr cubicEquiv.symm cubicEquiv).trans coordinates.toEquiv.symm))

private def graphIso :
    gcdGraph monic_f divisors₁ f_not_mem₁ ≃g gcdGraph monic_f divisors₂ f_not_mem₂ where
  toEquiv := swapCoordinates
  map_rel_iff' := by
    intro x y
    rw [adj₂, adj₁]
    change (coordinates.toEquiv (swapCoordinates x)).1 ≠
      (coordinates.toEquiv (swapCoordinates y)).1 ↔ _
    simp [swapCoordinates]

/-- The divisor sets give isomorphic graphs over the same squarefree modulus in `(ZMod 2)[X]`. -/
theorem result : ¬ claim := by
  intro h
  exact h F f monic_f f_nonunit distinct_degrees divisors₁ divisors₂
    divisors₁_valid divisors₂_valid f_not_mem₁ f_not_mem₂ divisors_ne ⟨graphIso⟩

end

end D5.S3.ArithUnits.MinacNguyenTanRemark514
