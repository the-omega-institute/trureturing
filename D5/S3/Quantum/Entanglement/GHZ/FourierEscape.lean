/- GID: D5/S3/Quantum/Entanglement/GHZ/FourierEscape
   generality: G
   mirror-B: D5/B/S3/Quantum/Entanglement/GHZ/FourierEscape
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A simultaneous shift restores the GHZ frequency lost by proper marginals. -/

import D5.S3.ConceptDynamics.InformationEscape.Laws
import D5.S3.Quantum.Entanglement.AbsolutePPT.Bipartite

/-! The full cyclic GHZ basis is indexed by sector offsets and one Fourier frequency.
Deleting a site destroys the frequency. A joint cyclic shift reveals it. -/

set_option autoImplicit false
noncomputable section

namespace D5.S3.Quantum.Entanglement.GHZ.FourierEscape

open D5.S3.ConceptDynamics.InformationEscape
open D5.S3.ConceptDynamics.CIRPT
open D5.S3.Quantum.Entanglement.AbsolutePPT.Bipartite
open Finset

attribute [local instance] Catalog.indexDecidableEq

variable {m d : ℕ} [NeZero d]

/-- A sector with its first coordinate suppressed, and a frequency. -/
abbrev Label (m d : ℕ) := (Fin m → ZMod d) × ZMod d

abbrev arena (m d : ℕ) [NeZero d] : Arena :=
  ⟨Label m d, inferInstance, inferInstance⟩

/-- All one-site partial traces of the pure state. Row and column indices are
full strings whose entries at the deleted site are ignored. -/
def deletions (x : Label m d) (k : Fin (m + 1)) (i j : Fin (m + 1) → ZMod d) : ℂ :=
  let v := fourierVector x.2 (Fin.cons (α := fun _ => ZMod d) 0 x.1)
  ∑ t, v (Function.update i k t) * star (v (Function.update j k t))

/-- Expectation of the permutation acting on amplitudes by simultaneous translation. -/
def shift (x : Label m d) : ℂ :=
  let v := fourierVector x.2 (Fin.cons (α := fun _ => ZMod d) 0 x.1)
  star v ⬝ᵥ (fun i => v (fun k => i k + 1))

private theorem entry (a : ZMod d) (r i j : Fin (m + 1) → ZMod d)
    (hr : r 0 = 0) (k : Fin (m + 1)) (hk : i k = j k) :
    fourierVector a r i * star (fourierVector a r j) =
      if i = sectorPoint (i 0) r ∧ j = sectorPoint (j 0) r then
        (Real.sqrt d : ℂ)⁻¹ * (Real.sqrt d : ℂ)⁻¹ else 0 := by
  by_cases hi : i = sectorPoint (i 0) r
  · by_cases hj : j = sectorPoint (j 0) r
    · rw [ite_eq_left ⟨hi, hj⟩]
      have h : i 0 = j 0 := add_right_cancel
        ((congrFun hi k).symm.trans (hk.trans (congrFun hj k)) :
          i 0 + r k = j 0 + r k)
      have atPoint (u : Fin (m + 1) → ZMod d) (hu : u = sectorPoint (u 0) r) :
          fourierVector a r u = (Real.sqrt d : ℂ)⁻¹ * ZMod.stdAddChar (a * u 0) :=
        (congrArg (fourierVector a r) hu).trans (fourier_at_point a _ r hr)
      rw [atPoint i hi, atPoint j hj, h, star_mul, star_inv₀,
        show star (Real.sqrt d : ℂ) = (Real.sqrt d : ℂ) from Complex.conj_ofReal _,
        show star (ZMod.stdAddChar (a * j 0)) = ZMod.stdAddChar (-(a * j 0)) from
          (AddChar.map_neg_eq_conj _ _).symm]
      have cancel : ZMod.stdAddChar (a * j 0) * ZMod.stdAddChar (-(a * j 0)) = 1 := by
        rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
      calc
        _ = ((Real.sqrt d : ℂ)⁻¹ * (Real.sqrt d : ℂ)⁻¹) *
            (ZMod.stdAddChar (a * j 0) * ZMod.stdAddChar (-(a * j 0))) := by ring
        _ = _ := by rw [cancel, mul_one]
    · rw [fourier_off_sector a r j hj, star_zero, mul_zero, ite_eq_right (fun p => hj p.2)]
  · rw [fourier_off_sector a r i hi, zero_mul, ite_eq_right (fun p => hi p.1)]

private theorem blind (r : Fin m → ZMod d) (a b : ZMod d) :
    deletions (r, a) = deletions (r, b) := by
  funext k i j
  apply Finset.sum_congr rfl
  intro t _
  have h : Function.update i k t k = Function.update j k t k := by simp
  exact (entry a (Fin.cons (α := fun _ => ZMod d) 0 r) _ _ (by simp) k h).trans
    (entry b (Fin.cons (α := fun _ => ZMod d) 0 r) _ _ (by simp) k h).symm

private theorem marginal_kernel (hm : 2 ≤ m) (x y : Label m d) :
    deletions x = deletions y ↔ x.1 = y.1 := by
  refine ⟨fun h => ?_, fun e => by
    rcases x with ⟨r, a⟩
    rcases y with ⟨s, b⟩
    change r = s at e
    subst s
    exact blind _ _ _⟩
  funext l
  have : Nontrivial (Fin m) := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [Fintype.card_fin]; omega)
  obtain ⟨u, hu⟩ := exists_ne l
  let r : Fin (m + 1) → ZMod d := Fin.cons (α := fun _ => ZMod d) 0 x.1
  let w := fun t => Function.update r u.succ t
  have hw (t) : w t 0 = 0 := by
    exact (Function.update_of_ne (Fin.succ_ne_zero u).symm t r).trans (by simp [r])
  have criterion (z : Fin (m + 1) → ZMod d) (t) :
      w t = sectorPoint (w t 0) z ↔ w t = z := by
    rw [hw, show sectorPoint 0 z = z by funext i; simp [sectorPoint]]
  let c := (Real.sqrt d : ℂ)⁻¹ * (Real.sqrt d : ℂ)⁻¹
  have diag (p : Label m d) :
      deletions p u.succ r r =
        ∑ t, if w t = Fin.cons (α := fun _ => ZMod d) 0 p.1 then c else 0 := by
    apply Finset.sum_congr rfl
    intro t _
    rw [entry p.2 (Fin.cons (α := fun _ => ZMod d) 0 p.1) (w t) (w t) (by simp) u.succ rfl]
    simp only [and_self, criterion, c]
  have hx : deletions x u.succ r r = c := by
    rw [diag, Finset.sum_eq_single (r u.succ)]
    · simp [w, r]
    · intro t _ ht
      exact ite_eq_right fun he => ht (by simpa [w, r] using congrFun he u.succ)
    · simp
  by_contra hne
  have hy : deletions y u.succ r r = 0 := by
    rw [diag]
    apply Finset.sum_eq_zero
    intro t _
    exact ite_eq_right fun he => hne (by simpa [w, r, Ne.symm hu] using congrFun he l.succ)
  rw [h, hy] at hx
  have hd : 0 < d := NeZero.pos d
  have hs : (Real.sqrt d : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by exact_mod_cast hd))
  exact mul_ne_zero (inv_ne_zero hs) (inv_ne_zero hs) hx.symm

private theorem shift_value (hm : 2 ≤ m) (hd : 2 ≤ d) (x : Label m d) :
    shift x = ZMod.stdAddChar x.2 := by
  let r : Fin (m + 1) → ZMod d := Fin.cons (α := fun _ => ZMod d) 0 x.1
  let v := fourierVector x.2 r
  have hv : star v ⬝ᵥ v = 1 := by
    simpa [v] using sector_basis (m + 1) d (by omega) hd x.2 x.2 r r
      (by simp [r]) (by simp [r])
  have eig : (fun i => v (fun k => i k + 1)) = ZMod.stdAddChar x.2 • v := by
    funext i
    have he : (fun k => i k + 1) = sectorPoint (i 0 + 1) r ↔
        i = sectorPoint (i 0) r := by
      constructor
      · intro h
        funext k
        have hk : i k + 1 = i 0 + 1 + r k := congrFun h k
        rw [add_right_comm] at hk
        exact add_right_cancel hk
      · intro h
        funext k
        change i k + 1 = i 0 + 1 + r k
        rw [add_right_comm, show i k = i 0 + r k from congrFun h k]
    simp only [v, fourierVector, Pi.smul_apply, smul_eq_mul, he,
      mul_add, mul_one, AddChar.map_add_eq_mul]
    split <;> ring
  change star v ⬝ᵥ (fun i => v (fun k => i k + 1)) = _
  rw [eig, dotProduct_smul, hv, smul_eq_mul, mul_one]

private theorem fiber_count {X A B : Type} [Fintype A] [Fintype B]
    (e : X ≃ A × B) (P : Finset (X × X))
    (h : ∀ x y, (x, y) ∈ P ↔ x ≠ y ∧ (e x).1 = (e y).1) :
    P.card = Fintype.card A * Fintype.card B * (Fintype.card B - 1) := by
  classical
  have ec : (offDiagonalPairs B).card = Fintype.card B * (Fintype.card B - 1) :=
    escapeDenominator_eq (Arena.ofFintype B)
  rw [mul_assoc, ← ec, ← card_univ, ← card_product]
  apply card_bij (fun p _ => ((e p.1).1, (e p.1).2, (e p.2).2))
  · rintro ⟨x, y⟩ hp
    obtain ⟨hne, he⟩ := (h x y).mp hp
    exact mem_product.mpr ⟨mem_univ _, mem_filter.mpr
      ⟨mem_univ _, fun f => hne (e.injective (Prod.ext he f))⟩⟩
  · rintro ⟨x, y⟩ hp ⟨u, v⟩ hq he
    obtain ⟨ha, hb, hc⟩ : (e x).1 = (e u).1 ∧ (e x).2 = (e u).2 ∧
        (e y).2 = (e v).2 := by simpa only [Prod.mk.injEq] using he
    exact Prod.ext (e.injective (Prod.ext ha hb)) (e.injective (Prod.ext
      (((h x y).mp hp).2.symm.trans (ha.trans ((h u v).mp hq).2)) hc))
  · rintro ⟨a, b, c⟩ hp
    have hbc : b ≠ c := (mem_filter.mp (mem_product.mp hp).2).2
    refine ⟨(e.symm (a, b), e.symm (a, c)), (h _ _).mpr ?_, ?_⟩
    · simp [hbc]
    · simp

universe v w

private theorem escaped {C : Catalog.{0, v, w} (arena m d)} {S : Finset C.Index}
    {x y : Label m d} :
    (x, y) ∈ C.escapePairs S ↔ x ≠ y ∧ C.indistinguishable S x y := by
  simp only [Catalog.escapePairs, offDiagonalPairs, mem_filter, mem_univ, true_and]

/-- Every selected kernel coarser than the marginal data obeys a sharp count.
At equality a further readout succeeds precisely by separating each phase fiber. -/
theorem marginal_boundary (hd : 2 ≤ d)
    (C : Catalog.{0, v, w} (arena m d)) (S : Finset C.Index)
    (h : ∀ x y : Label m d, deletions x = deletions y → C.indistinguishable S x y) :
    d ^ (m + 1) * (d - 1) ≤ C.escapeNumerator S ∧
    (0 : ℚ) < ((d - 1 : ℕ) : ℚ) / ((d ^ (m + 1) - 1 : ℕ) : ℚ) ∧
    ((d - 1 : ℕ) : ℚ) / ((d ^ (m + 1) - 1 : ℕ) : ℚ) ≤ C.escapeRate S ∧
    (C.escapeNumerator S = d ^ (m + 1) * (d - 1) ↔
      ∀ x y : Label m d, C.indistinguishable S x y → x.1 = y.1) ∧
    (C.escapeNumerator S = d ^ (m + 1) * (d - 1) → ∀ i : C.Index,
      C.escapeNumerator (insert i S) = 0 ↔
        ∀ (r : Fin m → ZMod d) (a b : ZMod d),
          (C.theoremAt i).primitives.agrees (r, a) (r, b) → a = b) := by
  let P := (offDiagonalPairs (Label m d)).filter fun p => p.1.1 = p.2.1
  have hp (x y : Label m d) : (x, y) ∈ P ↔ x ≠ y ∧ x.1 = y.1 := by
    simp [P, offDiagonalPairs]
  have hc : P.card = d ^ (m + 1) * (d - 1) := by
    simpa [Fintype.card_fun, ZMod.card, pow_succ] using
      fiber_count (Equiv.refl ((Fin m → ZMod d) × ZMod d)) P hp
  have sub : P ⊆ C.escapePairs S := by
    rintro ⟨x, y⟩ hxy
    obtain ⟨hne, he⟩ := (hp x y).mp hxy
    refine escaped.mpr ⟨hne, h x y ?_⟩
    rcases x with ⟨r, a⟩
    rcases y with ⟨s, b⟩
    change r = s at he
    subst s
    exact blind r a b
  have le : d ^ (m + 1) * (d - 1) ≤ C.escapeNumerator S := hc.ge.trans (card_le_card sub)
  have iffP : C.escapeNumerator S = d ^ (m + 1) * (d - 1) ↔
      ∀ x y : Label m d, C.indistinguishable S x y → x.1 = y.1 := by
    constructor
    · intro he x y hxy
      have eq := eq_of_subset_of_card_le sub (he.trans hc.symm).le
      by_cases ne : x = y
      · rw [ne]
      have hmem : (x, y) ∈ C.escapePairs S := escaped.mpr ⟨ne, hxy⟩
      rw [← eq] at hmem
      exact ((hp x y).mp hmem).2
    · intro he
      refine le.antisymm' (le_trans (card_le_card ?_) hc.le)
      rintro ⟨x, y⟩ hxy
      exact (hp x y).mpr ⟨(escaped.mp hxy).1, he x y (escaped.mp hxy).2⟩
  have big : 1 < d ^ (m + 1) := one_lt_pow₀ (by omega) (by omega)
  have pos : 0 < d - 1 := by omega
  have pos' : 0 < d ^ (m + 1) - 1 := by omega
  refine ⟨le, by positivity, ?_, iffP, ?_⟩
  · rw [Catalog.escapeRate, escapeDenominator_eq,
      show (arena m d).card = d ^ (m + 1) by
        change Fintype.card ((Fin m → ZMod d) × ZMod d) = _
        rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card, pow_succ]]
    rw [Nat.cast_mul, div_le_div_iff₀ (by positivity) (by positivity)]
    rw [← mul_assoc, mul_comm _ ((d ^ (m + 1) : ℕ) : ℚ)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast le) (by positivity)
  · intro he i
    rw [Catalog.escapeNumerator, C.escapePairs_insert, card_eq_zero, filter_eq_empty_iff]
    constructor
    · intro f r a b hab
      by_contra ne
      exact @f ((r, a),(r, b)) (escaped.mpr ⟨by simp [ne], h _ _ (blind r a b)⟩) hab
    · rintro f ⟨⟨r, a⟩,⟨s, b⟩⟩ hp' hab
      obtain ⟨hne, hxy⟩ := escaped.mp hp'
      have hrs : r = s := iffP.mp he _ _ hxy
      subst s
      exact hne (Prod.ext rfl (f _ _ _ hab))

/-- False selects the full family of reduced states, true the shift correlation.
The two laws identify the respective kernels on the orthogonal basis. -/
abbrev experiment (m d : ℕ) [NeZero d] (hm : 2 ≤ m) (hd : 2 ≤ d) :
    Catalog.{0,0,0} (arena m d) := by
  classical
  refine ⟨Bool, inferInstance, inferInstance, fun b => ?_⟩
  cases b
  · exact ⟨⟨Unit, inferInstance, inferInstance, fun _ => ⟨.cut,
        cutKernel (deletions (m := m) (d := d))⟩⟩,
      ∀ x y : Label m d, deletions x = deletions y ↔ x.1 = y.1, marginal_kernel hm⟩
  · exact ⟨⟨Unit, inferInstance, inferInstance, fun _ => ⟨.cut,
        cutKernel (shift (m := m) (d := d))⟩⟩,
      ∀ x : Label m d, shift x = ZMod.stdAddChar x.2, shift_value hm hd⟩

/-- Exact gains for the two complementary observations on all cyclic sectors. -/
theorem shift_completion (hm : 2 ≤ m) (hd : 2 ≤ d) :
    let C := experiment m d hm hd
    C.escapeNumerator (C.without true) = d ^ (m + 1) * (d - 1) ∧
    C.escapeRate (C.without true) = ((d - 1 : ℕ) : ℚ) / ((d ^ (m + 1) - 1 : ℕ) : ℚ) ∧
    C.escapeRate C.fullIndexSet = 0 ∧
    C.uniqueCaptureCount true = d ^ (m + 1) * (d - 1) ∧
    C.uniqueCaptureCount false = d ^ (m + 1) * (d ^ m - 1) ∧
    CatalogIrredundant C := by
  let C := experiment m d hm hd
  have localK (x y : Label m d) :
      (C.theoremAt false).primitives.agrees x y ↔ deletions x = deletions y :=
    ⟨fun h => h (), fun h _ => h⟩
  have globalK (x y : Label m d) :
      (C.theoremAt true).primitives.agrees x y ↔ x.2 = y.2 := by
    have e : (C.theoremAt true).primitives.agrees x y ↔ shift x = shift y :=
      ⟨fun h => h (), fun h _ => h⟩
    rw [e, shift_value hm hd, shift_value hm hd, ZMod.injective_stdAddChar.eq_iff]
  have leave (b : Bool) (x y : Label m d) :
      C.indistinguishable (C.without b) x y ↔
        (C.theoremAt (!b)).primitives.agrees x y := by
    refine (C.indistinguishable_iff_forall (C.without b) x y).trans ?_
    constructor
    · exact fun h => h _ ((C.mem_without_iff _ _).mpr (by cases b <;> simp))
    · intro h i hi
      have ne : (i : Bool) ≠ b := (C.mem_without_iff _ _).mp hi
      have eq : (i : Bool) = !b := by
        revert ne
        change (i : Bool) ≠ b → (i : Bool) = !b
        cases b <;> cases i <;> simp
      subst i
      exact h
  have L (x y : Label m d) :
      C.indistinguishable (C.without true) x y ↔ deletions x = deletions y :=
    (leave true x y).trans (localK x y)
  obtain ⟨_, _, _, eq, close⟩ := marginal_boundary hd C (C.without true)
    (fun x y => (L x y).mpr)
  have left := eq.mpr fun x y h => (marginal_kernel hm x y).mp ((L x y).mp h)
  have right : C.escapeNumerator (C.without false) = d ^ (m + 1) * (d ^ m - 1) := by
    have e := fiber_count (Equiv.prodComm (Fin m → ZMod d) (ZMod d))
      (C.escapePairs (C.without false)) (by
        intro x y
        exact (escaped (C := C) (S := C.without false) (x := x) (y := y)).trans
          (and_congr_right fun _ => (leave false x y).trans (globalK x y)))
    simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, mul_comm d (d ^ m)] at e
    rw [pow_succ]
    exact e
  have zero := (close left true).mpr fun r a b => (globalK (r, a) (r, b)).mp
  have ins : insert (show C.Index from true) (C.without true) = C.fullIndexSet :=
    insert_erase (s := C.fullIndexSet) (a := (show C.Index from true)) (by
      let _ := C.indexFintype
      exact mem_univ _)
  rw [ins] at zero
  have gt : C.uniqueCaptureCount true = d ^ (m + 1) * (d - 1) := by
    simpa only [C.escapeNumerator_without_eq, zero, zero_add] using left
  have gf : C.uniqueCaptureCount false = d ^ (m + 1) * (d ^ m - 1) := by
    simpa only [C.escapeNumerator_without_eq, zero, zero_add] using right
  refine ⟨left, ?_, ?_, gt, gf, (catalogIrredundant_iff_forall_pos C).mpr ?_⟩
  · change C.escapeRate _ = _
    rw [Catalog.escapeRate, left, escapeDenominator_eq,
      show (arena m d).card = d ^ (m + 1) by
        change Fintype.card ((Fin m → ZMod d) × ZMod d) = _
        rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card, pow_succ],
      Nat.cast_mul, Nat.cast_mul, mul_div_mul_left _ _ (by positivity)]
  · change C.escapeRate C.fullIndexSet = _
    rw [Catalog.escapeRate, zero, Nat.cast_zero, zero_div]
  · intro b
    have hpow : 1 < d ^ m := one_lt_pow₀ (by omega) (by omega)
    have hpos : 0 < d ^ m - 1 := by omega
    have hpos' : 0 < d - 1 := by omega
    cases b
    · rw [gf]; positivity
    · rw [gt]; positivity

example : (arena 2 2).State := ((fun _ => 0), 1)
example : CatalogIrredundant (experiment 2 2 (by omega) (by omega)) :=
  (shift_completion (m := 2) (d := 2) (by omega) (by omega)).2.2.2.2.2

#print axioms marginal_boundary
#print axioms shift_completion

end D5.S3.Quantum.Entanglement.GHZ.FourierEscape
