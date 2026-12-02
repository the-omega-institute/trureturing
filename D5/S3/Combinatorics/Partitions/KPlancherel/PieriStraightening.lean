/- GID: D5/S3/Combinatorics/Partitions/KPlancherel/PieriStraightening
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Partitions/KPlancherel/PieriStraightening
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Signed root straightening along repeated rows in the Pieri sum. -/

import D5.S3.Combinatorics.Partitions.KPlancherel.SourcePolynomial

/-! Signed root straightening along repeated rows in the Pieri sum. -/

set_option autoImplicit false

open scoped BigOperators

namespace D5.S3.Combinatorics.Partitions.KPlancherelComplement

variable {k : ℕ}

open Omega.SquarefreeValues
open Omega.RaisingOperatorDeterminant

variable (σ : Type*) [Fintype σ] [DecidableEq σ]

noncomputable def finiteRootProduct {R ι : Type*} [CommRing R] [DecidableEq ι]
    (E : Finset (ι × ι)) : AddMonoidAlgebra R (ι → ℤ) :=
  ∏ p ∈ E, (1 - rootMonomial p)

noncomputable def evalFiniteRoots {R ι : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] (f : ℤ → R) (E : Finset (ι × ι)) (v : ι → ℤ) : R :=
  exteriorEval (fun e => ∏ a, f ((v + e) a)) (finiteRootProduct E)

theorem evalFiniteRoots_erase {R ι : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] (f : ℤ → R) {E : Finset (ι × ι)} {p : ι × ι} (hp : p ∈ E)
    (v : ι → ℤ) :
    evalFiniteRoots f E v = evalFiniteRoots f (E.erase p) v -
      evalFiniteRoots f (E.erase p) (v + (Pi.single p.1 1 - Pi.single p.2 1)) := by
  classical
  let Q := finiteRootProduct (R := R) (E.erase p)
  let x : ι → ℤ := Pi.single p.1 1 - Pi.single p.2 1
  have hprod : finiteRootProduct (R := R) E = (1 - rootMonomial p) * Q := by
    dsimp only [Q, finiteRootProduct]
    rw [mul_comm, Finset.prod_erase_mul _ _ hp]
  unfold evalFiniteRoots
  rw [hprod, sub_mul, one_mul, map_sub]
  congr 1
  change exteriorEval (fun e => ∏ a, f ((v + e) a))
    (AddMonoidAlgebra.single x 1 * Q) = exteriorEval (fun e => ∏ a, f ((v + x + e) a)) Q
  induction Q using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [mul_add, map_add, ha, hb, map_add]
  | single a c =>
    simp only [AddMonoidAlgebra.single_mul_single, one_mul, exteriorEval,
      AddMonoidAlgebra.liftNC_single, AddMonoidHom.id_apply, Multiplicative.toAdd,
      Equiv.symm_apply_apply, add_assoc]

private theorem evalFiniteRoots_reindex {R ι : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] (f : ℤ → R) (E : Finset (ι × ι)) (s : Equiv.Perm ι)
    (hE : E.map (Equiv.prodCongr s s).toEmbedding = E) (v : ι → ℤ) :
    evalFiniteRoots f E v = evalFiniteRoots f E (v ∘ s) := by
  classical
  let F : (ι → ℤ) →+ (ι → ℤ) :=
    { toFun := fun e => e ∘ s.symm
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hb (a : ι) : F (Pi.single a 1) = Pi.single (s a) 1 := by
    ext b
    change (Pi.single a 1 : ι → ℤ) (s.symm b) = (Pi.single (s a) 1 : ι → ℤ) b
    simp only [Pi.single_apply, s.symm_apply_eq]
  have hMap : AddMonoidAlgebra.mapDomainRingHom R F (finiteRootProduct E) =
      finiteRootProduct (E.map (Equiv.prodCongr s s).toEmbedding) := by
    unfold finiteRootProduct
    rw [map_prod, Finset.prod_map]
    apply Finset.prod_congr rfl
    intro a _
    rw [map_sub, map_one]
    congr 1
    change AddMonoidAlgebra.mapDomain F (AddMonoidAlgebra.single _ 1) =
      AddMonoidAlgebra.single (Pi.single (s a.1) 1 - Pi.single (s a.2) 1) 1
    rw [AddMonoidAlgebra.mapDomain_single, map_sub, hb, hb]
  unfold evalFiniteRoots
  conv_lhs => rw [← hE, ← hMap]
  rw [exteriorEval_mapDomain]
  congr 2
  funext e
  change (∏ a, f (v a + e (s.symm a))) = ∏ a, f (v (s a) + e a)
  rw [← Equiv.prod_comp s (fun a => f (v a + e (s.symm a)))]
  simp only [Equiv.symm_apply_apply]


theorem evalFiniteRoots_twin {R ι : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] (f : ℤ → R) (E : Finset (ι × ι)) (a b : ι) (hab : a ≠ b)
    (hp : (a, b) ∈ E)
    (hs : let s := Equiv.swap a b
      (E.erase (a, b)).map (Equiv.prodCongr s s).toEmbedding = E.erase (a, b))
    (v : ι → ℤ) :
    let x : ι → ℤ := Pi.single a 1 - Pi.single b 1
    evalFiniteRoots f E (v ∘ Equiv.swap a b - x) = -evalFiniteRoots f E v := by
  classical
  let s := Equiv.swap a b
  let x : ι → ℤ := Pi.single a 1 - Pi.single b 1
  change evalFiniteRoots f E (v ∘ s - x) = _
  have h (w : ι → ℤ) := evalFiniteRoots_reindex f (E.erase (a, b)) s hs w
  have hx : (v + x) ∘ s = v ∘ s - x := by
    funext c
    by_cases ha : c = a
    · subst c
      simp [s, x, hab, Ne.symm hab, sub_eq_add_neg]
    · by_cases hb : c = b
      · subst c
        simp [s, x, hab, Ne.symm hab, sub_eq_add_neg]
      · simp [s, x, ha, hb, Equiv.swap_apply_of_ne_of_ne]
  rw [evalFiniteRoots_erase f hp, evalFiniteRoots_erase f hp]
  change evalFiniteRoots f _ (v ∘ s - x) - evalFiniteRoots f _ (v ∘ s - x + x) =
    -(evalFiniteRoots f _ v - evalFiniteRoots f _ (v + x))
  rw [sub_add_cancel, ← hx, ← h (v + x), ← h v]
  abel

theorem evalFiniteRoots_twin_zero {R ι : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] (f : ℤ → R) (E : Finset (ι × ι)) (a b : ι) (hab : a ≠ b)
    (hp : (a, b) ∈ E)
    (hs : let s := Equiv.swap a b
      (E.erase (a, b)).map (Equiv.prodCongr s s).toEmbedding = E.erase (a, b))
    (v : ι → ℤ) (hv : v a + 1 = v b) : evalFiniteRoots f E v = 0 := by
  classical
  let s := Equiv.swap a b
  let x : ι → ℤ := Pi.single a 1 - Pi.single b 1
  have hx : v ∘ s = v + x := by
    funext c
    by_cases ha : c = a
    · subst c
      simp [s, x, hab, hv]
    · by_cases hb : c = b
      · subst c
        simp [s, x, Ne.symm hab, ← hv]
      · simp [s, x, ha, hb, Equiv.swap_apply_of_ne_of_ne]
  rw [evalFiniteRoots_erase f hp]
  change evalFiniteRoots f _ v - evalFiniteRoots f _ (v + x) = 0
  rw [← hx, ← evalFiniteRoots_reindex f _ s hs v, sub_self]

noncomputable def incrementedRowRoots (k : ℕ) (A : List ℕ) (b : Fin A.length) :
    Finset (Fin A.length × Fin A.length) :=
  (raisingPairs k A).filter fun p => p.1 ≠ b ∨ p.2.val + A.get p.1 < p.1.val + k

noncomputable def boundaryInto (k : ℕ) (A : List ℕ) (a : Fin A.length) :
    Finset (Fin A.length × Fin A.length) :=
  (raisingPairs k A).filter fun p => p.2 = a ∧ p.2.val + A.get p.1 = p.1.val + k

private theorem boundaryInto_eq_singleton (k : ℕ) {A : List ℕ} (hs : A.SortedGE)
    {a : Fin A.length} {p : Fin A.length × Fin A.length} (hp : p ∈ boundaryInto k A a) :
    boundaryInto k A a = {p} := by
  classical
  refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hp, fun q hq => ?_⟩
  have h₁ := (Finset.mem_filter.mp hp).2
  have h₂ := (Finset.mem_filter.mp hq).2
  have hsrc : p.1 = q.1 := by
    apply (crossThreshold_strictMono k hs).injective
    unfold crossThreshold
    have ht : p.2.val = q.2.val := congrArg Fin.val (h₁.1.trans h₂.1.symm)
    omega
  exact Prod.ext hsrc.symm (h₂.1.trans h₁.1.symm)

private theorem equalAdjacentRows_symmetric_roots (k : ℕ) (A : List ℕ)
    (a b : Fin A.length) (hab : b.val = a.val + 1) (heq : A.get a = A.get b)
    (hwidth : A.get b < k) :
    let E := incrementedRowRoots k A b \ boundaryInto k A a
    let s := Equiv.swap a b
    (a, b) ∈ E ∧ (E.erase (a, b)).map (Equiv.prodCongr s s).toEmbedding = E.erase (a, b) := by
  classical
  let E := incrementedRowRoots k A b \ boundaryInto k A a
  let s := Equiv.swap a b
  change (a, b) ∈ E ∧ (E.erase (a, b)).map (Equiv.prodCongr s s).toEmbedding = E.erase (a, b)
  have hn : a ≠ b := by intro h; subst b; omega
  have hmem (x y : Fin A.length) :
      (x, y) ∈ E ↔
        x.val < y.val ∧ y.val + A.get x ≤ x.val + k ∧
          (x = b → y.val + A.get x < x.val + k) ∧
          (y = a → y.val + A.get x < x.val + k) := by
    unfold E incrementedRowRoots boundaryInto raisingPairs
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
    constructor
    · rintro ⟨⟨⟨hxy, hle⟩, hout⟩, hin⟩
      refine ⟨hxy, hle, ?_, ?_⟩
      · intro hx
        exact hout.resolve_left (not_not_intro hx)
      · intro hy
        have hne : y.val + A.get x ≠ x.val + k := fun h => hin ⟨⟨hxy, hle⟩, hy, h⟩
        omega
    · rintro ⟨hxy, hle, hout, hin⟩
      refine ⟨⟨⟨hxy, hle⟩, or_iff_not_imp_left.mpr (fun h => hout (not_not.mp h))⟩, ?_⟩
      rintro ⟨_, hy, he⟩
      exact (hin hy).ne he
  refine ⟨(hmem a b).mpr ⟨by omega, by omega, by simp [hn], by simp [Ne.symm hn]⟩, ?_⟩
  have hinv (x : Fin A.length) : s (s x) = x := Equiv.swap_apply_self a b x
  have he (x y : Fin A.length) :
      (s x, s y) ∈ E.erase (a, b) ↔ (x, y) ∈ E.erase (a, b) := by
    have aux (x y : Fin A.length) (hx : x ≠ a) (hxb : x ≠ b)
        (hy : y ≠ a) (hyb : y ≠ b) :
        s x = x ∧ s y = y :=
      ⟨Equiv.swap_apply_of_ne_of_ne hx hxb, Equiv.swap_apply_of_ne_of_ne hy hyb⟩
    have hv (x : Fin A.length) (hx : x ≠ a) (hy : x ≠ b) :
        x.val ≠ a.val ∧ x.val ≠ b.val :=
      ⟨fun h => hx (Fin.ext h), fun h => hy (Fin.ext h)⟩
    by_cases hxa : x = a
    · subst x
      by_cases hya : y = a
      · subst y
        simp [s, hmem, hn, Ne.symm hn]
      · by_cases hyb : y = b
        · subst y
          simp [s, hmem, hn, Ne.symm hn]
          omega
        · obtain ⟨ha, hb⟩ := hv y hya hyb
          simp only [s, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hya hyb,
            Finset.mem_erase, hmem, heq]
          simp [hn, Ne.symm hn, hya, hyb]
          omega
    · by_cases hxb : x = b
      · subst x
        by_cases hya : y = a
        · subst y
          simp [s, hmem, hn, Ne.symm hn]
          omega
        · by_cases hyb : y = b
          · subst y
            simp [s, hmem, hn, Ne.symm hn]
          · obtain ⟨ha, hb⟩ := hv y hya hyb
            simp only [s, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hya hyb,
              Finset.mem_erase, hmem, heq]
            simp [hn, Ne.symm hn, hya, hyb]
            omega
      · by_cases hya : y = a
        · subst y
          obtain ⟨ha, hb⟩ := hv x hxa hxb
          simp [s, hmem, hn, Ne.symm hn, hxa, hxb, Equiv.swap_apply_of_ne_of_ne hxa hxb]
          omega
        · by_cases hyb : y = b
          · subst y
            obtain ⟨ha, hb⟩ := hv x hxa hxb
            simp [s, hmem, hn, Ne.symm hn, hxa, hxb, Equiv.swap_apply_of_ne_of_ne hxa hxb]
            omega
          · rw [(aux x y hxa hxb hya hyb).1, (aux x y hxa hxb hya hyb).2]
  ext ⟨x, y⟩
  constructor
  · intro h
    obtain ⟨⟨u, v⟩, huv, hxy⟩ := Finset.mem_map.mp h
    change (s u, s v) = (x, y) at hxy
    rw [← hxy]
    exact (he u v).mpr huv
  · intro h
    exact Finset.mem_map.mpr ⟨(s x, s y), (he x y).mpr h, Prod.ext (hinv x) (hinv y)⟩

def integerRows (A : List ℕ) (a : Fin A.length) : ℤ := A.get a

/-- Straighten a single increment in the later of two equal adjacent rows.
The earlier incoming boundary determines the new increment. The old outgoing
boundary stays erased and is restored separately along the adjacent-row sequence. -/
private theorem equalAdjacentRows_increment_eval {R : Type*} [CommRing R]
    (f : ℤ → R) (k : ℕ) {A : List ℕ} (hs : A.SortedGE)
    (a b : Fin A.length) (hab : b.val = a.val + 1) (heq : A.get a = A.get b)
    (hwidth : A.get b < k) :
    let E := incrementedRowRoots k A b
    let S := boundaryInto k A a
    let v : Fin A.length → ℤ := integerRows A + Pi.single b 1
    (S = ∅ → evalFiniteRoots f E v = 0) ∧
      ∀ p ∈ S, evalFiniteRoots f E v =
        evalFiniteRoots f (E \ S) (integerRows A + Pi.single p.1 1) := by
  classical
  dsimp only
  let E := incrementedRowRoots k A b
  let S := boundaryInto k A a
  let v : Fin A.length → ℤ := integerRows A + Pi.single b 1
  change (S = ∅ → evalFiniteRoots f E v = 0) ∧
    ∀ p ∈ S, evalFiniteRoots f E v =
      evalFiniteRoots f (E \ S) (integerRows A + Pi.single p.1 1)
  have hne : a ≠ b := by intro h; subst b; omega
  obtain ⟨hroot, hsym⟩ := equalAdjacentRows_symmetric_roots k A a b hab heq hwidth
  have heqz : integerRows A a = integerRows A b := congrArg (fun n : ℕ => (n : ℤ)) heq
  have hv : v a + 1 = v b := by
    simp [v, hne, heqz]
  have hzero := evalFiniteRoots_twin_zero f (E \ S) a b hne hroot hsym v hv
  constructor
  · intro hS
    simpa [hS] using hzero
  · intro p hp
    have hp' := Finset.mem_filter.mp hp
    have ht := hp'.2.1
    have hlt : p.1.val < a.val := by
      have he := hp'.1
      simp only [raisingPairs, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at he
      simpa only [ht] using he.1
    have hpa : p.1 ≠ a := by intro he; simp [he] at hlt
    have hpb : p.1 ≠ b := by intro he; simp [he] at hlt; omega
    have hpE : p ∈ E := Finset.mem_filter.mpr ⟨hp'.1, Or.inl hpb⟩
    have hS : S = {p} := boundaryInto_eq_singleton k hs hp
    have hES : E.erase p = E \ S := by rw [hS, Finset.sdiff_singleton_eq_erase]
    rw [evalFiniteRoots_erase f hpE, hES, hzero, zero_sub]
    let w : Fin A.length → ℤ := v + (Pi.single p.1 1 - Pi.single p.2 1)
    have hw := evalFiniteRoots_twin f (E \ S) a b hne hroot hsym w
    rw [← hw]
    congr 1
    funext c
    by_cases ha : c = a
    · subst c
      simp [w, v, ht, hne, heqz, Ne.symm hne, Ne.symm hpb, Ne.symm hpa]
    · by_cases hb : c = b
      · subst c
        simp [w, v, ht, hne, heqz, Ne.symm hne, Ne.symm hpa, Ne.symm hpb]
      · simp [w, v, ht, ha, hb, Equiv.swap_apply_of_ne_of_ne]

def raisingBoundary (k : ℕ) (A : List ℕ) (b : Fin A.length) : ℕ :=
  b.val + k - A.get b

private theorem incrementedRowRoots_eq_erase (k : ℕ) {A : List ℕ} (b c : Fin A.length)
    (hc : c.val = raisingBoundary k A b) (hw : A.get b < k) :
    incrementedRowRoots k A b = (raisingPairs k A).erase (b, c) := by
  classical
  have hc' : c.val + A.get b = b.val + k := by unfold raisingBoundary at hc; omega
  ext ⟨i, j⟩
  simp only [incrementedRowRoots, Finset.mem_filter, Finset.mem_erase]
  have hmem : (i, j) ∈ raisingPairs k A → j.val + A.get i ≤ i.val + k := by
    simp only [raisingPairs, Finset.mem_filter, Finset.mem_univ, true_and]
    exact And.right
  constructor
  · rintro ⟨h, hne⟩
    refine ⟨?_, h⟩
    intro he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact hne.elim (fun h => h rfl) (hc'.not_lt)
  · rintro ⟨hne, h⟩
    refine ⟨h, ?_⟩
    by_cases hi : i = b
    · subst i
      have hj : j.val ≠ c.val := fun h => hne (Prod.ext rfl (Fin.ext h))
      exact Or.inr (by have := hmem h; omega)
    · exact Or.inl hi

private theorem equalAdjacentRows_symmetric_of_eq_after (k : ℕ) (A : List ℕ) (a b : Fin A.length)
    (hab : b.val = a.val + 1) (heq : A.get a = A.get b) (hwidth : A.get b < k)
    (E : Finset (Fin A.length × Fin A.length))
    (horder : ∀ p ∈ E, p.1 < p.2)
    (hE : ∀ p : Fin A.length × Fin A.length, a.val ≤ p.2.val →
      (p ∈ E ↔ p ∈ incrementedRowRoots k A b \ boundaryInto k A a)) :
    let s := Equiv.swap a b
    (a, b) ∈ E ∧ (E.erase (a, b)).map (Equiv.prodCongr s s).toEmbedding = E.erase (a, b) := by
  classical
  let E₀ := incrementedRowRoots k A b \ boundaryInto k A a
  let s := Equiv.swap a b
  obtain ⟨hab₀, hsym⟩ := equalAdjacentRows_symmetric_roots k A a b hab heq hwidth
  change (E₀.erase (a, b)).map (Equiv.prodCongr s s).toEmbedding = E₀.erase (a, b) at hsym
  refine ⟨(hE (a, b) (by change a.val ≤ b.val; omega)).mpr hab₀, ?_⟩
  have hinv (x : Fin A.length) : s (s x) = x := Equiv.swap_apply_self a b x
  have hfix (x : Fin A.length) (hx : x.val < a.val) : s x = x := by
    exact Equiv.swap_apply_of_ne_of_ne (by intro h; subst x; omega)
      (by intro h; subst x; omega)
  have htake (p : Fin A.length × Fin A.length) (hp : p ∈ E.erase (a, b)) :
      (s p.1, s p.2) ∈ E.erase (a, b) := by
    by_cases h : a.val ≤ p.2.val
    · have h' : a.val ≤ (s p.2).val := by
        by_contra! hs
        have hf := hfix (s p.2) hs
        rw [hinv] at hf
        have hv := congrArg Fin.val hf
        omega
      have h₀ : p ∈ E₀.erase (a, b) := by
        rw [Finset.mem_erase] at hp ⊢
        exact ⟨hp.1, (hE p h).mp hp.2⟩
      have hs₀ : (s p.1, s p.2) ∈ E₀.erase (a, b) := by
        rw [← hsym]
        exact Finset.mem_map.mpr ⟨p, h₀, rfl⟩
      rw [Finset.mem_erase] at hs₀ ⊢
      exact ⟨hs₀.1, (hE _ h').mpr hs₀.2⟩
    · have hlt : p.1.val < p.2.val := horder p (Finset.mem_of_mem_erase hp)
      simpa only [hfix p.1 (by omega), hfix p.2 (by omega), Prod.mk.eta] using hp
  ext ⟨x, y⟩
  constructor
  · intro hm
    obtain ⟨p, hp, hp'⟩ := Finset.mem_map.mp hm
    change (s p.1, s p.2) = (x, y) at hp'
    rw [← hp']
    exact htake p hp
  · intro hm
    exact Finset.mem_map.mpr ⟨(s x, s y), htake _ hm, Prod.ext (hinv x) (hinv y)⟩

inductive AdjacentRowSuffix (k : ℕ) (A : List ℕ) :
    Fin A.length → Fin A.length → Prop
  | terminal (a b) (hab : b.val = a.val + 1) (heq : A.get a = A.get b)
      (h : A.length ≤ raisingBoundary k A b) : AdjacentRowSuffix k A a b
  | step (a b c d) (hab : b.val = a.val + 1) (heq : A.get a = A.get b)
      (hc : c.val = raisingBoundary k A b) (h : AdjacentRowSuffix k A c d) :
      AdjacentRowSuffix k A a b

private theorem incrementedRowRoots_eq_of_le_boundary (k : ℕ) {A : List ℕ} (b : Fin A.length)
    (hb : A.length ≤ raisingBoundary k A b) :
    incrementedRowRoots k A b = raisingPairs k A := by
  classical
  ext ⟨i, j⟩
  simp only [incrementedRowRoots, Finset.mem_filter, and_iff_left_iff_imp]
  intro _
  by_cases h : i = b
  · subst i
    exact Or.inr (by have := j.isLt; unfold raisingBoundary at hb; omega)
  · exact Or.inl h

private theorem AdjacentRowSuffix.adjacent {k : ℕ} {A : List ℕ} {a b : Fin A.length}
    (h : AdjacentRowSuffix k A a b) : b.val = a.val + 1 := by
  cases h <;> assumption

/-- The defect vanishes after each outgoing boundary is expanded along the
sequence of adjacent equal rows. Roots strictly above the first pair may vary. -/
private theorem evalFiniteRoots_zero_of_adjacentRowSuffix {R : Type*} [CommRing R]
    (f : ℤ → R) {k : ℕ} {A : List ℕ} (hs : A.SortedGE)
    (hw : ∀ b : Fin A.length, A.get b < k) {a b : Fin A.length}
    (h : AdjacentRowSuffix k A a b) (E : Finset (Fin A.length × Fin A.length))
    (horder : ∀ p ∈ E, p.1 < p.2)
    (hE : ∀ p : Fin A.length × Fin A.length, a.val ≤ p.2.val →
      (p ∈ E ↔ p ∈ raisingPairs k A \ boundaryInto k A a))
    (v : Fin A.length → ℤ) (hv : v a + 1 = v b)
    (hafter : ∀ u : Fin A.length, b.val < u.val → v u = integerRows A u) :
    evalFiniteRoots f E v = 0 := by
  classical
  induction h generalizing E v with
  | terminal a b hab heq ht =>
    have hinc := incrementedRowRoots_eq_of_le_boundary k b ht
    have hn : a ≠ b := fun he => by have := congrArg Fin.val he; omega
    obtain ⟨hroot, hsym⟩ :=
      equalAdjacentRows_symmetric_of_eq_after k A a b hab heq (hw b) E horder
        (fun p hp => by rw [hinc]; exact hE p hp)
    exact evalFiniteRoots_twin_zero f E a b hn hroot hsym v hv
  | step a b c d hab heq hc hcd ih =>
    have hn : a ≠ b := fun he => by have := congrArg Fin.val he; omega
    have hbc : b.val < c.val := by have := hw b; unfold raisingBoundary at hc; omega
    have hac : a.val < c.val := by omega
    have hcd' := hcd.adjacent
    have hroot : (b, c) ∈ raisingPairs k A := by
      simp only [raisingPairs, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
      refine ⟨hbc, ?_⟩
      unfold raisingBoundary at hc
      have := hw b
      omega
    have hout : (b, c) ∈ E := by
      apply (hE _ hac.le).mpr
      exact Finset.mem_sdiff.mpr ⟨hroot, fun h =>
        (Nat.ne_of_gt hac) (congrArg Fin.val (Finset.mem_filter.mp h).2.1)⟩
    let P := E.erase (b, c)
    have horder' (p : Fin A.length × Fin A.length) (hp : p ∈ P) : p.1 < p.2 :=
      horder p (Finset.mem_of_mem_erase hp)
    have hE' (p : Fin A.length × Fin A.length) (hp : a.val ≤ p.2.val) :
        p ∈ P ↔ p ∈ incrementedRowRoots k A b \ boundaryInto k A a := by
      rw [incrementedRowRoots_eq_erase k b c hc (hw b)]
      simp only [P, Finset.mem_erase, Finset.mem_sdiff, hE p hp]
      tauto
    obtain ⟨hroot', hsym⟩ :=
      equalAdjacentRows_symmetric_of_eq_after k A a b hab heq (hw b) P horder' hE'
    rw [evalFiniteRoots_erase f hout, evalFiniteRoots_twin_zero f P a b hn hroot' hsym v hv]
    have hroot₀ : (b, c) ∈ boundaryInto k A c := by
      refine Finset.mem_filter.mpr ⟨hroot, rfl, ?_⟩
      change c.val + A.get b = b.val + k
      unfold raisingBoundary at hc
      have := hw b
      omega
    have hB := boundaryInto_eq_singleton k hs hroot₀
    have hP (p : Fin A.length × Fin A.length) (hp : c.val ≤ p.2.val) :
        p ∈ P ↔ p ∈ raisingPairs k A \ boundaryInto k A c := by
      have hp' : a.val ≤ p.2.val := by omega
      have hout' : p ∉ boundaryInto k A a := by
        intro hm
        have he := congrArg Fin.val (Finset.mem_filter.mp hm).2.1
        omega
      simp only [P, Finset.mem_erase, hE p hp', Finset.mem_sdiff, hout', hB,
        Finset.mem_singleton]
      tauto
    let w : Fin A.length → ℤ := v + (Pi.single b 1 - Pi.single c 1)
    have hbd : b ≠ d := fun e => by have := congrArg Fin.val e; omega
    have hbc' : b ≠ c := fun e => by have := congrArg Fin.val e; omega
    have hcd₀ : c ≠ d := fun e => by have := congrArg Fin.val e; omega
    have hd_eq : A.get c = A.get d := by cases hcd <;> assumption
    have hlen : integerRows A c = integerRows A d := congrArg (fun n : ℕ => (n : ℤ)) hd_eq
    have hw0 : w c + 1 = w d := by
      simp [w, Ne.symm hbc', Ne.symm hbd, Ne.symm hcd₀,
        hafter c hbc, hafter d (by omega), hlen]
    have hwafter (u : Fin A.length) (hu : d.val < u.val) : w u = integerRows A u := by
      have hub : u ≠ b := fun e => by have := congrArg Fin.val e; omega
      have huc : u ≠ c := fun e => by have := congrArg Fin.val e; omega
      simp [w, hub, huc, hafter u (by omega)]
    change 0 - evalFiniteRoots f P w = 0
    rw [ih P horder' hP w hw0 hwafter, sub_zero]

private theorem AdjacentRowSuffix.eq_width {k : ℕ} {A : List ℕ} {a b : Fin A.length}
    (h : AdjacentRowSuffix k A a b) : A.get a = A.get b := by
  cases h <;> assumption

private theorem evalFiniteRoots_restore_boundary {R : Type*} [CommRing R]
    (f : ℤ → R) {k : ℕ} {A : List ℕ} (hs : A.SortedGE)
    (hw : ∀ b : Fin A.length, A.get b < k) {a b : Fin A.length}
    (h : AdjacentRowSuffix k A a b) (v : Fin A.length → ℤ)
    (hafter : ∀ u : Fin A.length, b.val < u.val → v u = integerRows A u) :
    evalFiniteRoots f (incrementedRowRoots k A b \ boundaryInto k A a) v =
      evalFiniteRoots f (raisingPairs k A \ boundaryInto k A a) v := by
  classical
  cases h with
  | terminal a b hab heq ht => rw [incrementedRowRoots_eq_of_le_boundary k b ht]
  | step a b c d hab heq hc hcd =>
    let E := raisingPairs k A \ boundaryInto k A a
    have hbc : b.val < c.val := by unfold raisingBoundary at hc; have := hw b; omega
    have hc' : c.val + A.get b = b.val + k := by unfold raisingBoundary at hc; have := hw b; omega
    have hac : a.val < c.val := by omega
    have hd := hcd.adjacent
    have hroot : (b, c) ∈ raisingPairs k A := by
      simp only [raisingPairs, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
      exact ⟨hbc, hc'.le⟩
    have hrootB : (b, c) ∈ boundaryInto k A c := Finset.mem_filter.mpr ⟨hroot, rfl, hc'⟩
    have hbnd := boundaryInto_eq_singleton k hs hrootB
    have hp : (b, c) ∈ E := Finset.mem_sdiff.mpr ⟨hroot, fun h =>
      (Nat.ne_of_gt hac) (congrArg Fin.val (Finset.mem_filter.mp h).2.1)⟩
    have hgraph : incrementedRowRoots k A b \ boundaryInto k A a = E.erase (b, c) := by
      rw [incrementedRowRoots_eq_erase k b c hc (hw b)]
      ext q
      simp only [E, Finset.mem_erase, Finset.mem_sdiff]
      tauto
    rw [hgraph, evalFiniteRoots_erase f hp]
    let w : Fin A.length → ℤ := v + (Pi.single b 1 - Pi.single c 1)
    have hout (q : Fin A.length × Fin A.length) (hq : c.val ≤ q.2.val) :
        q ∈ E.erase (b, c) ↔ q ∈ raisingPairs k A \ boundaryInto k A c := by
      have hqa : q ∉ boundaryInto k A a := by
        intro h
        have ht := congrArg Fin.val (Finset.mem_filter.mp h).2.1
        omega
      simp only [E, Finset.mem_erase, Finset.mem_sdiff, hqa, hbnd, Finset.mem_singleton]
      tauto
    have horder (q : Fin A.length × Fin A.length) (hq : q ∈ E.erase (b, c)) :
        q.1 < q.2 := by
      have he := (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hq)).1
      exact (Finset.mem_filter.mp he).2.1
    have hneq (u z : Fin A.length) (hu : u.val < z.val) : z ≠ u :=
      fun h => (Nat.ne_of_gt hu) (congrArg Fin.val h)
    have hlen : integerRows A c = integerRows A d :=
      congrArg (fun n : ℕ => (n : ℤ)) hcd.eq_width
    have hv : w c + 1 = w d := by
      simp [w, hneq b c hbc, hneq b d (by omega), hneq c d (by omega),
        hafter c hbc, hafter d (by omega), hlen]
    have hv' (u : Fin A.length) (hu : d.val < u.val) : w u = integerRows A u := by
      simp [w, hneq b u (by omega), hneq c u (by omega), hafter u (by omega)]
    rw [evalFiniteRoots_zero_of_adjacentRowSuffix f hs hw hcd _ horder hout w hv hv', sub_zero]

theorem evalFiniteRoots_incremented_of_adjacentRowSuffix {R : Type*} [CommRing R]
    (f : ℤ → R) {k : ℕ} {A : List ℕ} (hs : A.SortedGE)
    (hw : ∀ b : Fin A.length, A.get b < k) {a b : Fin A.length} (h : AdjacentRowSuffix k A a b) :
    let Y := fun c => evalFiniteRoots f (incrementedRowRoots k A c) (integerRows A + Pi.single c 1)
    (boundaryInto k A a = ∅ → Y b = 0) ∧ ∀ p ∈ boundaryInto k A a, Y b = Y p.1 := by
  classical
  dsimp only
  obtain ⟨hzero, hstep⟩ := equalAdjacentRows_increment_eval f k hs a b h.adjacent h.eq_width (hw b)
  refine ⟨hzero, fun p hp => ?_⟩
  have ht := (Finset.mem_filter.mp hp).2.1
  have he := (Finset.mem_filter.mp hp).2.2
  have hbnd : p.2.val = raisingBoundary k A p.1 := by unfold raisingBoundary; omega
  have ha : p.1.val < a.val := by
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1
    simpa only [ht] using Fin.lt_def.mp hlt
  rw [hstep p hp, evalFiniteRoots_restore_boundary f hs hw h]
  · rw [boundaryInto_eq_singleton k hs hp, Finset.sdiff_singleton_eq_erase,
      incrementedRowRoots_eq_erase k p.1 p.2 hbnd (hw p.1)]
  · intro u hu
    have hne : u ≠ p.1 := fun h' => by have := congrArg Fin.val h'; have := h.adjacent; omega
    simp [hne]

omit [Fintype σ] [DecidableEq σ] in
private theorem rowRaisingProduct_eq_finiteRootProduct (k : ℕ) (A : List ℕ) :
    rowRaisingProduct σ k A = finiteRootProduct (raisingPairs k A) := by
  classical
  unfold rowRaisingProduct rootFactors finiteRootProduct raisingPairs
  rw [Finset.prod_filter, ← Finset.univ_product_univ, Finset.prod_product]
  rfl

private theorem raisingPolynomialRowsShifted_eq_evalFiniteRoots (k : ℕ) (A : List ℕ)
    (v : Fin A.length → ℤ) :
    raisingPolynomialRowsShifted σ k A v =
      evalFiniteRoots (completeAt σ) (raisingPairs k A) (integerRows A + v) := by
  rw [raisingPolynomialRowsShifted, evalFiniteRoots, rowRaisingProduct_eq_finiteRootProduct]
  congr 2
  funext e
  unfold rowShiftEval
  refine Finset.prod_congr rfl fun a _ => ?_
  change completeAt σ (integerRows A a + (e a + v a)) =
    completeAt σ (integerRows A a + v a + e a)
  rw [add_comm (e a), add_assoc]

private theorem incrementedRowRoots_eq_of_incoming (k : ℕ) (A : List ℕ)
    {a : Fin A.length} (ha : a ∈ incomingRows k A 0) :
    incrementedRowRoots k A a = raisingPairs k A := by
  classical
  have ht : (A.length : ℤ) + A.get a ≤ a.val + k := by
    have h := (Finset.mem_filter.mp ha).2
    unfold crossThreshold at h
    omega
  ext ⟨u, v⟩
  simp only [incrementedRowRoots, Finset.mem_filter, and_iff_left_iff_imp]
  intro _
  by_cases he : u = a
  · subst u
    exact Or.inr (by have := v.isLt; omega)
  · exact Or.inl he

theorem raisingPolynomialRows_append_one_eq_incrementedRowRoots (k : ℕ) (A : List ℕ) :
    MvPolynomial.hsymm σ ℚ 1 * raisingPolynomialRows σ k A =
      raisingPolynomialRows σ k (A ++ [1]) +
        ∑ a ∈ incomingRows k A 0,
          evalFiniteRoots (completeAt σ) (incrementedRowRoots k A a)
            (integerRows A + Pi.single a 1) := by
  rw [raisingPolynomialRows_append_one]
  congr 1
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [raisingPolynomialRowsShifted_eq_evalFiniteRoots,
    incrementedRowRoots_eq_of_incoming k A ha]

end D5.S3.Combinatorics.Partitions.KPlancherelComplement
