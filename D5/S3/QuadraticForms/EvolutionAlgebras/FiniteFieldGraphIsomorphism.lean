/- GID: D5/S3/QuadraticForms/EvolutionAlgebras/FiniteFieldGraphIsomorphism
   generality: G
   mirror-B: D5/B/S3/QuadraticForms/EvolutionAlgebras/FiniteFieldGraphIsomorphism
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Fixed-field evolution-algebra isomorphism and graph encodings. -/

module

public import D5.S3.QuadraticForms.EvolutionAlgebras.RationalHassePrinciple
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.List.ProdSigma

/-! Isomorphism of perfect evolution algebras in supplied natural coordinates. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.QuadraticForms.EvolutionAlgebras.FiniteFieldGraphIsomorphism

open RationalHassePrinciple
open scoped BigOperators

variable {K I J : Type*} [Field K]

/-- Two directed relations on the basis indices decorated by field units.
The matrix is indexed by output row and input column. -/
def relations (g : Kˣ) (C : Matrix I I K) (k : Fin 2) (x y : I × Kˣ) : Prop :=
  if k = 0 then y = (x.1, x.2 * g)
  else (y.2 : K) = C y.1 x.1 * (x.2 : K) ^ 2

private theorem generator_exists [Finite K] : ∃ g : Kˣ, ∀ a : Kˣ, ∃ t : ℕ, g ^ t = a := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  exact ⟨g, fun a => mem_powers_iff_mem_zpowers.mpr (hg a)⟩

private theorem fibre_form {g : Kˣ} (hg : ∀ a : Kˣ, ∃ t : ℕ, g ^ t = a)
    {C : Matrix I I K} {D : Matrix J J K} (f : I × Kˣ ≃ J × Kˣ)
    (hf : ∀ k x y, relations g C k x y ↔ relations g D k (f x) (f y)) :
    ∃ e : I ≃ J, ∃ d : I → Kˣ, ∀ i a, f (i, a) = (e i, d i * a) := by
  have step (i : I) (a : Kˣ) : f (i, a * g) = ((f (i, a)).1, (f (i, a)).2 * g) := by
    have h := (hf 0 (i, a) (i, a * g)).mp (by simp [relations])
    simpa [relations] using h
  have form (i : I) (a : Kˣ) : f (i, a) = ((f (i, 1)).1, (f (i, 1)).2 * a) := by
    obtain ⟨t, rfl⟩ := hg a
    induction t with
    | zero => simp
    | succ t ih => rw [pow_succ, step, ih, mul_assoc]
  let p : I → J := fun i => (f (i, 1)).1
  let d : I → Kˣ := fun i => (f (i, 1)).2
  have hp : Function.Bijective p := by
    constructor
    · intro i j h
      have h' : f (i, (d i)⁻¹) = f (j, (d j)⁻¹) := by
        rw [form i (d i)⁻¹, form j (d j)⁻¹]
        change (p i, d i * (d i)⁻¹) = (p j, d j * (d j)⁻¹)
        simp [h]
      exact congrArg Prod.fst (f.injective h')
    · intro j
      obtain ⟨⟨i,a⟩, hi⟩ := f.surjective (j, 1)
      rw [form] at hi
      exact ⟨i, congrArg Prod.fst hi⟩
  exact ⟨Equiv.ofBijective p hp, d, form⟩

private theorem relations_iff_monomial {g : Kˣ} (hg : ∀ a : Kˣ, ∃ t : ℕ, g ^ t = a)
    {C : Matrix I I K} {D : Matrix J J K} :
    (∃ f : I × Kˣ ≃ J × Kˣ, ∀ k x y, relations g C k x y ↔ relations g D k (f x) (f y)) ↔
    ∃ e : I ≃ J, ∃ d : I → Kˣ, ∀ i j,
      C j i * (d j : K) = (d i : K) ^ 2 * D (e j) (e i) := by
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨e, d, hh⟩ := fibre_form hg f hf
    refine ⟨e, d, fun i j => ?_⟩
    have test (b : Kˣ) : (b : K) = C j i ↔
        (d j : K) * (b : K) = D (e j) (e i) * (d i : K) ^ 2 := by
      simpa [relations, hh] using hf 1 (i, 1) (j, b)
    by_cases hC : C j i = 0
    · have hD : D (e j) (e i) = 0 := by
        by_contra hn
        let b := (d j)⁻¹ * Units.mk0 (D (e j) (e i) * (d i : K) ^ 2)
          (mul_ne_zero hn (pow_ne_zero _ (d i).ne_zero))
        have hb : d j * b = Units.mk0 (D (e j) (e i) * (d i : K) ^ 2)
            (mul_ne_zero hn (pow_ne_zero _ (d i).ne_zero)) := by simp [b, ← mul_assoc]
        have ht := (test b).mpr (congrArg Units.val hb)
        exact b.ne_zero (ht.trans hC)
      simp [hC, hD]
    · simpa [mul_comm] using (test (Units.mk0 (C j i) hC)).mp rfl
  · rintro ⟨e, d, hd⟩
    let f : I × Kˣ ≃ J × Kˣ :=
      { toFun := fun x => (e x.1, d x.1 * x.2)
        invFun := fun y => (e.symm y.1, (d (e.symm y.1))⁻¹ * y.2)
        left_inv := by rintro ⟨i,a⟩; simp
        right_inv := by rintro ⟨j,b⟩; simp }
    refine ⟨f, ?_⟩
    rintro k ⟨i,a⟩ ⟨j,b⟩
    fin_cases k
    · simpa [relations, f, mul_assoc] using
        (show j = i → (b = a * g ↔ d j * b = d i * (a * g)) from
          by intro h; subst i; exact (mul_left_cancel_iff (a := d j)).symm)
    · simp only [relations, Fin.isValue, Fin.mk_one, one_ne_zero, ite_false]
      change (b : K) = C j i * (a : K)^2 ↔
        (d j : K) * (b : K) = D (e j) (e i) * ((d i : K) * (a : K))^2
      have h : D (e j) (e i) * ((d i : K) * (a : K))^2 =
          (d j : K) * (C j i * (a : K)^2) := by
        calc
          _ = ((d i : K)^2 * D (e j) (e i)) * (a : K)^2 := by ring
          _ = _ := by rw [← hd]; ring
      rw [h, mul_right_inj' (d j).ne_zero]


section GraphEncoding

variable {P Q : Type*}

/-- An arc stores its color, source, and target. -/
abbrev Arc {P : Type*} (R : Fin 2 → P → P → Prop) :=
  {t : Fin 2 × P × P // R t.1 t.2.1 t.2.2}

/-- The original vertices, and a source-side and target-side vertex for each arc. -/
abbrev Core {P : Type*} (R : Fin 2 → P → P → Prop) := P ⊕ (Bool × Arc R)

/-- The number of private leaves attached to a core vertex. -/
def leafCount {R : Fin 2 → P → P → Prop} : Core R → ℕ
  | .inl _ => 2
  | .inr (s, a) => 3 + 2 * a.val.1.val + if s then 1 else 0

/-- Every core vertex has a private set of leaves. Its size records the vertex role. -/
abbrev GraphVertex {P : Type*} (R : Fin 2 → P → P → Prop) :=
  Core R ⊕ (Σ v : Core R, Fin (leafCount v))

/-- Undirected adjacency on the core of the directed-relation encoding. -/
def coreAdj {R : Fin 2 → P → P → Prop} : Core R → Core R → Prop
  | .inl _, .inl _ => False
  | .inl x, .inr (s, a) => if s then x = a.val.2.2 else x = a.val.2.1
  | .inr (s, a), .inl x => if s then x = a.val.2.2 else x = a.val.2.1
  | .inr (s, a), .inr (t, b) => s ≠ t ∧ a = b

/-- Replace each arc by a three-edge path with tagged internal vertices, then erase the tags. -/
def simpleGraph (R : Fin 2 → P → P → Prop) : SimpleGraph (GraphVertex R) where
  Adj
    | .inl v, .inl w => coreAdj v w
    | .inl v, .inr w => v = w.1
    | .inr v, .inl w => w = v.1
    | .inr _, .inr _ => False
  symm := by
    constructor
    rintro (v | ⟨v, i⟩) (w | ⟨w, j⟩) h
    · rcases v with v | ⟨s,a⟩ <;> rcases w with w | ⟨t,b⟩
      · exact h
      · exact h
      · exact h
      · exact ⟨Ne.symm h.1, h.2.symm⟩
    · exact h
    · exact h
    · exact h
  loopless := by
    constructor
    rintro ((x | ⟨s,a⟩) | x) h
    · exact h
    · exact h.1 rfl
    · exact h

private theorem leafCount_ge {R : Fin 2 → P → P → Prop} (v : Core R) : 2 ≤ leafCount v := by
  cases v with
  | inl => exact le_rfl
  | inr a => rcases a with ⟨s,a⟩; cases s <;> simp [leafCount] <;> omega

private def IsLeaf {P : Type*} (G : SimpleGraph P) (x : P) : Prop :=
  ∃ y, ∀ z, G.Adj x z ↔ z = y

private theorem leaf_iff {R : Fin 2 → P → P → Prop} (x : GraphVertex R) :
    IsLeaf (simpleGraph R) x ↔ ∃ l, x = Sum.inr l := by
  rcases x with v | ⟨v,i⟩
  · simp only [reduceCtorEq, exists_false, iff_false]
    rintro ⟨y, hy⟩
    let a : Fin (leafCount v) := ⟨0, by have := leafCount_ge v; omega⟩
    let b : Fin (leafCount v) := ⟨1, by have := leafCount_ge v; omega⟩
    have h := ((hy (.inr ⟨v,a⟩)).mp rfl).trans ((hy (.inr ⟨v,b⟩)).mp rfl).symm
    have h' := Sigma.mk.inj_iff.mp (Sum.inr.inj h)
    have h'' : a = b := eq_of_heq h'.2
    exact Nat.zero_ne_one (congrArg Fin.val h'')
  · refine iff_of_true ⟨.inl v, ?_⟩ ⟨⟨v,i⟩, rfl⟩
    rintro (w | w)
    · change w = v ↔ Sum.inl w = Sum.inl v
      simp
    · simp [simpleGraph]

private theorem leaf_map {P Q : Type*} {G : SimpleGraph P} {H : SimpleGraph Q}
    (f : G ≃g H) (x : P) (h : IsLeaf G x) : IsLeaf H (f x) := by
  obtain ⟨y, hy⟩ := h
  refine ⟨f y, fun z => ?_⟩
  obtain ⟨z, rfl⟩ := f.surjective z
  exact f.map_rel_iff.trans ((hy z).trans f.injective.eq_iff.symm)

private theorem leaf_iso {P Q : Type*} {G : SimpleGraph P} {H : SimpleGraph Q}
    (f : G ≃g H) (x : P) : IsLeaf G x ↔ IsLeaf H (f x) :=
  ⟨leaf_map f x, fun h => by simpa using leaf_map f.symm (f x) h⟩

private def coreEquiv {R : Fin 2 → P → P → Prop} :
    Core R ≃ {x : GraphVertex R // ¬ IsLeaf (simpleGraph R) x} where
  toFun v := ⟨.inl v, by simp [leaf_iff]⟩
  invFun x := match x with
    | ⟨.inl v, _⟩ => v
    | ⟨.inr l, h⟩ => (h ((leaf_iff _).mpr ⟨l,rfl⟩)).elim
  left_inv _ := rfl
  right_inv := by
    rintro ⟨v | l, h⟩
    · rfl
    · exact (h ((leaf_iff _).mpr ⟨l,rfl⟩)).elim

private def leafEquiv {R : Fin 2 → P → P → Prop} (v : Core R) :
    Fin (leafCount v) ≃ {x // (simpleGraph R).Adj (.inl v) x ∧ IsLeaf (simpleGraph R) x} where
  toFun i := ⟨.inr ⟨v,i⟩, rfl, (leaf_iff _).mpr ⟨_, rfl⟩⟩
  invFun x := match x with
    | ⟨.inl w, _, h⟩ => by simp [leaf_iff] at h
    | ⟨.inr ⟨w,i⟩, h, _⟩ => Fin.cast (congrArg leafCount (Eq.symm h)) i
  left_inv _ := rfl
  right_inv := by
    rintro ⟨w | ⟨w,i⟩, h, hl⟩
    · simp [leaf_iff] at hl
    · change v = w at h
      subst w
      rfl

private theorem leafCount_iso {R : Fin 2 → P → P → Prop} {S : Fin 2 → Q → Q → Prop}
    (f : simpleGraph R ≃g simpleGraph S) (v : Core R) (w : Core S)
    (h : f (.inl v) = .inl w) : leafCount v = leafCount w := by
  let e := f.toEquiv.subtypeEquiv
    (p := fun x => (simpleGraph R).Adj (.inl v) x ∧ IsLeaf (simpleGraph R) x)
    (q := fun x => (simpleGraph S).Adj (.inl w) x ∧ IsLeaf (simpleGraph S) x) (fun x => by
    change (_ ∧ IsLeaf (simpleGraph R) x) ↔
       ((simpleGraph S).Adj (.inl w) (f x) ∧ IsLeaf (simpleGraph S) (f x))
    rw [← h]
    exact and_congr f.map_rel_iff.symm (leaf_iso f x))
  simpa using Fintype.card_congr ((leafEquiv v).trans (e.trans (leafEquiv w).symm))

private def pointEquiv {R : Fin 2 → P → P → Prop} : P ≃ {v : Core R // leafCount v = 2} where
  toFun x := ⟨.inl x, rfl⟩
  invFun v := match v with
    | ⟨.inl x, _⟩ => x
    | ⟨.inr (s,a), h⟩ => by cases s <;> simp [leafCount] at h <;> omega
  left_inv _ := rfl
  right_inv := by
    rintro ⟨x | ⟨s,a⟩, h⟩
    · rfl
    · cases s <;> simp [leafCount] at h <;> omega

private theorem arc_path {R : Fin 2 → P → P → Prop} (k : Fin 2) (x y : P) :
    R k x y ↔ ∃ a b : Core R, leafCount a = 3 + 2 * k.val ∧ leafCount b = 4 + 2 * k.val ∧
      coreAdj (.inl x) a ∧ coreAdj a b ∧ coreAdj b (.inl y) := by
  constructor
  · intro h
    let a : Arc R := ⟨(k,x,y), h⟩
    exact ⟨.inr (false,a), .inr (true,a), by simp [leafCount,a],
      by simp [leafCount,a]; omega, rfl, ⟨by decide,rfl⟩, rfl⟩
  · rintro ⟨a, b, ha, hb, hx, hab, hy⟩
    rcases a with a | ⟨s,a⟩
    · exact hx.elim
    rcases b with b | ⟨t,b⟩
    · exact hy.elim
    rcases hab with ⟨hst, hab⟩
    subst b
    cases s
    · have ht : t = true := by cases t <;> simp_all
      subst t
      have hk : a.val.1 = k := Fin.ext (by simp [leafCount] at ha; omega)
      change x = a.val.2.1 at hx
      change y = a.val.2.2 at hy
      rw [← hk, hx, hy]
      exact a.property
    · simp [leafCount] at ha
      omega

private theorem graph_iff_relations {R : Fin 2 → P → P → Prop} {S : Fin 2 → Q → Q → Prop} :
    Nonempty (simpleGraph R ≃g simpleGraph S) ↔
      ∃ f : P ≃ Q, ∀ k x y, R k x y ↔ S k (f x) (f y) := by
  constructor
  · rintro ⟨f⟩
    let e := coreEquiv.trans ((f.toEquiv.subtypeEquiv (fun x => not_congr (leaf_iso f x))).trans
      coreEquiv.symm)
    have he (v : Core R) : f (.inl v) = .inl (e v) :=
      (congrArg Subtype.val (coreEquiv.apply_symm_apply
        (f.toEquiv.subtypeEquiv (fun x => not_congr (leaf_iso f x)) (coreEquiv v)))).symm
    have htag (v : Core R) := leafCount_iso f v (e v) (he v)
    have hadj (v w : Core R) : coreAdj v w ↔ coreAdj (e v) (e w) := by
      change (simpleGraph R).Adj (.inl v) (.inl w) ↔
        (simpleGraph S).Adj (.inl (e v)) (.inl (e w))
      rw [← he, ← he]
      exact f.map_rel_iff.symm
    let p := pointEquiv.trans ((e.subtypeEquiv (fun v => by rw [htag v])).trans pointEquiv.symm)
    have hp (x : P) : e (.inl x) = .inl (p x) :=
      (congrArg Subtype.val (pointEquiv.apply_symm_apply
        (e.subtypeEquiv (fun v => by rw [htag v]) (pointEquiv x)))).symm
    refine ⟨p, fun k x y => ?_⟩
    rw [arc_path (R := R), arc_path (R := S), ← hp, ← hp]
    constructor
    · rintro ⟨a,b,ha,hb,hx,hab,hy⟩
      exact ⟨e a,e b,(htag a).symm.trans ha,(htag b).symm.trans hb,
        (hadj _ _).mp hx,(hadj _ _).mp hab,(hadj _ _).mp hy⟩
    · rintro ⟨a,b,ha,hb,hx,hab,hy⟩
      obtain ⟨a,rfl⟩ := e.surjective a
      obtain ⟨b,rfl⟩ := e.surjective b
      exact ⟨a,b,(htag a).trans ha,(htag b).trans hb,
        (hadj _ _).mpr hx,(hadj _ _).mpr hab,(hadj _ _).mpr hy⟩
  · rintro ⟨f,hf⟩
    let a : Arc R ≃ Arc S :=
      ((Equiv.refl (Fin 2)).prodCongr (f.prodCongr f)).subtypeEquiv
        (fun t => hf t.1 t.2.1 t.2.2)
    let c : Core R ≃ Core S := f.sumCongr ((Equiv.refl Bool).prodCongr a)
    have hc (v : Core R) : leafCount v = leafCount (c v) := by
      rcases v with x | ⟨s,t⟩ <;> rfl
    let e : GraphVertex R ≃ GraphVertex S := c.sumCongr
      (Equiv.sigmaCongr c (fun v => Fin.castOrderIso (hc v) |>.toEquiv))
    refine ⟨{ toEquiv := e, map_rel_iff' := ?_ }⟩
    rintro (v | ⟨v,i⟩) (w | ⟨w,j⟩)
    · rcases v with x | ⟨s,t⟩ <;> rcases w with y | ⟨u,r⟩
      · rfl
      · change (if u then f x = f r.val.2.2 else f x = f r.val.2.1) ↔ _
        cases u <;> exact f.injective.eq_iff
      · change (if s then f y = f t.val.2.2 else f y = f t.val.2.1) ↔ _
        cases s <;> exact f.injective.eq_iff
      · exact and_congr Iff.rfl a.injective.eq_iff
    · exact c.injective.eq_iff
    · exact c.injective.eq_iff
    · rfl

end GraphEncoding


section Matrices

/-- Multiplication with structure matrix `C` in the standard coordinate basis. -/
def matrixProduct [Fintype I] [DecidableEq I] (C : Matrix I I K) : Product K (I → K) :=
  (LinearMap.mul K (I → K)).compr₂ₛₗ C.toLin'

private theorem single_square [DecidableEq I] (i : I) :
    (Pi.single (M := fun _ => K) i 1) * Pi.single i 1 = Pi.single i 1 := by
  ext j
  by_cases h : j = i <;> simp [h]

private theorem matrix_perfect [Fintype I] [DecidableEq I] (C : Matrix I I K) (h : IsUnit C) :
    Perfect (matrixProduct C) := by
  unfold Perfect
  apply top_unique
  intro x _
  obtain ⟨y, rfl⟩ := ((Module.End.isUnit_iff C.toLin').mp (Matrix.isUnit_toLin'_iff.mpr h)).2 x
  apply Submodule.subset_span
  exact ⟨y, 1, by simp [matrixProduct]⟩

private theorem matrix_natural_reindex {L : Type*} [Fintype L] [DecidableEq L] {n : ℕ}
    (u : L ≃ Fin n) (A : Matrix L L K) :
    Natural (matrixProduct A) ((Pi.basisFun K L).reindex u) := by
  intro i j hij
  have h := u.symm.injective.ne hij
  have zero : (Pi.single (M := fun _ => K) (u.symm i) 1) * Pi.single (u.symm j) 1 = 0 := by
    ext k
    by_cases hk : k = u.symm i <;> simp [Pi.single_apply, hk, h]
  simp [Module.Basis.reindex_apply, matrixProduct, zero]

private theorem matrix_coeff_reindex {L : Type*} [Fintype L] [DecidableEq L] {n : ℕ} (u : L ≃ Fin n)
    (A : Matrix L L K) (i j : Fin n) :
    structureCoefficient (matrixProduct A) ((Pi.basisFun K L).reindex u) i j =
    A (u.symm j) (u.symm i) := by
  simp [structureCoefficient, Module.Basis.reindex_apply,
    matrixProduct, single_square, Matrix.toLin'_apply]

private theorem matrix_monomial [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (C : Matrix I I K) (D : Matrix J J K) (hD : IsUnit D) :
    Isomorphic (matrixProduct C) (matrixProduct D) ↔
      ∃ e : I ≃ J, ∃ d : I → Kˣ, ∀ i j,
        C j i * (d j : K) = (d i : K)^2 * D (e j) (e i) := by
  let e := Fintype.equivFin I
  let f := Fintype.equivFin J
  let b := (Pi.basisFun K I).reindex e
  let c := (Pi.basisFun K J).reindex f
  rw [isomorphic_iff_monomial_equations _ _ b c
    (matrix_natural_reindex e C) (matrix_natural_reindex f D) (matrix_perfect D hD)]
  dsimp only [b, c]
  simp only [matrix_coeff_reindex]
  constructor
  · rintro ⟨p,d,h⟩
    exact ⟨e.trans (p.trans f.symm), d ∘ e, fun i j => by simpa using h (e i) (e j)⟩
  · rintro ⟨p,d,h⟩
    exact ⟨e.symm.trans (p.trans f), d ∘ e.symm, fun i j => by simpa using h (e.symm i) (e.symm j)⟩

/-- The same fixed generator works for every input dimension and invertible matrix. -/
theorem matrix_isomorphic_iff_graph [Finite K] :
    ∃ g : Kˣ, (∀ a : Kˣ, ∃ t : ℕ, g ^ t = a) ∧
      ∀ {n m : ℕ} (C : Matrix (Fin n) (Fin n) K) (D : Matrix (Fin m) (Fin m) K),
        IsUnit C → IsUnit D →
        (Isomorphic (matrixProduct C) (matrixProduct D) ↔
          Nonempty (simpleGraph (relations g C) ≃g simpleGraph (relations g D))) := by
  obtain ⟨g,hg⟩ := generator_exists (K := K)
  refine ⟨g,hg,fun {n m} C D _ hD => ?_⟩
  rw [matrix_monomial C D hD]
  exact (relations_iff_monomial hg).symm.trans graph_iff_relations.symm

end Matrices

section Incidence

open scoped Sym2

/-- Costoya–Ligouras–Tocino–Viruel's matrix on the vertex and edge indices. -/
def incidenceMatrix (G : SimpleGraph I) [DecidableEq I] [DecidableEq G.edgeSet]
    [∀ (v : I) (e : G.edgeSet), Decidable (v ∈ e.val)] : Matrix (I ⊕ G.edgeSet) (I ⊕ G.edgeSet) K :=
  Matrix.fromBlocks 1 (Matrix.of fun v e => if v ∈ e.val then 1 else 0) 0 1


section

variable (G : SimpleGraph I) [DecidableEq I]
  [DecidableEq G.edgeSet] [∀ (v : I) (e : G.edgeSet), Decidable (v ∈ e.val)]

private theorem incidenceMatrix_unit [Fintype I] [Fintype G.edgeSet] :
    IsUnit (incidenceMatrix (K := K) G) := by
  rw [Matrix.isUnit_iff_isUnit_det, incidenceMatrix, Matrix.det_fromBlocks_zero₂₁]
  simp

private def IsVertex (i : I ⊕ G.edgeSet) : Prop :=
  ∀ j, j ≠ i → incidenceMatrix (K := K) G j i = 0

private theorem vertex_iff (i : I ⊕ G.edgeSet) :
    IsVertex (K := K) G i ↔ ∃ v, i = .inl v := by
  rcases i with i | e
  · refine iff_of_true (fun j h => ?_) ⟨i,rfl⟩
    rcases j with j | j
    · have hj : j ≠ i := fun hji => h (congrArg Sum.inl hji)
      simp [incidenceMatrix, Matrix.fromBlocks_apply₁₁, hj]
    · rfl
  · simp only [reduceCtorEq, exists_false, iff_false]
    intro h
    obtain ⟨v, hv⟩ : ∃ v, v ∈ e.val := by
      induction e.val using Sym2.inductionOn with
      | _ x y => exact ⟨x, Sym2.mem_mk_left x y⟩
    have := h (.inl v) (by simp)
    simp [incidenceMatrix, Matrix.fromBlocks_apply₁₂, hv] at this

private def vertexEquiv : I ≃ {i : I ⊕ G.edgeSet // IsVertex (K := K) G i} where
  toFun x := ⟨.inl x, (vertex_iff G _).mpr ⟨x,rfl⟩⟩
  invFun
    | ⟨.inl x,_⟩ => x
    | ⟨.inr e,h⟩ => by simp [vertex_iff] at h
  left_inv _ := rfl
  right_inv := by
    rintro ⟨x | e,h⟩
    · rfl
    · simp [vertex_iff] at h

private theorem adjacency_iff_incidence (x y : I) :
    G.Adj x y ↔ x ≠ y ∧ ∃ i : I ⊕ G.edgeSet,
      ¬ IsVertex (K := K) G i ∧
      incidenceMatrix (K := K) G (.inl x) i ≠ 0 ∧ incidenceMatrix (K := K) G (.inl y) i ≠ 0 := by
  constructor
  · intro h
    let e : G.edgeSet := ⟨s(x,y), h⟩
    exact ⟨h.ne, .inr e, by simp [vertex_iff],
      by simp [incidenceMatrix, Matrix.fromBlocks_apply₁₂, e],
      by simp [incidenceMatrix, Matrix.fromBlocks_apply₁₂, e]⟩
  · rintro ⟨hne,i,hi,hx,hy⟩
    rcases i with v | e
    · exact (hi ((vertex_iff G _).mpr ⟨v,rfl⟩)).elim
    have hmem (v : I) (h : incidenceMatrix (K := K) G (.inl v) (.inr e) ≠ 0) : v ∈ e.val := by
      by_contra hn
      exact h (by simp [incidenceMatrix, Matrix.fromBlocks_apply₁₂, hn])
    have he := (Sym2.mem_and_mem_iff hne).mp ⟨hmem x hx,hmem y hy⟩
    exact (SimpleGraph.mem_edgeSet (G := G)).mp (he ▸ e.property)

end

/-- The incidence matrices are invertible over every field and give exactly graph isomorphism. -/
theorem incidence_isomorphic_iff_graph
    (G : SimpleGraph I) (H : SimpleGraph J)
    [Fintype I] [Fintype J] [Fintype G.edgeSet] [Fintype H.edgeSet]
    [DecidableEq I] [DecidableEq J] [DecidableEq G.edgeSet] [DecidableEq H.edgeSet]
    [∀ (v : I) (e : G.edgeSet), Decidable (v ∈ e.val)]
    [∀ (v : J) (e : H.edgeSet), Decidable (v ∈ e.val)] :
    IsUnit (incidenceMatrix (K := K) G) ∧ IsUnit (incidenceMatrix (K := K) H) ∧
    (Isomorphic (matrixProduct (incidenceMatrix (K := K) G))
      (matrixProduct (incidenceMatrix (K := K) H)) ↔ Nonempty (G ≃g H)) := by
  refine ⟨incidenceMatrix_unit G, incidenceMatrix_unit H, ?_⟩
  rw [matrix_monomial _ _ (incidenceMatrix_unit H)]
  constructor
  · rintro ⟨p,d,hd⟩
    have support (i j : I ⊕ G.edgeSet) :
        incidenceMatrix (K := K) G j i = 0 ↔ incidenceMatrix (K := K) H (p j) (p i) = 0 := by
      have h := congrArg (· = 0) (hd i j)
      simpa [(d j).ne_zero, (d i).ne_zero] using Iff.of_eq h
    have vertex (i : I ⊕ G.edgeSet) : IsVertex (K := K) G i ↔ IsVertex (K := K) H (p i) := by
      constructor
      · intro h j hj
        obtain ⟨j,rfl⟩ := p.surjective j
        exact (support i j).mp (h j fun he => hj (congrArg p he))
      · intro h j hj
        exact (support i j).mpr (h (p j) (p.injective.ne hj))
    let e := (vertexEquiv (K := K) G).trans
      ((p.subtypeEquiv vertex).trans (vertexEquiv (K := K) H).symm)
    have he (x : I) : p (.inl x) = .inl (e x) :=
      (congrArg Subtype.val ((vertexEquiv (K := K) H).apply_symm_apply
        ((p.subtypeEquiv vertex) ((vertexEquiv (K := K) G) x)))).symm
    refine ⟨{toEquiv := e, map_rel_iff' := fun {x y} => ?_}⟩
    rw [adjacency_iff_incidence (K := K) H, adjacency_iff_incidence (K := K) G, ← he, ← he,
      e.injective.ne_iff]
    refine and_congr Iff.rfl ?_
    constructor
    · rintro ⟨j,hj,hx,hy⟩
      obtain ⟨i,rfl⟩ := p.surjective j
      exact ⟨i, (not_congr (vertex i)).mpr hj,
        (not_congr (support i (.inl x))).mpr hx,(not_congr (support i (.inl y))).mpr hy⟩
    · rintro ⟨i,hi,hx,hy⟩
      exact ⟨p i, (not_congr (vertex i)).mp hi,
        (not_congr (support i (.inl x))).mp hx,(not_congr (support i (.inl y))).mp hy⟩
  · rintro ⟨e⟩
    let p := e.toEquiv.sumCongr e.mapEdgeSet
    refine ⟨p,fun _ => 1,fun i j => ?_⟩
    simp only [Units.val_one, mul_one, one_pow, one_mul]
    rcases i with i | i <;> rcases j with j | j
    · simp [incidenceMatrix, Matrix.fromBlocks_apply₁₁, p, Matrix.one_apply]
    · rfl
    · have mem : e j ∈ (e.mapEdgeSet i).val ↔ j ∈ i.val := by
        change e j ∈ Sym2.map e i.val ↔ j ∈ i.val
        rw [Sym2.mem_map]
        exact ⟨fun ⟨v,hv,h⟩ => e.injective h ▸ hv, fun h => ⟨j,h,rfl⟩⟩
      change (if j ∈ i.val then (1 : K) else 0) =
        if e j ∈ (e.mapEdgeSet i).val then 1 else 0
      simp only [mem]
    · change (1 : Matrix G.edgeSet G.edgeSet K) j i =
        (1 : Matrix H.edgeSet H.edgeSet K) (e.mapEdgeSet j) (e.mapEdgeSet i)
      simp only [Matrix.one_apply, e.mapEdgeSet.injective.eq_iff]

end Incidence

section Size

private theorem arc_card [Finite K] {n : ℕ} (g : Kˣ) (C : Matrix (Fin n) (Fin n) K) :
    Nat.card (Arc (relations g C)) ≤ 2 * (n * (n * Nat.card Kˣ)) := by
  let encode : Arc (relations g C) → Fin 2 × Fin n × Fin n × Kˣ :=
    fun a => (a.val.1, a.val.2.1.1, a.val.2.2.1, a.val.2.1.2)
  have inj : Function.Injective encode := by
    rintro ⟨⟨k,⟨i,a⟩,j,b⟩,h⟩ ⟨⟨l,⟨i',a'⟩,j',b'⟩,h'⟩ he
    change (k,i,j,a) = (l,i',j',a') at he
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl,rfl,rfl,rfl⟩ := he
    apply Subtype.ext
    have hb : b = b' := by
      by_cases hk : k = 0
      · simp only [relations, hk, ite_true, Prod.mk.injEq] at h h'
        exact h.2.trans h'.2.symm
      · simp only [relations, hk, ite_false] at h h'
        exact Units.ext (h.trans h'.symm)
    subst b'
    rfl
  simpa [Nat.card_prod, Nat.card_fin] using Nat.card_le_card_of_injective encode inj

/-- A vertex bound in terms of the number of input matrix entries, for a fixed field. -/
theorem graph_vertex_bound [Finite K] {n : ℕ} (g : Kˣ) (C : Matrix (Fin n) (Fin n) K) :
    Nat.card (GraphVertex (relations g C)) ≤ 35 * Nat.card Kˣ * (n * n + 1) := by
  let R := relations g C
  have leaf_le (v : Core R) : leafCount v ≤ 6 := by
    rcases v with x | ⟨s,a⟩
    · change 2 ≤ 6
      decide
    · have := a.val.1.isLt
      cases s <;> simp [leafCount] <;> omega
  let pack : GraphVertex R → Core R × Fin 7 := fun w =>
    match w with
    | .inl v => (v, 0)
    | .inr ⟨v,i⟩ => (v, ⟨i.val + 1, by have := leaf_le v; omega⟩)
  have inj : Function.Injective pack := by
    rintro (v | ⟨v,i⟩) (w | ⟨w,j⟩) h
    · exact congrArg Sum.inl (congrArg Prod.fst h)
    · have ht := congrArg (fun z : Core R × Fin 7 => z.2.val) h
      change 0 = j.val + 1 at ht
      omega
    · have ht := congrArg (fun z : Core R × Fin 7 => z.2.val) h
      change i.val + 1 = 0 at ht
      omega
    · have hv := congrArg Prod.fst h
      change v = w at hv
      subst w
      have hi := congrArg (fun z : Core R × Fin 7 => z.2.val) h
      change i.val + 1 = j.val + 1 at hi
      rw [show i = j from Fin.ext (by omega)]
  have h := Nat.card_le_card_of_injective pack inj
  change Nat.card (GraphVertex R) ≤ _
  have hc : Nat.card (Core R) = n * Nat.card Kˣ + 2 * Nat.card (Arc R) := by
    classical
    rw [Nat.card_sum, Nat.card_prod, Nat.card_prod]
    simp
  rw [Nat.card_prod, Nat.card_fin, hc] at h
  have nonlin : n ≤ n * n + 1 := by nlinarith
  have ha := arc_card g C
  calc
    _ ≤ (n * Nat.card Kˣ + 2 * Nat.card (Arc R)) * 7 := h
    _ ≤ (n * Nat.card Kˣ + 2 * (2 * (n * (n * Nat.card Kˣ)))) * 7 := by gcongr
    _ ≤ _ := by
      have hn := Nat.mul_le_mul_right (Nat.card Kˣ) nonlin
      nlinarith

end Size

section Execution

variable {P : Type*} {p : ℕ}

/-- Evaluate the two arc predicates using equality in the fixed field. -/
instance relationsDecidable [DecidableEq I] [DecidableEq K] (g : Kˣ) (C : Matrix I I K)
    (k : Fin 2) (x y : I × Kˣ) : Decidable (relations g C k x y) := by
  unfold relations
  split <;> infer_instance

/-- Decide adjacency from the two vertex descriptions. -/
instance simpleGraphDecidable [DecidableEq P] (R : Fin 2 → P → P → Prop)
    (x y : GraphVertex R) : Decidable ((simpleGraph R).Adj x y) := by
  rcases x with (x | ⟨s,a⟩) | x <;> rcases y with (y | ⟨t,b⟩) | y
  all_goals dsimp [simpleGraph, coreAdj]
  all_goals infer_instance

/-- The point and internal-vertex descriptions tested by enumeration. -/
def coreCandidates (e : Fin p ≃ P) : List (P ⊕ (Bool × (Fin 2 × P × P))) :=
  let points := List.ofFn e
  (points.map Sum.inl) ++
    (((List.ofFn finTwoEquiv) ×ˢ (List.finRange 2 ×ˢ (points ×ˢ points))).map Sum.inr)

/-- Discard internal vertex descriptions whose directed arcs are absent. -/
def decodeCore {R : Fin 2 → P → P → Prop}
    [∀ k x y, Decidable (R k x y)] : P ⊕ (Bool × (Fin 2 × P × P)) → Option (Core R)
  | .inl x => some (.inl x)
  | .inr (s,k,x,y) => if h : R k x y then some (.inr (s,⟨(k,x,y),h⟩)) else none

private def coreLabel {R : Fin 2 → P → P → Prop} : Core R → P ⊕ (Bool × (Fin 2 × P × P))
  | .inl x => .inl x
  | .inr (s,a) => .inr (s,a.val)

private theorem coreLabel_decode {R : Fin 2 → P → P → Prop} [∀ k x y, Decidable (R k x y)]
    {t : P ⊕ (Bool × (Fin 2 × P × P))} {v : Core R} (h : decodeCore t = some v) :
    coreLabel v = t := by
  rcases t with x | ⟨s,k,x,y⟩
  · injection h with hv
    subst v
    rfl
  · by_cases hr : R k x y
    · simp only [decodeCore, hr, dite_true, Option.some.injEq] at h
      subst v
      rfl
    · simp [decodeCore, hr] at h

/-- A core vertex and its private leaves. -/
def verticesAt {R : Fin 2 → P → P → Prop} (v : Core R) : List (GraphVertex R) :=
  .inl v :: List.ofFn (fun i : Fin (leafCount v) => .inr ⟨v,i⟩)

/-- Enumerate the original vertices, the two vertices of each accepted arc, and their leaves. -/
def graphVertices (R : Fin 2 → P → P → Prop) [∀ k x y, Decidable (R k x y)]
    (e : Fin p ≃ P) : List (GraphVertex R) :=
  ((coreCandidates e).filterMap decodeCore).flatMap verticesAt

private theorem graphVertices_mem (R : Fin 2 → P → P → Prop) [∀ k x y, Decidable (R k x y)]
    (e : Fin p ≃ P) (w : GraphVertex R) : w ∈ graphVertices R e := by
  have coreMem (v : Core R) : v ∈ (coreCandidates e).filterMap decodeCore := by
    apply List.mem_filterMap.mpr
    refine ⟨coreLabel v, ?_, ?_⟩
    · have hp (x : P) : x ∈ List.ofFn e := List.mem_ofFn.mpr (e.surjective x)
      have hb (s : Bool) : s ∈ List.ofFn finTwoEquiv :=
        List.mem_ofFn.mpr (finTwoEquiv.surjective s)
      rcases v with x | ⟨s,a⟩
      · exact List.mem_append_left _ (List.mem_map.mpr ⟨x,hp x,rfl⟩)
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨(s,a.val), by
          rcases a with ⟨⟨k,x,y⟩,h⟩
          exact List.mem_product.mpr ⟨hb s,List.mem_product.mpr
            ⟨List.mem_finRange k,List.mem_product.mpr ⟨hp x,hp y⟩⟩⟩,rfl⟩)
    · rcases v with x | ⟨s,⟨⟨k,x,y⟩,h⟩⟩
      · rfl
      · simp [coreLabel, decodeCore, h]
  apply List.mem_flatMap.mpr
  rcases w with v | ⟨v,i⟩
  · exact ⟨v, coreMem v, List.mem_cons_self⟩
  · exact ⟨v, coreMem v, List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨i,rfl⟩)⟩

private theorem graphVertices_nodup (R : Fin 2 → P → P → Prop) [∀ k x y, Decidable (R k x y)]
    (e : Fin p ≃ P) : (graphVertices R e).Nodup := by
  have hn := List.nodup_ofFn_ofInjective e.injective
  have hc : (coreCandidates e).Nodup := by
    refine List.nodup_append'.mpr ⟨hn.map Sum.inl_injective, ?_, ?_⟩
    · exact ((List.nodup_ofFn_ofInjective finTwoEquiv.injective).product
        ((List.nodup_finRange 2).product (hn.product hn))).map Sum.inr_injective
    · simp [List.disjoint_left]
  have hd : ((coreCandidates e).filterMap (decodeCore (R := R))).Nodup := by
    apply List.pairwise_filterMap.mpr
    exact hc.imp (fun hv _ h _ h' eq =>
      hv ((coreLabel_decode h).symm.trans (eq ▸ coreLabel_decode h')))
  let owner : GraphVertex R → Core R := Sum.elim id Sigma.fst
  have own {v : Core R} {w : GraphVertex R} (h : w ∈ verticesAt v) : owner w = v := by
    simp only [verticesAt, List.mem_cons, List.mem_ofFn] at h
    rcases h with rfl | ⟨i,rfl⟩ <;> rfl
  apply List.nodup_flatMap.mpr
  refine ⟨?_, hd.imp ?_⟩
  · intro v _
    refine List.nodup_cons.mpr ⟨by simp, List.nodup_ofFn_ofInjective ?_⟩
    intro i j h
    exact eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2
  · intro a b h
    exact List.disjoint_left.mpr (fun _ ha hb => h ((own ha).symm.trans (own hb)))

private noncomputable def graphEnumeration (R : Fin 2 → P → P → Prop)
    [∀ k x y, Decidable (R k x y)] (e : Fin p ≃ P) :
    Fin (graphVertices R e).length ≃ GraphVertex R :=
  Equiv.ofBijective (graphVertices R e).get
    ⟨(List.nodup_iff_injective_get.mp (graphVertices_nodup R e)),
      fun v => List.mem_iff_get.mp (graphVertices_mem R e v)⟩

/-- The Boolean adjacency matrix in the enumeration order. -/
def graphAdjacency [DecidableEq P] (R : Fin 2 → P → P → Prop) [∀ k x y, Decidable (R k x y)]
    (e : Fin p ≃ P) :
    Matrix (Fin (graphVertices R e).length) (Fin (graphVertices R e).length) Bool :=
  let vs := (graphVertices R e).toArray
  Matrix.of fun x y => decide ((simpleGraph R).Adj
    (vs[x.val]'(by simp [vs])) (vs[y.val]'(by simp [vs])))

/-- The Boolean matrix represents precisely the unlabelled graph used in the reduction. -/
theorem graphAdjacency_correct [DecidableEq P] (R : Fin 2 → P → P → Prop)
    [∀ k x y, Decidable (R k x y)] (e : Fin p ≃ P) :
    ∃ f : Fin (graphVertices R e).length ≃ GraphVertex R, ∀ x y,
      graphAdjacency R e x y = true ↔ (simpleGraph R).Adj (f x) (f y) := by
  refine ⟨graphEnumeration R e, fun x y => ?_⟩
  simp [graphAdjacency, graphEnumeration]
  rfl

private theorem coreCandidates_length (e : Fin p ≃ P) :
    (coreCandidates e).length = p + 4 * p * p := by
  simp [coreCandidates, List.length_product]
  ring

/-- Count the descriptions scanned and the cells produced by dense adjacency materialization. -/
def forwardWork [DecidableEq K] {n u : ℕ} (g : Kˣ) (C : Matrix (Fin n) (Fin n) K)
    (e : Fin (n * u) ≃ Fin n × Kˣ) : ℕ :=
  (coreCandidates e).length + (graphVertices (relations g C) e).length ^ 2

/-- A polynomial bound on enumeration candidates and output cells. -/
theorem forwardWork_bound [Finite K] [DecidableEq K] {n u : ℕ} (g : Kˣ)
    (C : Matrix (Fin n) (Fin n) K) (e : Fin (n * u) ≃ Fin n × Kˣ) :
    forwardWork g C e ≤ (u + 4 * u^2) * (n * n + 1) +
      (35 * Nat.card Kˣ * (n * n + 1)) ^ 2 := by
  have hsize : (graphVertices (relations g C) e).length ≤
      35 * Nat.card Kˣ * (n * n + 1) := by
    simpa [← Nat.card_congr (graphEnumeration (relations g C) e)] using graph_vertex_bound g C
  rw [forwardWork, coreCandidates_length]
  apply Nat.add_le_add _ (Nat.pow_le_pow_left hsize _)
  have hn : n ≤ n * n + 1 := by nlinarith
  have h₁ := Nat.mul_le_mul_right u hn
  have h₂ := Nat.mul_le_mul_right (4 * u^2) (Nat.le_succ (n * n))
  change n * u + 4 * (n * u) * (n * u) ≤ _
  nlinarith

end Execution

section IncidenceExecution

open scoped Sym2

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-- Enumerate each undirected edge once by testing the upper triangle. -/
def edgePairs : List {p : Fin n × Fin n // p.1 < p.2 ∧ G.Adj p.1 p.2} :=
  (List.finRange n ×ˢ List.finRange n).filterMap (fun p =>
    if h : p.1 < p.2 ∧ G.Adj p.1 p.2 then some ⟨p,h⟩ else none)

private theorem edgePairs_spec :
    (edgePairs G).Nodup ∧ ∀ p, p ∈ edgePairs G := by
  constructor
  · apply List.pairwise_filterMap.mpr
    exact ((List.nodup_finRange n).product (List.nodup_finRange n)).imp
      (fun h a ha b hb hab => by
        subst b
        split at ha
        · split at hb
          · exact h (congrArg Subtype.val ((Option.some.inj ha).trans (Option.some.inj hb).symm))
          · cases hb
        · cases ha)
  · rintro ⟨⟨i,j⟩,h⟩
    exact List.mem_filterMap.mpr ⟨(i,j), by simp, by simp [h]⟩

private theorem edgePairs_dimension :
    (edgePairs G).length ≤ n * n := by
  simpa [edgePairs, List.length_product] using
    List.length_filterMap_le (l := List.finRange n ×ˢ List.finRange n)
      (f := fun p => if h : p.1 < p.2 ∧ G.Adj p.1 p.2 then
        some (⟨p,h⟩ : {p : Fin n × Fin n // p.1 < p.2 ∧ G.Adj p.1 p.2}) else none)

omit [DecidableRel G.Adj] in
private theorem edgePair_bijective :
    Function.Bijective (fun p : {p : Fin n × Fin n // p.1 < p.2 ∧ G.Adj p.1 p.2} =>
      (⟨s(p.val.1,p.val.2), p.property.2⟩ : G.edgeSet)) := by
  constructor
  · rintro ⟨⟨i,j⟩,hi⟩ ⟨⟨k,l⟩,hk⟩ h
    have he : s(i,j) = s(k,l) := congrArg Subtype.val h
    apply Subtype.ext
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rfl
    · exact (lt_asymm hi.1 hk.1).elim
  · rintro ⟨z,hz⟩
    induction z using Sym2.inductionOn with
    | _ i j =>
      have h : G.Adj i j := hz
      rcases lt_or_gt_of_ne h.ne with hij | hji
      · exact ⟨⟨(i,j),hij,h⟩,rfl⟩
      · exact ⟨⟨(j,i),hji,h.symm⟩,Subtype.ext Sym2.eq_swap⟩

private noncomputable def edgeEnumeration : Fin (edgePairs G).length ≃ G.edgeSet :=
  (Equiv.ofBijective (edgePairs G).get
    ⟨List.nodup_iff_injective_get.mp (edgePairs_spec G).1,
      fun p => List.mem_iff_get.mp ((edgePairs_spec G).2 p)⟩).trans
    (Equiv.ofBijective _ (edgePair_bijective G))

/-- Write the incidence matrix with consecutive vertex indices followed by the ordered edge list. -/
def incidenceArray : Matrix (Fin n ⊕ Fin (edgePairs G).length)
    (Fin n ⊕ Fin (edgePairs G).length) K :=
  let es := (edgePairs G).toArray
  Matrix.fromBlocks 1 (Matrix.of fun v i =>
    let p := es[i.val]'(by simp [es])
    if v = p.val.1 ∨ v = p.val.2 then 1 else 0) 0 1

/-- The executable matrix agrees with the incidence construction, and uses exactly
one index per vertex and one per undirected edge. -/
theorem incidenceArray_correct :
    ∃ f : Fin (edgePairs G).length ≃ G.edgeSet,
      ∀ x y, incidenceArray (K := K) G x y =
        incidenceMatrix (K := K) G (Sum.map id f x) (Sum.map id f y) := by
  refine ⟨edgeEnumeration G, ?_⟩
  rintro (x | x) (y | y)
  · rfl
  · simp [incidenceArray, incidenceMatrix, Matrix.fromBlocks_apply₁₂, edgeEnumeration, Sym2.mem_iff]
    rfl
  · rfl
  · change (1 : Matrix (Fin (edgePairs G).length) (Fin (edgePairs G).length) K) x y =
      (1 : Matrix G.edgeSet G.edgeSet K) (edgeEnumeration G x) (edgeEnumeration G y)
    simp only [Matrix.one_apply, (edgeEnumeration G).injective.eq_iff]

/-- Scan n² endpoint pairs and write a square matrix of dimension n plus the edge count. -/
private theorem incidenceWork_bound :
    n * n + (n + (edgePairs G).length)^2 ≤ n * n + (n + n * n)^2 := by
  exact Nat.add_le_add_left
    (Nat.pow_le_pow_left (Nat.add_le_add_left (edgePairs_dimension G) n) _) _

end IncidenceExecution

section Reduction

/-- Correctness for the Boolean output of the matrix-to-graph reduction. -/
theorem dense_graph_reduction [DecidableEq K] {n m u : ℕ}
    {g : Kˣ} (hg : ∀ a : Kˣ, ∃ t : ℕ, g ^ t = a)
    (C : Matrix (Fin n) (Fin n) K) (D : Matrix (Fin m) (Fin m) K) (hD : IsUnit D)
    (s : Fin (n * u) ≃ Fin n × Kˣ) (t : Fin (m * u) ≃ Fin m × Kˣ) :
    Isomorphic (matrixProduct C) (matrixProduct D) ↔
      ∃ e : Fin (graphVertices (relations g C) s).length ≃
          Fin (graphVertices (relations g D) t).length,
        ∀ i j, graphAdjacency (relations g C) s i j = graphAdjacency (relations g D) t (e i) (e j) := by
  rw [matrix_monomial C D hD, ← relations_iff_monomial (g := g) hg, ← graph_iff_relations]
  obtain ⟨p,hp⟩ := graphAdjacency_correct (relations g C) s
  obtain ⟨q,hq⟩ := graphAdjacency_correct (relations g D) t
  constructor
  · rintro ⟨f⟩
    let e := p.trans (f.toEquiv.trans q.symm)
    refine ⟨e, fun i j => ?_⟩
    have h (z) : q (e z) = f (p z) := q.apply_symm_apply _
    have test := (hp i j).trans (f.map_rel_iff.symm.trans
      (by simpa only [h] using (hq (e i) (e j)).symm))
    exact Bool.eq_iff_iff.mpr test
  · rintro ⟨e,h⟩
    let f := p.symm.trans (e.trans q)
    refine ⟨{toEquiv := f, map_rel_iff' := fun {x y} => ?_}⟩
    obtain ⟨i,rfl⟩ := p.surjective x
    obtain ⟨j,rfl⟩ := p.surjective y
    have hf (z) : f (p z) = q (e z) := by simp [f]
    rw [hf, hf, ← hq, ← hp, h]

/-- The executable incidence matrices are invertible and reflect graph isomorphism.
For each input, the scan and dense output counts satisfy the stated polynomial bound. -/
theorem dense_incidence_reduction {n m : ℕ}
    (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m))
    [DecidableRel G.Adj] [DecidableRel H.Adj] :
    IsUnit (incidenceArray (K := K) G) ∧ IsUnit (incidenceArray (K := K) H) ∧
    (Isomorphic (matrixProduct (incidenceArray (K := K) G))
      (matrixProduct (incidenceArray (K := K) H)) ↔ Nonempty (G ≃g H)) ∧
    n * n + (n + (edgePairs G).length)^2 ≤ n * n + (n + n * n)^2 ∧
    m * m + (m + (edgePairs H).length)^2 ≤ m * m + (m + m * m)^2 := by
  obtain ⟨s,hs⟩ := incidenceArray_correct (K := K) G
  obtain ⟨t,ht⟩ := incidenceArray_correct (K := K) H
  let p := (Equiv.refl (Fin n)).sumCongr s
  let q := (Equiv.refl (Fin m)).sumCongr t
  obtain ⟨uG,uH,h⟩ := incidence_isomorphic_iff_graph (K := K) G H
  have huG : IsUnit (incidenceArray (K := K) G) := by
    have hmat : Matrix.reindexAlgEquiv K K p.symm (incidenceMatrix G) = incidenceArray G :=
      Matrix.ext fun i j => (hs i j).symm
    rw [← hmat]
    exact uG.map (Matrix.reindexAlgEquiv K K p.symm).toMonoidHom
  have huH : IsUnit (incidenceArray (K := K) H) := by
    have hmat : Matrix.reindexAlgEquiv K K q.symm (incidenceMatrix H) = incidenceArray H :=
      Matrix.ext fun i j => (ht i j).symm
    rw [← hmat]
    exact uH.map (Matrix.reindexAlgEquiv K K q.symm).toMonoidHom
  refine ⟨huG, huH, ?_, incidenceWork_bound G, incidenceWork_bound H⟩
  rw [← h, matrix_monomial _ _ huH, matrix_monomial _ _ uH]
  constructor
  · rintro ⟨e,d,he⟩
    refine ⟨p.symm.trans (e.trans q), d ∘ p.symm, fun i j => ?_⟩
    simpa [p,q,hs,ht] using he (p.symm i) (p.symm j)
  · rintro ⟨e,d,he⟩
    refine ⟨p.trans (e.trans q.symm), d ∘ p, fun i j => ?_⟩
    simpa [p,q,hs,ht] using he (p i) (p j)

end Reduction

end D5.S3.QuadraticForms.EvolutionAlgebras.FiniteFieldGraphIsomorphism
