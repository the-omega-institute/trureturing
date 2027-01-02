/- GID: D5/S3/Combinatorics/Probability/Topology/CurvedFlagHolonomy
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Probability/Topology/CurvedFlagHolonomy
   mirror-E: none(waiver:algebraically-proved)
   anchors: []
   utility: none
   digest: On the literal barycentric flag carrier, curved matrix edge gains force face determinant, integral closed-chain order and tetrahedral cocycle identities; scalar rephasings preserve closed-chain evaluations. -/
import D5.S3.Combinatorics.Probability.Topology.LiteralFacetChainMask
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.GroupTheory.OrderOfElement

open scoped BigOperators
noncomputable section
namespace D5.S3.Combinatorics.Probability.Topology.CurvedFlagHolonomy
open LiteralFacetChainMask
set_option autoImplicit false

variable {A : Type*} [Fintype A] [DecidableEq A]
variable (K : Finset (Finset A))

/-- Exactly the rank-colored nonempty original faces occurring in the protected four-way mask. -/
abbrev Vertex := Σ i : Fin 4, ColoredFace K i

def below (u v : Vertex K) : Prop := u.1 < v.1 ∧ u.2.val ⊆ v.2.val

omit [Fintype A] [DecidableEq A] in
theorem below_trans {u v w : Vertex K} (h : below K u v) (h' : below K v w) : below K u w :=
  ⟨lt_trans h.1 h'.1, h.2.trans h'.2⟩

abbrev Edge := {p : Vertex K × Vertex K // below K p.1 p.2}
abbrev Triangle := {p : Vertex K × Vertex K × Vertex K // below K p.1 p.2.1 ∧ below K p.2.1 p.2.2}

noncomputable instance edgeFintype : Fintype (Edge K) := Fintype.ofFinite _
noncomputable instance triangleFintype : Fintype (Triangle K) := Fintype.ofFinite _

private def ed (u v : Vertex K) (h : below K u v) : Edge K := ⟨(u,v),h⟩

def e01 (t : Triangle K) : Edge K := ed K t.1.1 t.1.2.1 t.2.1
def e12 (t : Triangle K) : Edge K := ed K t.1.2.1 t.1.2.2 t.2.2
def e02 (t : Triangle K) : Edge K := ed K t.1.1 t.1.2.2 (below_trans K t.2.1 t.2.2)

/-- The four actual triangular faces of a top cell of the literal carrier. -/
def face (x : TopCell (faceInclusion K : ∀ i j : Fin 4, ColoredFace K i → ColoredFace K j → Prop))
    (i j k : Fin 4) (hij : i < j) (hjk : j < k) : Triangle K :=
  ⟨(⟨i,x.val i⟩,⟨j,x.val j⟩,⟨k,x.val k⟩), ⟨hij,x.property i j hij⟩,⟨hjk,x.property j k hjk⟩⟩

variable {F : Type*} [Field F] {r : Type*} [Fintype r] [DecidableEq r]

abbrev Gain := (Matrix r r F)ˣ

def Curved (H : Edge K → Gain (F := F) (r := r)) (phase : Triangle K → Fˣ) : Prop :=
  ∀ t, (↑(H (e01 K t)) : Matrix r r F) * (↑(H (e12 K t)) : Matrix r r F) =
    (↑(phase t) : F) • (↑(H (e02 K t)) : Matrix r r F)

def detGain (H : Edge K → Gain (F := F) (r := r)) (e : Edge K) : Fˣ :=
  Units.map Matrix.detMonoidHom (H e)

omit [Fintype A] [DecidableEq A] in
/-- Determinants read the scalar face curvature as a coboundary at the physical width. -/
theorem determinant_face (H : Edge K → Gain (F := F) (r := r)) (phase : Triangle K → Fˣ)
    (h : Curved K H phase) (t : Triangle K) :
    phase t ^ Fintype.card r = detGain K H (e01 K t) * detGain K H (e12 K t) /
      detGain K H (e02 K t) := by
  apply eq_div_iff_mul_eq'.2
  apply Units.ext
  have he := congrArg Matrix.det (h t)
  simpa [detGain, Matrix.det_smul, Matrix.det_mul, Units.val_pow_eq_pow_val] using he.symm

variable {U : Type*} [CommGroup U]

/-- The actual signed edge incidence of a triangular flag. -/
def inc (t : Triangle K) (e : Edge K) : ℤ := by
  classical
  exact (if e01 K t = e then 1 else 0) + (if e12 K t = e then 1 else 0) -
    (if e02 K t = e then 1 else 0)

/-- Boundary of an integer triangular chain, retaining every actual edge label. -/
def boundary (z : Triangle K → ℤ) (e : Edge K) : ℤ := ∑ t, z t * inc K t e

def evaluate (phase : Triangle K → U) (z : Triangle K → ℤ) : U := ∏ t, phase t ^ z t

def coboundary (g : Edge K → U) (t : Triangle K) : U :=
  g (e01 K t) * g (e12 K t) / g (e02 K t)

private theorem incidence_product (g : Edge K → U) (t : Triangle K) (m : ℤ) :
    (coboundary K g t) ^ m = ∏ e, g e ^ (m * inc K t e) := by
  classical
  unfold inc coboundary
  simp only [mul_add,mul_sub,zpow_add,zpow_sub,Finset.prod_mul_distrib,
    div_zpow,mul_zpow,mul_ite,mul_one,mul_zero]
  simp [div_eq_mul_inv]

private theorem zpow_sum' {ι : Type*} (s : Finset ι) (f : ι → ℤ) (u : U) :
    u ^ (∑ i ∈ s, f i) = ∏ i ∈ s, u ^ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [ha, zpow_add, ih]

/-- The face coboundary pairs trivially against every actual edge-balanced integer chain. -/
theorem coboundary_pairing (g : Edge K → U) (z : Triangle K → ℤ) :
    evaluate K (coboundary K g) z = ∏ e, g e ^ boundary K z e := by
  unfold evaluate boundary
  simp_rw [incidence_product]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro e _
  rw [zpow_sum']

/-- Actual projective edge matrices force the determinant order condition on every
integer closed triangular chain of the protected barycentric carrier. -/
theorem closed_chain_phase_power (H : Edge K → Gain (F := F) (r := r))
    (phase : Triangle K → Fˣ) (h : Curved K H phase) (z : Triangle K → ℤ)
    (hz : ∀ e, boundary K z e = 0) :
    evaluate K phase z ^ Fintype.card r = 1 := by
  classical
  unfold evaluate
  rw [← Finset.prod_pow]
  simp_rw [← zpow_natCast, ← zpow_mul, mul_comm (z _) (Fintype.card r : ℤ), zpow_mul,
    zpow_natCast, determinant_face K H phase h]
  change evaluate K (coboundary K (detGain K H)) z = 1
  rw [coboundary_pairing]
  simp [hz]

end D5.S3.Combinatorics.Probability.Topology.CurvedFlagHolonomy


open scoped BigOperators
noncomputable section
namespace D5.S3.Combinatorics.Probability.Topology.CurvedFlagHolonomy
open LiteralFacetChainMask
set_option autoImplicit false
variable {A : Type*} [Fintype A] [DecidableEq A] (K : Finset (Finset A))
variable {F : Type*} [Field F] {r : Type*} [Fintype r] [DecidableEq r]

/-- Scalar units act on the same matrix-valued physical edge gains. -/
def scalarGain (a : Fˣ) : Gain (F := F) (r := r) :=
  Units.map (algebraMap F (Matrix r r F)).toMonoidHom a

private theorem scalarGain_mul_val (a : Fˣ) (g : Gain (F := F) (r := r)) :
    (↑(scalarGain (r := r) a * g) : Matrix r r F) = (↑a : F) • (↑g : Matrix r r F) := by
  change (algebraMap F (Matrix r r F)) (a : F) * (↑g : Matrix r r F) = _
  rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, one_mul]

/-- Change every actual edge lift by a prescribed scalar without changing its projective transport. -/
def rephase (H : Edge K → Gain (F := F) (r := r)) (g : Edge K → Fˣ) : Edge K → Gain (F := F) (r := r) :=
  fun e => scalarGain (g e) * H e

omit [Fintype A] [DecidableEq A] in
/-- Arbitrary edge rephasing multiplies prescribed triangular curvature by its cellular coboundary. -/
theorem rephase_curved (H : Edge K → Gain (F := F) (r := r)) (phase : Triangle K → Fˣ)
    (h : Curved K H phase) (g : Edge K → Fˣ) :
    Curved K (rephase K H g) (fun t => coboundary K g t * phase t) := by
  intro t
  simp only [rephase, scalarGain_mul_val]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [h t, smul_smul]
  congr 1
  have hunit : g (e12 K t) * g (e01 K t) * phase t = coboundary K g t * phase t * g (e02 K t) := by
    simp [coboundary, div_eq_mul_inv, mul_comm, mul_left_comm]
  exact_mod_cast hunit

/-- A nontrivial phase on an integral closed chain cannot be removed by scalar edge rephasing. -/
theorem closed_chain_rephase_invariant (phase : Triangle K → Fˣ) (g : Edge K → Fˣ)
    (z : Triangle K → ℤ) (hz : ∀ e, boundary K z e = 0) :
    evaluate K (fun t => coboundary K g t * phase t) z = evaluate K phase z := by
  unfold evaluate
  simp_rw [mul_zpow, Finset.prod_mul_distrib]
  have h : evaluate K (coboundary K g) z = 1 := by
    rw [coboundary_pairing]; simp [hz]
  rw [show (∏ t, coboundary K g t ^ z t) = 1 from h, one_mul]

/-- Exact multiplicative order of measured phase evaluates to a width divisibility obstruction. -/
theorem closed_chain_order_dvd (H : Edge K → Gain (F := F) (r := r))
    (phase : Triangle K → Fˣ) (h : Curved K H phase) (z : Triangle K → ℤ)
    (hz : ∀ e, boundary K z e = 0) : orderOf (evaluate K phase z) ∣ Fintype.card r :=
  orderOf_dvd_of_pow_eq_one (closed_chain_phase_power K H phase h z hz)

private theorem scalar_cancel [Nonempty r] (M : Gain (F := F) (r := r)) (a b : F)
    (h : a • (↑M : Matrix r r F) = b • (↑M : Matrix r r F)) : a = b := by
  have hh := congrArg (fun X : Matrix r r F => X * (↑(M⁻¹) : Matrix r r F)) h
  simp only [Matrix.smul_mul, Units.mul_inv] at hh
  let i : r := Classical.choice (inferInstance : Nonempty r)
  have hi := congrFun (congrFun hh i) i
  simpa [Matrix.smul_apply] using hi

omit [Fintype A] [DecidableEq A] in
/-- On every actual four-color top flag the prescribed scalar phases satisfy the
oriented multiplicative tetrahedron cocycle relation, by associativity of gains. -/
theorem tetra_cocycle [Nonempty r] (H : Edge K → Gain (F := F) (r := r))
    (phase : Triangle K → Fˣ) (h : Curved K H phase)
    (x : TopCell (faceInclusion K : ∀ i j : Fin 4, ColoredFace K i → ColoredFace K j → Prop)) :
    phase (face K x 0 1 2 (by decide) (by decide)) * phase (face K x 0 2 3 (by decide) (by decide)) =
      phase (face K x 1 2 3 (by decide) (by decide)) * phase (face K x 0 1 3 (by decide) (by decide)) := by
  let a := face K x 0 1 2 (by decide) (by decide)
  let b := face K x 0 2 3 (by decide) (by decide)
  let c := face K x 1 2 3 (by decide) (by decide)
  let d := face K x 0 1 3 (by decide) (by decide)
  change phase a * phase b = phase c * phase d
  apply Units.ext
  apply scalar_cancel (H (e02 K b))
  calc
    (↑(phase a * phase b) : F) • (↑(H (e02 K b)) : Matrix r r F) =
        ((↑(H (e01 K a)) : Matrix r r F) * (↑(H (e12 K a)) : Matrix r r F)) *
          (↑(H (e12 K b)) : Matrix r r F) := by
          rw [h a, Matrix.smul_mul, show e02 K a = e01 K b by rfl, h b]
          simp [smul_smul]
    _ = (↑(H (e01 K d)) : Matrix r r F) *
        ((↑(H (e01 K c)) : Matrix r r F) * (↑(H (e12 K c)) : Matrix r r F)) := by
          rw [mul_assoc]
          rfl
    _ = (↑(phase c * phase d) : F) • (↑(H (e02 K b)) : Matrix r r F) := by
          rw [h c, Matrix.mul_smul, show e02 K c = e12 K d by rfl, h d]
          simp [smul_smul, show e02 K d = e02 K b by rfl]

/-- A projectively trivial lift is a scalar rephasing of vertex-to-vertex transport. -/
def potentialGain (P : Vertex K → Gain (F := F) (r := r)) : Edge K → Gain (F := F) (r := r) :=
  fun e => (P e.val.1)⁻¹ * P e.val.2

omit [Fintype A] [DecidableEq A] in
private theorem potential_flat (P : Vertex K → Gain (F := F) (r := r)) :
    Curved K (potentialGain K P) (fun _ => 1) := by
  intro t
  simp only [Units.val_one, one_smul]
  change (↑((P t.val.1)⁻¹ * P t.val.2.1 * ((P t.val.2.1)⁻¹ * P t.val.2.2)) : Matrix r r F) =
    ↑((P t.val.1)⁻¹ * P t.val.2.2)
  simp [mul_assoc]

/-- If a phase admits a lift of a projectively trivial vertex potential, every
closed integer triangular flag cycle must have trivial phase. -/
theorem trivial_potential_obstruction [Nonempty r]
    (P : Vertex K → Gain (F := F) (r := r)) (g : Edge K → Fˣ)
    (phase : Triangle K → Fˣ) (h : Curved K (rephase K (potentialGain K P) g) phase)
    (z : Triangle K → ℤ) (hz : ∀ e, boundary K z e = 0) : evaluate K phase z = 1 := by
  have h' := rephase_curved K (potentialGain K P) (fun _ => 1) (potential_flat K P) g
  have hp : phase = coboundary K g := by
    funext t
    apply Units.ext
    apply scalar_cancel ((rephase K (potentialGain K P) g) (e02 K t))
    exact (h t).symm.trans (by simpa using h' t)
  rw [hp, coboundary_pairing]
  simp [hz]

end D5.S3.Combinatorics.Probability.Topology.CurvedFlagHolonomy
