/- GID: D5/S3/Geometry/AngularReadouts/RectangularRayVNP
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/RectangularRayVNP
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Independent-slot rectangular ray polynomials over the rationals form a VNP family whenever the expanded frame and observation counts are polynomially bounded. -/
import D5.S3.Geometry.AngularReadouts.RectangularRayFormula
import D5.S3.Geometry.AngularReadouts.SlotCircuitVNP
import D5.S3.Geometry.AngularReadouts.SharedSlotBoxVP

namespace D5.S3.Geometry.AngularReadouts.RectangularRayVNP
open BooleanLookupFormula RayLiftWiring RayTableauBits RectangularRayFormula BlueprintRayAddress
open SparseSlotOrientations FreeSlotPolynomial IntervalTape IntervalSlotReader MvPolynomial
set_option autoImplicit false
variable {n : ℕ}

abbrev Mixed (n : ℕ) := AxisFramePolynomial.Var n ⊕ Index n

def factor (i : Fin n) : Formula (Mixed n) :=
  Formula.lookup 6 (fun j => .var (.inr (.inl (i,j))))
    (fun x => .var (.inl (i,name (slot (pack x)))))
def weights (n : ℕ) := Formula.product (List.ofFn (factor (n:=n)))

private theorem weight_bounds (n : ℕ) : (weights n).gates≤253*n ∧ (weights n).degree≤7*n := by
  have leaf (i : Fin n) : (factor i).gates≤252 ∧ (factor i).degree≤7 := by
    have h := Formula.lookup_bounds (σ:=Mixed n) 6 (fun j => .var (.inr (.inl (i,j))))
      (fun x => .var (.inl (i,name (slot (pack x))))) 0 1 (fun _ => ⟨rfl,le_rfl⟩) (fun _ => ⟨le_rfl,le_rfl⟩)
    change (factor i).gates+4≤256 ∧ (factor i).degree≤7 at h
    omega
  simpa [weights] using Formula.product_bounds _ 252 7 (List.forall_mem_ofFn_iff.mpr leaf)

private theorem weight_eval (b : Index n → Bool) :
    (weights n).eval C (Sum.elim X (assign b))=∏ i, X (R:=ℚ) (i,name (slot (readGate b i))) := by
  have each (i : Fin n) : (factor i).eval C (Sum.elim X (assign b))=X (R:=ℚ) (i,name (slot (readGate b i))) := by
    rw [factor,Formula.eval_lookup _ _ _ _ _ (fun j => b (.inl (i,j))) (fun _ => rfl)]
    rfl
  simp only [weights,Formula.eval_product,List.map_ofFn,List.prod_ofFn,Function.comp_apply,each]

private noncomputable def label (n : ℕ) : Mixed n → AxisFramePolynomial.Var n ⊕ Fin (Fintype.card (Index n)) :=
  Sum.map id (Fintype.equivFin (Index n))

noncomputable def summand (ps : Pins n) (ws : List Window) (c₀ : Fin 3) (box : Ray) :=
  (accept ps ws c₀ box).eval C (X (R:=ℚ) ∘ label n ∘ Sum.inr) *
    (weights n).eval C (X ∘ label n)

noncomputable def enumerate (n : ℕ) :=
  (Fintype.equivFin (Index n)).arrowCongr (Equiv.refl Bool)

theorem summand_value (ps : Pins n) (ws : List Window) (c₀ : Fin 3) (box : Ray) (b : Index n → Bool) :
    aeval (Sum.elim X (fun i => if enumerate n b i then 1 else 0)) (summand ps ws c₀ box)=
      if RectangularRayCertificate.Accept ps ws c₀ box b then
        ∏ i, X (R:=ℚ) (i,name (slot (readGate b i))) else 0 := by
  let q := Fintype.equivFin (Index n)
  let e := enumerate n b
  let v : AxisFramePolynomial.Var n ⊕ Fin (Fintype.card (Index n)) → MvPolynomial (AxisFramePolynomial.Var n) ℚ :=
    Sum.elim X (fun i => if e i then 1 else 0)
  have rel : v ∘ label n=Sum.elim X (assign b) := by
    funext i; cases i with
    | inl i => rfl
    | inr i => change (if b (q.symm (q i)) then 1 else 0)=_; rw [q.symm_apply_apply]; rfl
  change aeval v (summand ps ws c₀ box)=_
  rw [summand,map_mul,SlotCircuitVNP.formula_subst,SlotCircuitVNP.formula_subst,← Function.comp_assoc v,rel]
  change (accept ps ws c₀ box).eval C (assign b)*(weights n).eval C (Sum.elim X (assign b))=_
  rw [accept_eval,weight_eval]
  split <;> simp

theorem sum_fin (ps : Pins n) (ws : List Window) (c₀ : Fin 3) (box : Ray) :
    AxisFramePolynomial.polynomial ps ws c₀ box =
      ∑ e : Fin (Fintype.card (Index n)) → Bool,
        aeval (Sum.elim X (fun i => if e i then 1 else 0)) (summand ps ws c₀ box) := by
  classical
  rw [RectangularRayCertificate.polynomial]
  apply Fintype.sum_equiv (enumerate n)
  intro b
  exact (summand_value ps ws c₀ box b).symm

theorem size (ps : Pins n) (ws : List Window) (c₀ : Fin 3) (box : Ray) :
    Nc.CSize (summand ps ws c₀ box) (4*(gateBound n ws.length ps.entries.length+253*n)+3)
      (degreeBound n ws.length ps.entries.length+7*n) := by
  have acc := RectangularRayFormula.bounds ps ws c₀ box
  have wt := weight_bounds n
  exact ((SlotCircuitVNP.formula_size (accept ps ws c₀ box) (label n ∘ Sum.inr)).mul
    (SlotCircuitVNP.formula_size (weights n) (label n))).mono (by omega) (by omega)

noncomputable def family (frames : ℕ → ℕ) (ps : ∀ k, Pins (frames k)) (ws : ℕ → List Window)
    (offset : ℕ → Fin 3) (box : ℕ → Ray) : Statement.Family ℚ where
  vars k := AxisFramePolynomial.Var (frames k)
  poly k := AxisFramePolynomial.polynomial (ps k) (ws k) (offset k) (box k)

theorem envelope (n w p m : ℕ) (hn : n ≤ m) (hw : w ≤ m) (hp : p ≤ m) :
    4*(gateBound n w p+253*n)+3≤(m+4)^20 ∧ degreeBound n w p+7*n≤(m+4)^20 ∧
      36*n+(81*n^2+105*n+6)≤(m+4)^20 := by
  have g : gateBound n w p≤gateBound m m m := by
    unfold gateBound RayDynamicGeometry.rowGates RayRegisterReadout.runBound; gcongr
  have d : degreeBound n w p≤degreeBound m m m := by
    unfold degreeBound RayDynamicGeometry.rowDegree; gcongr
  have v : 36*n+(81*n^2+105*n+6)≤36*m+(81*m^2+105*m+6) := by gcongr
  have major : 4*(gateBound m m m+253*m)+3≤(m+4)^20 ∧ degreeBound m m m+7*m≤(m+4)^20 ∧
      36*m+(81*m^2+105*m+6)≤(m+4)^20 := by
    unfold gateBound degreeBound RayDynamicGeometry.rowGates RayDynamicGeometry.rowDegree RayRegisterReadout.runBound
    constructor
    · ring_nf; omega
    constructor <;> ring_nf <;> omega
  omega

/-- Nonuniform families may fix any coordinate caps and any window endpoints. -/
theorem member (frames : ℕ → ℕ) (ps : ∀ k, Pins (frames k)) (ws : ℕ → List Window)
    (offset : ℕ → Fin 3) (box : ℕ → Ray)
    (bounded : ∃ a : ℕ, ∀ k, frames k+(ws k).length+(ps k).entries.length≤k^a+a) :
    family frames ps ws offset box ∈ Statement.VNP ℚ := by
  obtain ⟨a,lim⟩ := bounded
  let K := max (20*(a+5)) ((a+5)^20)
  refine ⟨fun k => Fintype.card (Index (frames k)),fun k => summand (ps k) (ws k) (offset k) (box k),
    ⟨K,fun k => ?_⟩,fun k => sum_fin ..⟩
  let m := frames k+(ws k).length+(ps k).entries.length
  have major : (m+4)^20≤k^K+K := SharedSlotBoxVP.power_envelope 20 a k _ (Nat.add_le_add_right (lim k) 4)
  obtain ⟨g,d,v⟩ := envelope (frames k) (ws k).length (ps k).entries.length m
    (by dsimp [m]; omega) (by dsimp [m]; omega) (by dsimp [m]; omega)
  have sz := size (ps k) (ws k) (offset k) (box k)
  refine ⟨?_,sz.2.trans (d.trans major),sz.1.mono (g.trans major)⟩
  change Fintype.card (AxisFramePolynomial.Var (frames k) ⊕ Fin (Fintype.card (Index (frames k))))≤_
  rw [Fintype.card_sum,Fintype.card_fin,RayTableauBits.size]
  simpa only [AxisFramePolynomial.Var,Fintype.card_prod,Fintype.card_fin,FreeSlotPolynomial.names,
    Nat.mul_comm 36] using v.trans major

end D5.S3.Geometry.AngularReadouts.RectangularRayVNP
