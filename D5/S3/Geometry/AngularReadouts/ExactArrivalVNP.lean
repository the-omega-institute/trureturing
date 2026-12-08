/- GID: D5/S3/Geometry/AngularReadouts/ExactArrivalVNP
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ExactArrivalVNP
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The exact first-arrival layer at any family of depths is in rational VNP for polynomially many expanded frames and observations, using the native rectangular tableau without additional witness bits. -/
import D5.S3.Geometry.AngularReadouts.ArrivalDepthMask
import D5.S3.Geometry.AngularReadouts.RectangularRayVNP

namespace D5.S3.Geometry.AngularReadouts.ExactArrivalVNP
open BlueprintRayAddress IntervalSlotReader IntervalTape SparseSlotOrientations SparsePinnedRay
open PrimitiveGateReduction RectangularRayCertificate RectangularRayVNP ArrivalDepthMask ExactArrivalProjection
open AxisFramePolynomial AxisRaySums RayTableauBits RayLiftWiring FreeSlotPolynomial MvPolynomial
set_option autoImplicit false
variable {n : ℕ}

private noncomputable def weight (h : ℕ) (c : Fin 3) (gs : List Gate) :=
  if firstDepth (address c gs)=some h then term n gs else 0

private theorem layer_bits (h : ℕ) (ps : Pins n) (ws : List Window) (c : Fin 3) (box : Ray) :
    layer h ps ws c box=∑ b : Index n → Bool,
      if Accept ps ws c box b then weight (n:=n) h c (List.ofFn (readGate b)) else 0 := by
  classical
  rw [← sum_bits,layer,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  by_cases yes : verify ps ws c p=true
  · obtain ⟨gs,len,rfl,_,_⟩ := (RectangularRayQueries.gate_witness ..).mp yes
    rw [score_address _ _ _ _ _ len yes,score_address _ _ _ _ _ len yes]
    rfl
  · simp [score,yes]

noncomputable def certificateSumTerm (h : ℕ) (ps : Pins n) (ws : List Window) (c : Fin 3) (box : Ray) :=
  summand ps ws c box * (mask n h).eval C (X ∘ Sum.inr ∘ Fintype.equivFin (Index n))

theorem exact_sum (h : ℕ) (ps : Pins n) (ws : List Window) (c : Fin 3) (box : Ray) :
    layer h ps ws c box = ∑ e : Fin (Fintype.card (Index n)) → Bool,
      aeval (Sum.elim X (fun i => if e i then 1 else 0)) (certificateSumTerm h ps ws c box) := by
  classical
  rw [layer_bits]
  apply Fintype.sum_equiv (enumerate n)
  intro b
  let v : Var n ⊕ Fin (Fintype.card (Index n)) → MvPolynomial (Var n) ℚ :=
    Sum.elim X (fun i => if enumerate n b i then 1 else 0)
  have rel : v ∘ Sum.inr ∘ Fintype.equivFin (Index n)=assign b := by
    funext i
    change (if b ((Fintype.equivFin (Index n)).symm ((Fintype.equivFin (Index n)) i)) then 1 else 0)=_
    rw [Equiv.symm_apply_apply]; rfl
  change _=aeval v (certificateSumTerm h ps ws c box)
  rw [certificateSumTerm,map_mul,SlotCircuitVNP.formula_subst,rel,mask_eval h c]
  have base := summand_value ps ws c box b
  change aeval v _=_ at base
  rw [base,weight,term_on]
  split <;> split <;> simp

theorem size (h : ℕ) (ps : Pins n) (ws : List Window) (c : Fin 3) (box : Ray) :
    let t := 3*n-(h-1)
    Nc.CSize (certificateSumTerm h ps ws c box)
      (4*(RectangularRayFormula.gateBound n ws.length ps.entries.length+253*n)+3 + (4*(3*t)+1)+1)
      (RectangularRayFormula.degreeBound n ws.length ps.entries.length+7*n+2*t) := by
  dsimp only
  have base := RectangularRayVNP.size ps ws c box
  have maskSize := SlotCircuitVNP.formula_size (mask n h) (Sum.inr (α:=Var n) ∘ Fintype.equivFin (Index n))
  have cap := ArrivalDepthMask.bounds n h
  exact (base.mul maskSize).mono (by omega) (by omega)

noncomputable def family (frames depth : ℕ → ℕ) (ps : ∀ k, Pins (frames k)) (ws : ℕ → List Window)
    (offset : ℕ → Fin 3) (box : ℕ → Ray) : Statement.Family ℚ where
  vars k := Var (frames k)
  poly k := layer (depth k) (ps k) (ws k) (offset k) (box k)

theorem member (frames depth : ℕ → ℕ) (ps : ∀ k, Pins (frames k)) (ws : ℕ → List Window)
    (offset : ℕ → Fin 3) (box : ℕ → Ray)
    (bounded : ∃ a : ℕ, ∀ k, frames k+(ws k).length+(ps k).entries.length≤k^a+a) :
    family frames depth ps ws offset box ∈ Statement.VNP ℚ := by
  obtain ⟨a,lim⟩ := bounded
  let K := max (21*(a+5)) ((a+5)^21)
  refine ⟨fun k => Fintype.card (Index (frames k)),fun k => certificateSumTerm (depth k) (ps k) (ws k) (offset k) (box k),
    ⟨K,fun k => ?_⟩,fun k => exact_sum ..⟩
  let m := frames k+(ws k).length+(ps k).entries.length
  have fn : frames k ≤ m := by dsimp [m]; omega
  have major : (m+4)^21≤k^K+K := SharedSlotBoxVP.power_envelope 21 a k _ (Nat.add_le_add_right (lim k) 4)
  obtain ⟨g,d,v⟩ := envelope (frames k) (ws k).length (ps k).entries.length m fn
    (by dsimp [m]; omega) (by dsimp [m]; omega)
  have slack : (m+4)^20+36*m+2 ≤ (m+4)^21 := by ring_nf; omega
  have sz := size (depth k) (ps k) (ws k) (offset k) (box k)
  refine ⟨?_,sz.2.trans (by omega),sz.1.mono (by omega)⟩
  change Fintype.card (Var (frames k) ⊕ Fin (Fintype.card (Index (frames k))))≤_
  rw [Fintype.card_sum,Fintype.card_fin,RayTableauBits.size]
  simp only [Var,Fintype.card_prod,Fintype.card_fin,FreeSlotPolynomial.names]
  rw [Nat.mul_comm (frames k) 36]
  omega

end D5.S3.Geometry.AngularReadouts.ExactArrivalVNP
