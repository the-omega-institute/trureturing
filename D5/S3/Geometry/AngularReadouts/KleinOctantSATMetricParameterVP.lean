/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATMetricParameterVP
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATMetricParameterVP
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: When every edge scalar is a polynomial of the six shared lengths, total degree is at most E times the scalar degree plus 128E. Polynomial scalar degree puts the restricted family in nonuniform rational VP. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATMetricParameterBarrier
import D5.S3.Geometry.AngularReadouts.SharedSlotBoxVP

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATMetricParameterVP
set_option autoImplicit false

open GridIncidence GridPortPartition TwoSquareTransfer MvPolynomial
open KleinOctantSATTetrahedronPolynomial KleinOctantSATMetricParameterBarrier

abbrev P := MvPolynomial (Fin 6) ℚ

private theorem prod_degree {ι : Type*} (s : Finset ι) (f : ι → P) (d : ℕ)
    (bound : ∀ i, (f i).totalDegree≤d) : (s.prod f).totalDegree ≤ s.card*d := by
  apply (totalDegree_finsetProd s f).trans
  simpa only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] using Finset.sum_le_sum (s:=s) (fun i _ => bound i)

private theorem kernel_degree (i j : Address) : (kernel (C : ℚ →+* P) X i j).totalDegree≤1 := by
  apply (totalDegree_finsetSum ..).trans
  apply Finset.sup_le
  intro k _
  apply (totalDegree_mul _ _).trans
  simp

private theorem rest_degree (i : Address) : (remaining (kernel (C : ℚ →+* P) X) i).totalDegree≤63 := by
  apply (prod_degree _ _ 1 (fun j => kernel_degree j j)).trans
  rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ]
  decide

private theorem local_degree (w : P) (i j : Address) :
    (localFactor C (kernel C X) w i j).totalDegree≤128+w.totalDegree := by
  let G := kernel (C : ℚ →+* P) X
  have a := (totalDegree_mul (remaining G i) (remaining G j)).trans (Nat.add_le_add (rest_degree i) (rest_degree j))
  have b := (totalDegree_mul (G i i) (G j j)).trans (Nat.add_le_add (kernel_degree i i) (kernel_degree j j))
  have s : (w-1).totalDegree≤w.totalDegree := (totalDegree_sub _ _).trans (by simp)
  have c := (totalDegree_pow (G i j) 2).trans (Nat.mul_le_mul_left 2 (kernel_degree i j))
  have d := (totalDegree_mul (w-1) (G i j^2)).trans (Nat.add_le_add s c)
  unfold localFactor
  apply (totalDegree_mul _ _).trans
  have head := totalDegree_mul (C (σ:=Fin 6) KleinOctantSATCoordinateClearing.calibration) (remaining G i*remaining G j)
  rw [totalDegree_C,zero_add] at head
  have tail := totalDegree_add (G i i*G j j) ((w-1)*(G i j)^2)
  change _+_≤_
  exact (Nat.add_le_add (head.trans a) (tail.trans (max_le_max b d))).trans (by omega)

theorem degree {q : ℕ} (w : EdgeId q → P) (d : ℕ) (hd : ∀ e, (w e).totalDegree≤d) :
    (tied q w).totalDegree≤Fintype.card (EdgeId q)*(128+d) := by
  apply (totalDegree_finsetSum ..).trans
  refine Finset.sup_le fun h _ => ?_
  apply (prod_degree _ _ (128+d) (fun e => (local_degree (w e) _ _).trans (by have := hd e; omega))).trans
  rw [Finset.card_univ]

theorem support_six (p : P) : p.support.card≤(p.totalDegree+1)^6 := by
  classical
  let f (m : ↥p.support) (i : Fin 6) : Fin (p.totalDegree+1) :=
    ⟨m.val i,Nat.lt_succ_of_le (degreeOf_le_iff.mp (degreeOf_le_totalDegree p i) _ m.property)⟩
  have inj : Function.Injective f := by
    intro m a h
    apply Subtype.ext
    ext i
    exact congrArg Fin.val (congrFun h i)
  simpa only [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin] using Fintype.card_le_of_injective _ inj

noncomputable def family (w : (q : ℕ) → EdgeId q → P) : Statement.Family ℚ where
  vars _ := Fin 6
  poly q := tied q (w q)

private theorem family_degree_bound (a b q : ℕ) (hb : a+200≤b) (hc : 14000000≤b)
    (w : EdgeId q → P) (hd : ∀ e, (w e).totalDegree≤q^a+a) :
    6+(tied q w).totalDegree≤q^(max (4*(b+5)) ((b+5)^4)) + max (4*(b+5)) ((b+5)^4) := by
  let u := q^b+b+4
  have up : u^4≤q^(max (4*(b+5)) ((b+5)^4)) + max (4*(b+5)) ((b+5)^4) := SharedSlotBoxVP.power_envelope 4 b q u le_rfl
  have mon (r : ℕ) (hr : r≤b) : q^r≤q^b+1 := by
    by_cases hq : q=0
    · subst q
      exact (Nat.pow_le_pow_left (by decide : 0≤1) r).trans (by simp)
    · have h := Nat.pow_le_pow_right (Nat.pos_of_ne_zero hq) hr
      omega
  have qa := mon a (by omega)
  have q1 := mon 1 (by omega)
  rw [pow_one] at q1
  have base : q+1≤u := by dsimp [u]; omega
  have coeff : 14000000≤u := by dsimp [u]; omega
  have weight : 128+(q^a+a)+6≤u := by
    dsimp only [u]
    omega
  have edges : Fintype.card (EdgeId q)+1≤14000000*(q+1)^2 := by nlinarith [edge_bound q]
  have prod := Nat.mul_le_mul (edges.trans (Nat.mul_le_mul coeff (Nat.pow_le_pow_left base 2))) weight
  have deg := degree w _ hd
  apply le_trans _ up
  have finish (e t v z : ℕ) (hdeg : z≤e*t) (hcost : (e+1)*(t+6)≤v) : 6+z≤v := by nlinarith
  apply finish _ _ _ _ deg
  exact prod.trans_eq (by ring)

theorem member (w : (q : ℕ) → EdgeId q → P)
    (bounded : ∃ a : ℕ, ∀ q e, (w q e).totalDegree≤q^a+a) : family w ∈ Statement.VP ℚ := by
  obtain ⟨a,hd⟩ := bounded
  apply SharedSlotBoxVP.sparse_family
  · intro q
    exact (support_six _).trans (Nat.pow_le_pow_right (by omega) (by decide : 6≤36))
  · let b := a+14000000
    refine ⟨max (4*(b+5)) ((b+5)^4),fun q => ?_⟩
    change Fintype.card (Fin 6)+(tied q (w q)).totalDegree≤_
    rw [Fintype.card_fin]
    exact family_degree_bound a b q (by dsimp [b]; omega) (by dsimp [b]; omega) _ (hd q)


end D5.S3.Geometry.AngularReadouts.KleinOctantSATMetricParameterVP
