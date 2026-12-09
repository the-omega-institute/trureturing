/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantRootClasses
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantRootClasses
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The explicit one-in-three verifier uses at most 42 gates per clause plus 12 per root and three extra gates, with degree at most three per clause plus two per root. Its Boolean sum gives the uniform root family's VNP membership. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantRootCircuit
import D5.S3.Geometry.AngularReadouts.SharedSlotBoxVP

namespace D5.S3.Geometry.AngularReadouts.KleinOctantRootClasses
open KleinOctantRootCircuit KleinOctantRookRoots KleinOctantBooleanSum DiagonalSlotRooks MvPolynomial
set_option autoImplicit false

abbrev Wire (q : ℕ) := (Fin (roots q) × Bool) ⊕ Fin (roots q)
private noncomputable def y {q : ℕ} (i : Fin (roots q)) : MvPolynomial (Wire q) ℚ := X (.inr i)
private noncomputable def w {q : ℕ} (i : Fin (roots q)) (b : Bool) : MvPolynomial (Wire q) ℚ := X (.inl (i,b))
noncomputable def witness (q : ℕ) := term (formula (boardEdges q)) (w (q:=q)) y

private theorem negbit {q : ℕ} (i : Fin (roots q)) : Nc.CSize (1-y i) 5 1 := by
  have c := Nc.CSize.const (X:=Wire q) (1:ℚ)
  have d := Nc.CSize.const (X:=Wire q) (-1:ℚ)
  have h := (c.mono (d':=1) le_rfl (by decide)).add (d.mul (Nc.CSize.var (F:=ℚ) (.inr i)))
  simpa [y,sub_eq_add_neg] using h

theorem size (q : ℕ) : Nc.CSize (witness q) (42*len (boardEdges q)+12*roots q+3)
    (3*len (boardEdges q)+2*roots q) := by
  let F := formula (boardEdges q)
  have g (i : Fin (roots q)) : Nc.CSize (y i) 1 1 := Nc.CSize.var _
  have root (i : Fin (roots q)) : Nc.CSize ((1-y i)*w i false+y i*w i true) 11 2 :=
    ((negbit i).mul (Nc.CSize.var _)).add ((g i).mul (Nc.CSize.var _))
  have test (c) : Nc.CSize (indicator (y (F c 0)) (y (F c 1)) (y (F c 2))) 41 3 :=
    ((((g _).mul (negbit _)).mul (negbit _)).add (((negbit _).mul (g _)).mul (negbit _))).add
      (((negbit _).mul (negbit _)).mul (g _))
  have h := (Nc.CSize.prod Finset.univ (fun c _ => test c)).mul (Nc.CSize.prod Finset.univ (fun i _ => root i))
  simp only [Finset.card_univ,Fintype.card_fin] at h
  exact h.mono (by omega) (by omega)

theorem witness_sum (q : ℕ) : family.poly q=∑ a : Fin (roots q) → Bool, Nc.bits (witness q) a := by
  rw [boolean_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp only [witness,term,KleinOctantBooleanSum.indicator,Nc.bits,y,w,bit,Function.comp_apply,
    map_mul,map_prod,map_add,map_sub,map_one,aeval_X,Sum.elim_inl,Sum.elim_inr]
  rfl

theorem member : family ∈ Statement.VNP ℚ := by
  refine ⟨roots,witness,⟨max (8*(1+5)) ((1+5)^8),?_⟩,witness_sum⟩
  intro q
  have env := SharedSlotBoxVP.power_envelope 8 1 q (q+4) (by simp)
  have cap := root_bound q
  have clauses : len (boardEdges q)≤roots q := by unfold roots; omega
  have budget : 54*roots q+3≤(q+4)^8 := by
    calc
      _ ≤ 54*(2*q^3+2*q^2+q)+3 := by omega
      _ ≤ _ := by ring_nf; omega
  have h := size q
  refine ⟨?_,h.2.trans ((show _≤54*roots q+3 by omega).trans (budget.trans env)),
    h.1.mono ((show _≤54*roots q+3 by omega).trans (budget.trans env))⟩
  change Fintype.card (Wire q)≤_
  simp only [Wire,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
  exact (show _≤54*roots q+3 by omega).trans (budget.trans env)

theorem classification : family ∈ Statement.VNP ℚ ∧ family ∉ Statement.VP ℚ := ⟨member,not_vp⟩

end D5.S3.Geometry.AngularReadouts.KleinOctantRootClasses
