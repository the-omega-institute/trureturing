/- GID: D5/S3/Geometry/AngularReadouts/LinearSlotProgram
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/LinearSlotProgram
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The product of homogeneous linear frame layers expands into native visible words weighted by their ordered products of rational transition matrices. -/
import D5.S3.Geometry.AngularReadouts.OrderedSlotProgram

namespace D5.S3.Geometry.AngularReadouts.LinearSlotProgram
open FreeSlotPolynomial OrderedSlotProgram MvPolynomial
set_option autoImplicit false

private theorem expand {n d : ℕ} {R : Type} [CommSemiring R]
    (w : Fin n → Name → R) (m : Fin n → Name → Sq d R) :
    (List.ofFn fun i => ∑ s, w i s • m i s).prod=
      ∑ s : Fin n → Name, (∏ i, w i (s i)) • (List.ofFn fun i => m i (s i)).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,List.prod_cons,ih (fun i => w i.succ) (fun i => m i.succ)]
    rw [←(Fin.consEquiv (fun _ : Fin (n+1) => Name)).sum_comp,
      Fintype.sum_prod_type]
    simp only [Finset.sum_mul,Finset.mul_sum,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
      Fin.prod_univ_succ,List.ofFn_succ,List.prod_cons,Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ]
    rw [Finset.sum_comm]
    simp only [mul_comm]

noncomputable def linear {d : ℕ} (m : Name → Sq d ℚ) : Sq d (MvPolynomial Name ℚ) :=
  ∑ s, (X s : MvPolynomial Name ℚ) • (C : ℚ →+* MvPolynomial Name ℚ).mapMatrix (m s)

noncomputable def program {d n : ℕ} {ι : Type} (p : Fin n → ι)
    (a b : Sq d ℚ) (m : Fin n → Name → Sq d ℚ) : Program ι d :=
  [.scalar a] ++ List.ofFn (fun i => .read (p i) (linear (m i))) ++ [.scalar b]

theorem reads {d n : ℕ} {ι : Type} (p : Fin n → ι) (a b : Sq d ℚ) (m : Fin n → Name → Sq d ℚ) :
    order (program p a b m)=List.ofFn p := by
  simp only [program,order,List.filterMap_append,List.filterMap_cons,frame,List.filterMap_nil,
    List.nil_append,List.append_nil]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ,List.filterMap_cons,List.ofFn_succ]
    change _ :: _ = _ :: _
    exact congrArg (List.cons _) (ih _ _)

private theorem atFrame {d : ℕ} {ι : Type} (p : ι) (m : Name → Sq d ℚ) :
    layer (.read p (linear m)) = ∑ s, (X (p,s) : Poly ι) • (C : ℚ →+* Poly ι).mapMatrix (m s) := by
  apply Matrix.ext
  intro i j
  simp only [layer,linear,RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.sum_apply,Matrix.smul_apply,
    smul_eq_mul,map_sum,map_mul]
  apply Finset.sum_congr rfl
  intro s _
  exact congrArg₂ (·*·) (rename_X _ s) (rename_C _ _)

theorem expansion {d n : ℕ} {ι : Type} (p : Fin n → ι)
    (a b : Sq d ℚ) (m : Fin n → Name → Sq d ℚ) :
    run (program p a b m)=∑ s : Fin n → Name,
      (∏ i, (X (p i,s i) : Poly ι)) • C.mapMatrix (a*(List.ofFn fun i => m i (s i)).prod*b) := by
  unfold program
  rw [append,append]
  simp only [run,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,List.map_ofFn]
  change C.mapMatrix a*(List.ofFn (fun i => layer (.read (p i) (linear (m i))))).prod*C.mapMatrix b=_
  simp_rw [atFrame]
  rw [expand]
  simp only [Finset.mul_sum,Finset.sum_mul,Matrix.mul_smul,Matrix.smul_mul,map_mul,map_list_prod,List.map_ofFn]
  rfl

end D5.S3.Geometry.AngularReadouts.LinearSlotProgram
