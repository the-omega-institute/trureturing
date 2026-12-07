/- GID: D5/S3/Geometry/AngularReadouts/ConcentricSlotProgram
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ConcentricSlotProgram
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Native frame order forces exponential width on concentric shells. An explicit program reading the same frames one shell at a time has constant width at each fixed shell target. -/
import D5.S3.Geometry.AngularReadouts.ConcentricSlotRank
import D5.S3.Geometry.AngularReadouts.SingleWindowProgram

namespace D5.S3.Geometry.AngularReadouts.ConcentricSlotProgram
open OrderedSlotProgram ConcentricSlotWindows SingleWindowRank FreeSlotPolynomial MvPolynomial
open SingleWindowProgram (anchor)
set_option autoImplicit false

theorem native_lower {k d : ℕ} (cs : Fin k → Fin 3) (p : Program (Fin (Length k)) d)
    (src dst : Fin d) (reads : order p=List.ofFn id)
    (computes : run p src dst=unrestricted (Length k) (windows cs)) : ConcentricSlotRank.count cs ≤ d := by
  apply ConcentricSlotRank.lower cs
  obtain ⟨l,r,h⟩ := cut (c:=Half k) (n:=Half k) p src dst reads
  exact ⟨l,r,computes ▸ h⟩

def shellOrder (k : ℕ) := (List.ofFn fun j : Fin k => List.ofFn fun t : Fin 8 => position k (j,t)).flatten

/-- The flat reading list enumerates the original frame indices bijectively. -/
theorem permutes (k : ℕ) : (shellOrder k).Perm (List.ofFn (id : Fin (Length k) → _)) := by
  let e : Fin (k*8) ≃ Fin (Length k) := finProdFinEquiv.symm.trans (position k)
  have eq : List.ofFn e=shellOrder k := by
    rw [List.ofFn_mul]
    unfold shellOrder
    congr 1
    apply congrArg List.ofFn
    funext j
    apply congrArg List.ofFn
    funext t
    change position k (finProdFinEquiv.symm _) = position k (j,t)
    congr 1
    apply finProdFinEquiv.symm_apply_eq.mpr
    apply Fin.ext; change j.val*8+t.val=t.val+8*j.val; omega
  rw [←eq]
  apply (List.perm_ext_iff_of_nodup (List.nodup_ofFn.mpr e.injective) (List.nodup_ofFn.mpr Function.injective_id)).mpr
  intro i
  simp [List.mem_ofFn,e.surjective i]

private noncomputable def oneShell (k : ℕ) (c : Fin 3) (j : Fin k) : Program (Fin (Length k)) (width c) :=
  (SingleWindowProgram.block c).map (relabel fun t => position k (j,t))

noncomputable def grouped (k : ℕ) (c : Fin 3) : Program (Fin (Length k)) (width c) :=
  (List.ofFn (oneShell k c)).flatten

private theorem order_map {ι κ : Type} {d : ℕ} (f : ι → κ) (p : Program ι d) :
    order (p.map (relabel f))=(order p).map f := by
  induction p with
  | nil => rfl
  | cons cmd p ih =>
    cases cmd with
    | scalar m => exact ih
    | read i m => exact congrArg (List.cons (f i)) ih

theorem grouped_order (k : ℕ) (c : Fin 3) : order (grouped k c)=shellOrder k := by
  have flatten_order {ι : Type} {d : ℕ} (ps : List (Program ι d)) :
      order ps.flatten=(ps.map order).flatten := by
    induction ps with
    | nil => rfl
    | cons p ps ih => simpa [order] using congrArg (List.append (order p)) ih
  simp only [grouped,flatten_order,List.map_ofFn,shellOrder]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext j
  simp [oneShell,order_map,SingleWindowProgram.reads]

private theorem combine {R : Type} [CommSemiring R] {d : ℕ} (a : Fin d)
    (ms : List (Sq d R × R))
    (h : ∀ v ∈ ms, ∀ j, v.1 a j=if j=a then v.2 else 0) :
    ∀ j, (ms.map Prod.fst).prod a j=if j=a then (ms.map Prod.snd).prod else 0 := by
  induction ms with
  | nil => intro j; simp [Matrix.one_apply,eq_comm]
  | cons v vs ih =>
    have row := h v (List.mem_cons_self ..)
    have tail := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    intro j
    simp only [List.map_cons,List.prod_cons,Matrix.mul_apply,row,ite_mul,zero_mul,Finset.sum_ite_eq',
      Finset.mem_univ,ite_true,tail,mul_ite,mul_zero]

theorem grouped_computes (k : ℕ) (c : Fin 3) :
    run (grouped k c) (anchor c) (anchor c)=unrestricted (Length k) (windows (fun _ : Fin k => c)) := by
  let value (j : Fin k) := rename (ConcentricSlotFormula.vars j) (unrestricted 8 [localWindow c])
  let ms := List.ofFn fun j => (run (oneShell k c j),value j)
  have one (j : Fin k) (t : Fin (width c)) :
      run (oneShell k c j) (anchor c) t=if t=anchor c then value j else 0 := by
    rw [oneShell,relabel_run]
    simp only [RingHom.mapMatrix_apply,Matrix.map_apply,SingleWindowProgram.computes,true_and]
    have vars : Prod.map (fun t => position k (j,t)) (id : Name → Name)=ConcentricSlotFormula.vars j := rfl
    by_cases ht : t=anchor c <;> simp [ht,value,vars]
  have eq := combine (anchor c) ms (by
    intro v hv t
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hv
    exact one j t) (anchor c)
  rw [ConcentricSlotFormula.polynomial]
  simpa only [grouped,run,List.map_flatten,List.prod_flatten,List.map_ofFn,ms,value,
    Function.comp_def,List.prod_ofFn,ite_true] using eq

theorem zero_native {k d : ℕ} (p : Program (Fin (Length k)) d) (src dst : Fin d)
    (reads : order p=List.ofFn id) (computes : run p src dst=unrestricted (Length k) (windows (fun _ : Fin k => 0))) :
    25^k ≤ d := by simpa only [ConcentricSlotRank.zero_count] using native_lower _ p src dst reads computes

end D5.S3.Geometry.AngularReadouts.ConcentricSlotProgram
