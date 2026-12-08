/- GID: D5/S3/Geometry/AngularReadouts/TwoSlotGuardedPaths
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/TwoSlotGuardedPaths
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Every two-slot guarded polynomial is a sum of nine-state paths, and palettes with at most one possible difference have a closed product formula. -/
import D5.S3.Geometry.AngularReadouts.TwoSlotOrbit
import D5.S3.Geometry.AngularReadouts.DiagonalSlotBlocks

namespace D5.S3.Geometry.AngularReadouts.TwoSlotGuardedPaths
open IntervalTape IntervalSlotReader FreeSlotPrefixSum FreeSlotPolynomial TwoSlotOrbit MvPolynomial
open SlotVisibleFrame DiagonalSlotWiring DiagonalSlotBlocks
set_option autoImplicit false
variable {m n : ℕ} {R : Type*} [CommRing R] [Algebra ℚ R]

abbrev active (a b : Name) (d : Fin 9) := admits a d ∨ admits b d
abbrev possible (a b : Name) (d : Fin 9) := active a b d ∧ active a b (6-d)

def linear (a b : Name) (U : Fin n × Bool → R) (j : Fin n) (d : Fin 9) :=
  (if admits a d then U (j,false) else 0)+(if admits b d then U (j,true) else 0)

def factor (a b : Name) (U : Fin (3*m) × Bool → R) (i : Fin m) (d : Fin 9) :=
  linear a b U (frame i 0) d * linear a b U (frame i 1) (6-d) * linear a b U (frame i 2) (6-d)

theorem paths (a b : Name) (U : Fin (3*m) × Bool → R) (ws : List Window) :
    aeval (labels a b U) (unrestricted (3*m) (compile m ws)) =
      ∑ p : Path m, if allowed p ws then ∏ i, factor a b U i (p i.succ-p i.castSucc) else 0 := by
  rw [FreeSlotPrefixSum.polynomial,map_sum]
  let val := fun (p : Path (3*m)) (j : Fin (3*m)) => linear a b U j (p j.succ-p j.castSucc)
  have atStep (p : Path (3*m)) (j : Fin (3*m)) :
      aeval (labels a b U) (stepWeight (fun i g => X (R:=ℚ) (i,name (slot g))) p j) = val p j := by
    rw [← show stepWeight (fun i g => labels a b U (i,name (slot g))) p j = val p j from step ..]
    simp [stepWeight,map_sum,apply_ite]
  trans ∑ p : Path (3*m), if allowed p (compile m ws) then ∏ j, val p j else 0
  · apply Finset.sum_congr rfl
    intro p _
    unfold allowed score
    split_ifs <;> simp [map_prod,atStep]
  rw [sum_guarded]
  apply Finset.sum_congr rfl
  intro p _
  split
  · rw [frame_product (val (expand p))]
    apply Finset.prod_congr rfl
    intro i _
    have symm (j : Fin (3*m)) (d : Fin 9) : linear a b U j (-d)=linear a b U j d := by
      have neg : ∀ s : Name, ∀ x : Fin 9, admits s (-x) ↔ admits s x := by decide
      simp only [linear,neg]
    have hp := payload p i
    have hh := helpers p i
    simp only [Fin.prod_univ_three,val,hp.1,hp.2,hh.1,hh.2.1,hh.2.2.1,hh.2.2.2,factor]
    rw [show p i.castSucc+6-p i.succ=6-(p i.succ-p i.castSucc) by abel,
      show p i.succ-(p i.castSucc+6)= -(6-(p i.succ-p i.castSucc)) by abel,symm,mul_assoc]
  · rfl

omit [Algebra ℚ R] in
theorem absent (a b : Name) (U : Fin (3*m) × Bool → R) (i : Fin m) (d : Fin 9)
    (bad : ¬possible a b d) : factor a b U i d=0 := by
  have zero (j : Fin (3*m)) (x : Fin 9) (off : ¬active a b x) : linear a b U j x=0 := by
    simp [linear,not_or.mp off |>.1,not_or.mp off |>.2]
  by_cases h : active a b d
  · simp [factor,zero _ _ (fun hk => bad ⟨h,hk⟩)]
  · simp [factor,zero _ _ h]

def constantStep (m : ℕ) (d : Fin 9) : Path m := fun i => 1+i.val • d

theorem increments (d : Fin 9) (i : Fin m) : constantStep m d i.succ-constantStep m d i.castSucc=d := by
  simp [constantStep,add_nsmul]

private theorem unique (d : Fin 9) (p : Path m) (root : p 0=1)
    (h : ∀ i : Fin m, p i.succ-p i.castSucc=d) : p=constantStep m d := by
  funext j
  induction j using Fin.induction with
  | zero => simpa [constantStep] using root
  | succ i ih =>
    have eq := (h i).trans (increments d i).symm
    rw [ih] at eq
    exact (sub_left_inj).mp eq

theorem deterministic (a b : Name) (d : Fin 9) (single : ∀ e, possible a b e → e=d)
    (U : Fin (3*m) × Bool → R) (ws : List Window) :
    aeval (labels a b U) (unrestricted (3*m) (compile m ws)) =
      if allowed (constantStep m d) ws then ∏ i, factor a b U i d else 0 := by
  classical
  rw [paths,Finset.sum_eq_single (constantStep m d)]
  · simp only [increments]
  · intro p _ ne
    split
    · rename_i ok
      obtain ⟨i,off⟩ : ∃ i : Fin m, ¬possible a b (p i.succ-p i.castSucc) := by
        by_contra! all
        exact ne (unique d p ok.1 (fun i => single _ (all i)))
      exact Finset.prod_eq_zero (Finset.mem_univ i) (absent _ _ _ _ _ off)
    · rfl
  · simp

theorem empty (a b : Name) (h : ∀ d, ¬possible a b d) (U : Fin (3*m) × Bool → R)
    (ws : List Window) (pos : 0<m) : aeval (labels a b U) (unrestricted (3*m) (compile m ws))=0 := by
  rw [deterministic a b 0 (fun e he => False.elim (h e he))]
  split
  · exact Finset.prod_eq_zero (Finset.mem_univ (⟨0,pos⟩ : Fin m)) (absent _ _ _ _ _ (h _))
  · rfl

theorem singleton (a b : Name) (single : ∀ e, possible a b e → e=3)
    (U : Fin (3*m) × Bool → R) (ws : List Window) :
    aeval (labels a b U) (unrestricted (3*m) (compile m ws)) =
      if allowed (constantStep m 3) ws then ∏ j, linear a b U j 3 else 0 := by
  rw [deterministic a b 3 single,frame_product (fun j => linear a b U j 3)]
  simp only [Fin.prod_univ_three,factor,show (6-3 : Fin 9)=3 by decide,mul_assoc]

end D5.S3.Geometry.AngularReadouts.TwoSlotGuardedPaths
