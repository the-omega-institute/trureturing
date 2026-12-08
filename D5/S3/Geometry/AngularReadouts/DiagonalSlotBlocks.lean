/- GID: D5/S3/Geometry/AngularReadouts/DiagonalSlotBlocks
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/DiagonalSlotBlocks
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Guarded triples with one active diagonal weight contract exactly to their boundary paths, including arbitrary stretched windows. -/
import D5.S3.Geometry.AngularReadouts.DiagonalSlotPolynomial

namespace D5.S3.Geometry.AngularReadouts.DiagonalSlotBlocks
open IntervalTape FreeSlotPrefixSum DiagonalSlotTransfer DiagonalSlotWiring SlotVisibleFrame
set_option autoImplicit false
variable {m : ℕ} {R : Type*} [CommRing R]

def frame (i : Fin m) (k : Fin 3) : Fin (3*m) := ⟨3*i.val+k.val,by omega⟩
private def outer (i : Fin (m+1)) : Fin (3*m+1) := ⟨3*i.val,by omega⟩
def restrict (p : Path (3*m)) : Path m := p ∘ outer

def expand (c : Path m) (j : Fin (3*m+1)) : Color :=
  if j.val%3=0 then c ⟨j.val/3,by omega⟩
  else if h : j.val%3=1 then c ⟨j.val/3+1,by omega⟩
  else c ⟨j.val/3,by omega⟩+6

private theorem inverse (c : Path m) : restrict (expand c)=c := by
  funext i
  simp [restrict,outer,expand]

private def first (i : ℕ) : Window := ⟨3*i,3*i+2,2⟩
private def second (i : ℕ) : Window := ⟨3*i+1,3*i+3,0⟩

private theorem guard_list (P : Window → Prop) (m : ℕ) :
    (∀ w ∈ guards m, P w) ↔ ∀ i : Fin m, P (first i) ∧ P (second i) := by
  induction m generalizing P with
  | zero => simp [guards]
  | succ m ih =>
    simp only [guards,List.forall_mem_cons,List.forall_mem_map,ih,Fin.forall_fin_succ]
    have fst (i : Fin m) : move 3 (first i)=first i.succ := by
      simp [move,first,Fin.val_succ,Nat.mul_succ,Nat.add_comm,Nat.add_left_comm]
    have snd (i : Fin m) : move 3 (second i)=second i.succ := by
      simp [move,second,Fin.val_succ,Nat.mul_succ,Nat.add_comm,Nat.add_left_comm]
    simp only [fst,snd]
    change (_ ∧ _ ∧ _) ↔ (_ ∧ _) ∧ _
    tauto

private theorem local_guard (p : Path (3*m)) (i : Fin m) :
    endpoint p (first i) ∧ endpoint p (second i) ↔
      p (frame i 1).castSucc=restrict p i.succ ∧
      p (frame i 2).castSucc=restrict p i.castSucc+6 := by
  have one (j : ℕ) (h : j≤3*m) : cut (3*m) j=⟨j,by omega⟩ := Fin.ext (Nat.min_eq_left h)
  have right : 3*i.val+3 ≤ 3*m := by omega
  simp only [endpoint,first,second,Nat.max_eq_left (by omega : 3*i.val≤3*i.val+2),
    Nat.max_eq_left (by omega : 3*i.val+1≤3*i.val+3),one _ right,
    one _ (by omega : 3*i.val+2≤3*m),one _ (by omega : 3*i.val+1≤3*m),
    one _ (by omega : 3*i.val≤3*m)]
  have eq : ∀ a b u v : Color, 1+v-a=7 ∧ 1+b-u=1 ↔ u=b ∧ v=a+6 := by decide
  have endpt : (⟨3*i.val+3,by omega⟩ : Fin (3*m+1))=outer i.succ := Fin.ext (by simp [outer,Nat.mul_succ])
  rw [endpt]
  exact eq _ _ _ _

private theorem expand_inner (c : Path m) (i : Fin m) :
    expand c (frame i 1).castSucc=c i.succ ∧ expand c (frame i 2).castSucc=c i.castSucc+6 := by
  simp [expand,frame,Nat.mul_add_div (by decide : 0<3)]
  exact ⟨rfl,rfl⟩

private theorem guards_iff (p : Path (3*m)) :
    (∀ w ∈ guards m, endpoint p w) ↔ expand (restrict p)=p := by
  rw [guard_list]
  simp_rw [local_guard]
  constructor
  · intro h
    funext j
    by_cases zero : j.val%3=0
    · have eq : j=outer (⟨j.val/3,by omega⟩ : Fin (m+1)) := Fin.ext (by dsimp [outer]; omega)
      rw [eq]
      exact congrFun (inverse (restrict p)) _
    · let i : Fin m := ⟨j.val/3,by omega⟩
      have h1 := expand_inner (restrict p) i
      by_cases one : j.val%3=1
      · have eq : j=(frame i 1).castSucc := Fin.ext (by dsimp [frame,i]; omega)
        rw [eq,h1.1,(h i).1]
      · have eq : j=(frame i 2).castSucc := Fin.ext (by dsimp [frame,i]; omega)
        rw [eq,h1.2,(h i).2]
  · intro h i
    simpa only [h] using expand_inner (restrict p) i

private theorem stretched (p : Path (3*m)) (w : Window) :
    endpoint p (stretch w) ↔ endpoint (restrict p) w := by
  have cutoff (j : ℕ) : cut (3*m) (3*j)=outer (cut m j) := by
    apply Fin.ext
    change min (3*j) (3*m)=3*min j m
    omega
  simp only [endpoint,stretch,Nat.mul_max_mul_left,cutoff,restrict,Function.comp_apply]

private theorem admissible (p : Path (3*m)) (ws : List Window) :
    allowed p (compile m ws) ↔ expand (restrict p)=p ∧ allowed (restrict p) ws := by
  simp only [allowed,compile,List.forall_mem_append,List.forall_mem_map,guards_iff,stretched]
  tauto

private def framesEquiv (m : ℕ) : Fin m × Fin 3 ≃ Fin (3*m) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm ..))

theorem payload (c : Path m) (i : Fin m) :
    expand c (frame i 0).castSucc=c i.castSucc ∧ expand c (frame i 0).succ=c i.succ := by
  have left : (frame i 0).castSucc=outer i.castSucc := Fin.ext (by simp [frame,outer])
  have mid : (frame i 0).succ=(frame i 1).castSucc := Fin.ext (by simp [frame])
  rw [left,mid]
  exact ⟨congrFun (inverse c) _,(expand_inner c i).1⟩

theorem helpers (c : Path m) (i : Fin m) :
    expand c (frame i 1).castSucc=c i.succ ∧ expand c (frame i 1).succ=c i.castSucc+6 ∧
    expand c (frame i 2).castSucc=c i.castSucc+6 ∧ expand c (frame i 2).succ=c i.succ := by
  have next : (frame i 1).succ=(frame i 2).castSucc := Fin.ext (by simp [frame])
  have out : (frame i 2).succ=outer i.succ := Fin.ext (by simp [frame,outer,Nat.mul_succ])
  rw [next,out]
  exact ⟨(expand_inner c i).1,(expand_inner c i).2,(expand_inner c i).2,congrFun (inverse c) _⟩

theorem frame_product {S : Type*} [CommMonoid S] (f : Fin (3*m) → S) :
    ∏ j, f j = ∏ i : Fin m, ∏ k : Fin 3, f (frame i k) := by
  rw [← (framesEquiv m).prod_comp f,Fintype.prod_prod_type]
  have eq (i : Fin m) (k : Fin 3) : framesEquiv m (i,k)=frame i k :=
    Fin.ext (by simp [framesEquiv,frame,finProdFinEquiv,Nat.add_comm])
  simp only [eq]

private theorem weight (z : Fin (3*m) → R) (w : Fin m → R)
    (h : ∀ i, z (frame i 0)=w i ∧ z (frame i 1)=0 ∧ z (frame i 2)=0)
    (c : Path m) : pathWeight z (expand c)=49^m*pathWeight w c := by
  let f (j : Fin (3*m)) := kernel (z j) (expand c j.castSucc) (expand c j.succ)
  have per (i : Fin m) : (∏ k : Fin 3, f (frame i k))=49*kernel (w i) (c i.castSucc) (c i.succ) := by
    have flat (a b : Color) : kernel (0:R) a b=7 := by simp [kernel]
    simp only [Fin.prod_univ_three,f,(h i).1,(h i).2.1,(h i).2.2,flat,(payload c i).1,(payload c i).2]
    ring
  change ∏ j, f j=_
  rw [frame_product f]
  simp_rw [per]
  simp [Finset.prod_mul_distrib,pathWeight]

theorem sum_guarded {S : Type*} [AddCommMonoid S] (ws : List Window) (f : Path (3*m) → S) :
    (∑ p : Path (3*m), if allowed p (compile m ws) then f p else 0) =
      ∑ c : Path m, if allowed c ws then f (expand c) else 0 := by
  classical
  have off (p : Path (3*m)) (_ : p ∈ Finset.univ) (out : p ∉ Finset.univ.image expand) :
      (if allowed p (compile m ws) then f p else 0)=0 := by
    apply ite_eq_right
    intro ok
    exact out (Finset.mem_image.mpr ⟨restrict p,Finset.mem_univ _,((admissible p ws).mp ok).1⟩)
  have inj : Function.Injective (expand (m:=m)) := fun _ _ eq => by
    simpa only [inverse] using congrArg restrict eq
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image expand)) off,
    Finset.sum_image (fun _ _ _ _ eq => inj eq)]
  simp only [admissible,inverse,true_and]

theorem contract [Algebra ℚ R] (ws : List Window) (z : Fin (3*m) → R) (w : Fin m → R)
    (h : ∀ i, z (frame i 0)=w i ∧ z (frame i 1)=0 ∧ z (frame i 2)=0) :
    MvPolynomial.aeval z (DiagonalSlotPolynomial.marked (3*m) (compile m ws)) =
      49^m*∑ c : Path m, if allowed c ws then pathWeight w c else 0 := by
  classical
  rw [DiagonalSlotPolynomial.evaluate,sum_guarded,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [weight z w h]
  split <;> simp

end D5.S3.Geometry.AngularReadouts.DiagonalSlotBlocks
