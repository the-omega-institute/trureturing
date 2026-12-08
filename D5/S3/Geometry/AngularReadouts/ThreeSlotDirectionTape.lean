/- GID: D5/S3/Geometry/AngularReadouts/ThreeSlotDirectionTape
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ThreeSlotDirectionTape
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Replacing each step of a named timeline by an eight-step private endpoint copy compiles ternary directional weights into three-slot visible records. -/
import D5.S3.Geometry.AngularReadouts.ThreeSlotDirectionCopy

namespace D5.S3.Geometry.AngularReadouts.ThreeSlotDirectionTape
open ThreeSlotDirectionCopy ThreeSlotDirections DiagonalSlotWiring FreeSlotPolynomial MvPolynomial
set_option autoImplicit false
variable {m : ℕ} {V : Type*} {R : Type*} [CommRing R] [Algebra ℚ R]

abbrev Sites (V : Type*) (m : ℕ) := V ⊕ (Fin m × Fin 3)

private def labels (s : Fin (m+1) → V) (i : Fin m) : Site → Sites V m :=
  ![Sum.inl (s i.castSucc),Sum.inl (s i.succ),Sum.inr (i,0),Sum.inr (i,1),Sum.inr (i,2)]

def names (s : Fin (m+1) → V) (j : Fin (8*m+1)) : Sites V m :=
  if h : j.val/8<m then labels s ⟨j.val/8,h⟩ (itinerary ⟨j.val%8,by omega⟩) else .inl (s (Fin.last m))

def marks (x y : Fin m → R) (j : Fin (8*m)) :=
  let i : Fin m := ⟨j.val/8,by omega⟩
  mode (x i) (y i) ⟨j.val%8,by omega⟩

private def atStep (i : Fin m) (k : Fin 8) : Fin (8*m) := ⟨8*i.val+k.val,by omega⟩

private theorem at_cut (s : Fin (m+1) → V) (i : Fin m) (k : Fin 8) :
    names s (atStep i k).castSucc=labels s i (itinerary k.castSucc) := by
  have quo : (8*i.val+k.val)/8=i.val := by omega
  have rem : (8*i.val+k.val)%8=k.val := by omega
  simp [names,atStep,quo,rem,i.isLt]
  rfl

private theorem outer (s : Fin (m+1) → V) (a : Fin (m+1)) :
    names s ⟨8*a.val,by omega⟩=Sum.inl (s a) := by
  by_cases h : a.val<m
  · simp [names,h,labels,itinerary]
  · have endpt : a=Fin.last m := Fin.ext (by simp; omega)
    simp [names,endpt]

private theorem at_next (s : Fin (m+1) → V) (i : Fin m) (k : Fin 8) :
    names s (atStep i k).succ=labels s i (itinerary k.succ) := by
  by_cases last : k.val=7
  · have eq : (atStep i k).succ=⟨8*i.succ.val,by omega⟩ := Fin.ext (by simp [atStep]; omega)
    have endpt : k.succ=(8 : Fin 9) := Fin.ext (by simp [last])
    rw [eq,outer,endpt]; rfl
  · let j : Fin 8 := ⟨k.val+1,by omega⟩
    have eq : (atStep i k).succ=(atStep i j).castSucc := Fin.ext (by simp [atStep,j,Nat.add_assoc])
    rw [eq,at_cut]; rfl

/-- Steps one and five of each endpoint copy traverse the same private edge in opposite directions. -/
theorem opposing (s : Fin (m+1) → V) (i : Fin m) :
    ∃ j l : Fin (8*m), names s j.castSucc=names s l.succ ∧ names s j.succ=names s l.castSucc := by
  refine ⟨atStep i 1,atStep i 5,?_,?_⟩ <;> rw [at_cut,at_next] <;> rfl

def anchor (a : V → Fin (m+1)) : Sites V m → Fin (8*m+1)
  | .inl v => ⟨8*(a v).val,by have := (a v).isLt; omega⟩
  | .inr (i,k) => (atStep i (![1,2,3] k)).castSucc

theorem representative (s : Fin (m+1) → V) (a : V → Fin (m+1)) (rep : ∀ v, s (a v)=v) :
    ∀ v, names s (anchor a v)=v := by
  rintro (v|⟨i,k⟩)
  · exact (outer s _).trans (congrArg Sum.inl (rep v))
  · unfold anchor; rw [at_cut]; fin_cases k <;> rfl

def checks (s : Fin (m+1) → V) (a : V → Fin (m+1)) :=
  SlotVisibleFrame.compile (8*m) (ties (names s) (anchor a))

theorem resources (s : Fin (m+1) → V) (a : V → Fin (m+1)) :
    3*(8*m)=24*m ∧ (checks s a).length=24*m+1 := by
  constructor
  · omega
  · rw [checks,SlotVisibleFrame.window_count,tie_count]; omega

private def color (c : V → Fin 9) (p : Fin m → Private) : Sites V m → Fin 9 :=
  Sum.elim c (fun ⟨i,k⟩ => ![(p i).1,(p i).2.1,(p i).2.2] k)

private def splitColors : (Sites V m → Fin 9) ≃ (V → Fin 9) × (Fin m → Private) where
  toFun c := (c ∘ Sum.inl,fun i => (c (.inr (i,0)),c (.inr (i,1)),c (.inr (i,2))))
  invFun p := color p.1 p.2
  left_inv c := by funext v; rcases v with _|⟨i,k⟩; rfl; fin_cases k <;> rfl
  right_inv p := by rfl

omit [Algebra ℚ R] in
private theorem along (s : Fin (m+1) → V) (x y : Fin m → R) (c : V → Fin 9) (p : Fin m → Private) :
    (∏ j : Fin (8*m), kernel (marks x y j) (color c p (names s j.castSucc)) (color c p (names s j.succ))) =
      ∏ i : Fin m, term (x i) (y i) (c (s i.castSucc)) (c (s i.succ)) (p i) := by
  let blocks : Fin m × Fin 8 ≃ Fin (8*m) := finProdFinEquiv.trans (finCongr (Nat.mul_comm ..))
  let f (j : Fin (8*m)) := kernel (marks x y j) (color c p (names s j.castSucc)) (color c p (names s j.succ))
  have at_ix (i : Fin m) (k : Fin 8) : blocks (i,k)=atStep i k :=
    Fin.ext (by simp [blocks,atStep,finProdFinEquiv,Nat.add_comm])
  have at_mode (i : Fin m) (k : Fin 8) : marks x y (atStep i k)=mode (x i) (y i) k := by
    simp [marks,atStep,Nat.mul_add_div,Nat.div_eq_of_lt k.isLt,Nat.mod_eq_of_lt k.isLt]
  change ∏ j, f j=_
  rw [← blocks.prod_comp f,Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro i _
  simp only [at_ix,f,at_mode,at_cut,at_next]
  exact walk_term (x i) (y i) (color c p ∘ labels s i)

theorem evaluation [Fintype V] [DecidableEq V] (s : Fin (m+1) → V) (a : V → Fin (m+1))
    (rep : ∀ v, s (a v)=v) (x y : Fin m → R) :
    aeval (ThreeSlotWeights.atFrame (weights (marks x y))) (unrestricted (3*(8*m)) (checks s a)) =
      18^m * ∑ c : V → Fin 9, if c (s 0)=1 then ∏ i : Fin m,
        ternary (x i) (y i) (VisibleGateResidue.residue3 (c (s i.castSucc)))
          (VisibleGateResidue.residue3 (c (s i.succ))) else 0 := by
  classical
  rw [checks,graph _ _ (representative s a rep)]
  have start : names s 0=Sum.inl (s 0) := outer s 0
  rw [start,← splitColors.symm.sum_comp,Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  change (∑ p : Fin m → Private, if c (s 0)=1 then _ else 0)=_
  by_cases root : c (s 0)=1
  · simp only [root,ite_true]
    change (∑ p : Fin m → Private, ∏ j : Fin (8*m), kernel (marks x y j)
      (color c p (names s j.castSucc)) (color c p (names s j.succ)))=_
    simp only [along,edge_product,Fintype.card_fin]
  · simp [root]

private def digits : (V → Fin 9) ≃ (V → Fin 3) × (V → Fin 3) :=
  (Equiv.piCongrRight (fun _ => (finProdFinEquiv (m:=3) (n:=3)).symm)).trans
    (Equiv.arrowProdEquivProdArrow _ _ _)

omit [Algebra ℚ R] in
theorem rooted_sum [Fintype V] [DecidableEq V] (root : V) (W : (V → Fin 3) → R) :
    (∑ c : V → Fin 9, if c root=1 then W (VisibleGateResidue.residue3 ∘ c) else 0) =
      3^(Fintype.card V-1) * ∑ c : V → Fin 3, if c root=1 then W c else 0 := by
  classical
  let high := Equiv.funSplitAt root (Fin 3)
  have low : ∀ a b : Fin 3, VisibleGateResidue.residue3 (finProdFinEquiv (a,b))=b := by decide
  have pin : ∀ a b : Fin 3, finProdFinEquiv (a,b)=1 ↔ a=0 ∧ b=1 := by decide
  rw [← digits.symm.sum_comp,Fintype.sum_prod_type,Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  change (∑ h : V → Fin 3, if finProdFinEquiv (h root,c root)=1 then
    W (fun v => VisibleGateResidue.residue3 (finProdFinEquiv (h v,c v))) else 0)=_
  simp only [pin,low]
  by_cases atRoot : c root=1
  · simp only [atRoot,and_true,ite_true]
    rw [← high.symm.sum_comp,Fintype.sum_prod_type]
    have first (k : Fin 3) (h : {v : V // v≠root} → Fin 3) : high.symm (k,h) root=k := by
      simp [high,Equiv.funSplitAt_symm_apply]
    simp [first,Fintype.card_subtype_compl,nsmul_eq_mul]
  · simp [atRoot]

theorem ternary_evaluation [Fintype V] [DecidableEq V] (s : Fin (m+1) → V) (a : V → Fin (m+1))
    (rep : ∀ v, s (a v)=v) (x y : Fin m → R) :
    aeval (ThreeSlotWeights.atFrame (weights (marks x y))) (unrestricted (3*(8*m)) (checks s a)) =
      (18^m * 3^(Fintype.card V-1)) * ∑ c : V → Fin 3, if c (s 0)=1 then
        ∏ i : Fin m, ternary (x i) (y i) (c (s i.castSucc)) (c (s i.succ)) else 0 := by
  rw [evaluation _ _ rep, mul_assoc]
  exact congrArg _ (rooted_sum (s 0) (fun c => ∏ i : Fin m,
    ternary (x i) (y i) (c (s i.castSucc)) (c (s i.succ))))

/-- The private copies restore both cyclic orientations of the triangle. -/
theorem triangle_value (x y : Fin 3 → R) :
    aeval (ThreeSlotWeights.atFrame (weights (marks x y))) (unrestricted 72 (checks triangle triangleAnchor)) =
      52488 * ((∏ i, x i)+(∏ i, y i)) := by
  classical
  rw [ternary_evaluation _ _ (by decide)]
  let plus : Fin 3 → Fin 3 := ![1,2,0]
  let minus : Fin 3 → Fin 3 := ![1,0,2]
  have zero (c : Fin 3 → Fin 3) : c 0=1 → c≠plus → c≠minus →
      ∃ i : Fin 3, c (triangle i.succ)=c (triangle i.castSucc) :=
    (show ∀ c : Fin 3 → Fin 3, c 0=1 → c≠![1,2,0] → c≠![1,0,2] →
      ∃ i : Fin 3, c (triangle i.succ)=c (triangle i.castSucc) by decide) c
  have per (c : Fin 3 → Fin 3) :
      (if c (triangle 0)=1 then ∏ i : Fin 3, ternary (x i) (y i) (c (triangle i.castSucc)) (c (triangle i.succ)) else 0)=
      (if c=plus then ∏ i, x i else 0)+(if c=minus then ∏ i, y i else 0) := by
    have distinct : plus≠minus := by decide
    by_cases a : c=plus
    · subst c
      have f : ∀ i : Fin 3, plus (triangle i.succ)-plus (triangle i.castSucc)=1 := by decide
      simp [distinct,ternary,f,show plus (triangle 0)=1 by rfl]
    · by_cases b : c=minus
      · subst c
        have f : ∀ i : Fin 3, minus (triangle i.succ)-minus (triangle i.castSucc)=2 := by decide
        simp [a,ternary,f,show minus (triangle 0)=1 by rfl]
      · simp only [a,b,ite_false,add_zero]
        split
        · rename_i root
          obtain ⟨i,h⟩ := zero c root a b
          exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [ternary,h])
        · rfl
  simp only [per,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,Fintype.card_fin]
  norm_num

end D5.S3.Geometry.AngularReadouts.ThreeSlotDirectionTape
