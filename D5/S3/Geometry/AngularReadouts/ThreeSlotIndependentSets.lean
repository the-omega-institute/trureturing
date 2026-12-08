/- GID: D5/S3/Geometry/AngularReadouts/ThreeSlotIndependentSets
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ThreeSlotIndependentSets
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two Boolean color encodings with one common selected color realize weighted independent sets by ordinary directional edge substitutions. -/
import D5.S3.Geometry.AngularReadouts.ThreeSlotIndexedGraph
import D5.S3.Geometry.AngularReadouts.DiagonalSlotRooks

namespace D5.S3.Geometry.AngularReadouts.ThreeSlotIndependentSets
open ThreeSlotIndexedGraph ThreeSlotDirectionCopy
set_option autoImplicit false
variable {n : ℕ} {R : Type*} [CommRing R] [Algebra ℚ R]

abbrev Vertex (n : ℕ) := Fin 2 ⊕ (Fin n × Fin 3)
abbrev Port (es : DiagonalSlotRooks.Edges n) := Fin 1 ⊕ (Fin n × Fin 4) ⊕ es
def ends (es : DiagonalSlotRooks.Edges n) : Port es → Vertex n × Vertex n
  | .inl _ => (.inl 0,.inl 1)
  | .inr (.inl (i,j)) => ![(Sum.inl 0,Sum.inr (i,0)),(.inl 0,.inr (i,1)),
      (.inr (i,0),.inr (i,1)),(.inr (i,1),.inr (i,2))] j
  | .inr (.inr e) => (.inr (e.val.1,0),.inr (e.val.2,2))

def forward (es : DiagonalSlotRooks.Edges n) (w : Fin n → R) : Port es → R
  | .inl _ => algebraMap ℚ R (1/3)
  | .inr (.inl (i,j)) => ![w i,1,1,0] j
  | .inr (.inr _) => 1

def backward (es : DiagonalSlotRooks.Edges n) : Port es → R
  | .inl _ => 0
  | .inr _ => 1

private def cell (h : Fin 3) (b : Bool) : Fin 3 → Fin 3 :=
  if b then ![h+1,h+2,h+1] else ![h+2,h+1,h]

private def paint (p : Fin 3 × (Fin n → Bool)) : Vertex n → Fin 3 :=
  Sum.elim (![p.1,p.1+1]) (fun (i,j) => cell p.1 (p.2 i) j)

private def read (c : Vertex n → Fin 3) : Fin 3 × (Fin n → Bool) :=
  (c (.inl 0),fun i => decide (c (.inr (i,0))-c (.inl 0)=1))

private theorem read_paint (p : Fin 3 × (Fin n → Bool)) : read (paint p)=p := by
  apply Prod.ext
  · rfl
  funext i
  exact (show ∀ h : Fin 3, ∀ b : Bool, decide (cell h b 0-h=1)=b by decide) _ _

private def localWeight (w : R) (h : Fin 3) (p : Fin 3 → Fin 3) :=
  ternary w 1 h (p 0) * ternary 1 1 h (p 1) * ternary 1 1 (p 0) (p 1) * ternary 0 1 (p 1) (p 2)

private abbrev goodCell (h : Fin 3) (p : Fin 3 → Fin 3) :=
  p 0≠h ∧ p 1≠h ∧ p 0≠p 1 ∧ p 2-p 1=2

private theorem support (h : Fin 3) (p : Fin 3 → Fin 3) :
    goodCell h p ↔ p=cell h (decide (p 0-h=1)) :=
  (show ∀ z : Fin 3, ∀ q : Fin 3 → Fin 3, goodCell z q ↔ q=cell z (decide (q 0-z=1)) by decide) h p

omit [Algebra ℚ R] in
private theorem local_off (w : R) (h : Fin 3) (p : Fin 3 → Fin 3) (bad : ¬goodCell h p) :
    localWeight w h p=0 := by
  by_cases a : p 0=h
  · simp [localWeight,ternary,a]
  by_cases b : p 1=h
  · simp [localWeight,ternary,b]
  by_cases c : p 0=p 1
  · simp [localWeight,ternary,c]
  have d : p 2-p 1≠2 := fun e => bad ⟨a,b,c,e⟩
  have z : ternary (0:R) 1 (p 1) (p 2)=0 := by simp [ternary,d]
  simp [localWeight,z]

omit [Algebra ℚ R] in
private theorem local_on (w : R) (h : Fin 3) (b : Bool) :
    localWeight w h (cell h b)=if b then w else 1 := by
  fin_cases h <;> cases b <;> simp [localWeight,cell,ternary,show (-1:Fin 3)=2 by decide,show (-2:Fin 3)=1 by decide]

omit [Algebra ℚ R] in
private theorem conflict (h : Fin 3) (b c : Bool) :
    ternary (1:R) 1 (cell h b 0) (cell h c 2) = if b=true ∧ c=true then 0 else 1 := by
  fin_cases h <;> cases b <;> cases c <;> simp [cell,ternary,show (-1:Fin 3)=2 by decide,show (-2:Fin 3)=1 by decide]

private def score (es : DiagonalSlotRooks.Edges n) (w : Fin n → R) (c : Vertex n → Fin 3) :=
  ternary (algebraMap ℚ R (1/3)) 0 (c (.inl 0)) (c (.inl 1)) *
    (∏ i : Fin n, localWeight (w i) (c (.inl 0)) (fun j => c (.inr (i,j)))) *
    ∏ e : es, ternary 1 1 (c (.inr (e.val.1,0))) (c (.inr (e.val.2,2)))

private theorem vertex_product (es : DiagonalSlotRooks.Edges n) (w : Fin n → R) (c : Vertex n → Fin 3) :
    (∏ e : Port es, ternary (forward es w e) (backward es e) (c (ends es e).1) (c (ends es e).2))=score es w c := by
  simp only [Fintype.prod_sum_type,Fintype.prod_prod_type,Fin.prod_univ_one]
  unfold score
  rw [mul_assoc]
  congr 2
  apply Finset.prod_congr rfl
  intro i _
  simp only [Fin.prod_univ_succ]
  simp [forward,backward,ends,localWeight,mul_assoc]

private theorem on_assignment (es : DiagonalSlotRooks.Edges n) (w : Fin n → R)
    (h : Fin 3) (a : Fin n → Bool) (ok : DiagonalSlotRooks.independent es a) :
    score es w (paint (h,a))=algebraMap ℚ R (1/3)*(∏ i, if a i then w i else 1) := by
  have root : ternary (algebraMap ℚ R (1/3)) 0 h (h+1)=algebraMap ℚ R (1/3) := by simp [ternary]
  have pass (e : es) : (a e.val.1=true ∧ a e.val.2=true) → False := ok e.val e.property
  simp only [score,paint,Sum.elim_inl,Sum.elim_inr,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_fin_one,root,local_on,conflict,ite_eq_right (pass _),Finset.prod_const_one,mul_one]

theorem reduction (es : DiagonalSlotRooks.Edges n) (w : Fin n → R) :
    value (ends es) (forward es w) (backward es) =
      ∑ a : {a : Fin n → Bool // DiagonalSlotRooks.independent es a}, ∏ i, if a.val i then w i else 1 := by
  classical
  let ok := Finset.univ.filter (DiagonalSlotRooks.independent es)
  let choices := (Finset.univ : Finset (Fin 3)) ×ˢ ok
  have inj : Function.Injective (@paint n) := fun _ _ eq => by simpa only [read_paint] using congrArg read eq
  have off (c : Vertex n → Fin 3) (_ : c∈Finset.univ) (out : c∉choices.image paint) : score es w c=0 := by
    let h := c (.inl 0)
    let p (i : Fin n) (j : Fin 3) := c (.inr (i,j))
    by_cases root : c (.inl 1)-h=1
    · by_cases cells : ∀ i, goodCell h (p i)
      · let a := (read c).2
        have repr : paint (h,a)=c := by
          funext v
          rcases v with k|⟨i,j⟩
          · fin_cases k
            · rfl
            · exact (eq_add_of_sub_eq' root).symm
          · exact congrFun ((support _ _).mp (cells i)).symm j
        have fail : ¬ DiagonalSlotRooks.independent es a := fun he =>
          out (Finset.mem_image.mpr ⟨(h,a),by simp [choices,ok,he],repr⟩)
        obtain ⟨e,he,bad⟩ : ∃ e ∈ es, a e.1=true ∧ a e.2=true := by simpa [DiagonalSlotRooks.independent] using fail
        rw [← repr]
        have z : ∏ e : es, ternary (1:R) 1 (paint (h,a) (.inr (e.val.1,0))) (paint (h,a) (.inr (e.val.2,2)))=0 :=
          Finset.prod_eq_zero (Finset.mem_univ (⟨e,he⟩ : es)) (by simp [paint,conflict,bad])
        rw [score,z,mul_zero]
      · obtain ⟨i,hi⟩ := not_forall.mp cells
        have z := Finset.prod_eq_zero (f:=fun j => localWeight (w j) h (p j)) (Finset.mem_univ i) (local_off _ _ _ hi)
        unfold score
        change _ * (∏ j, localWeight (w j) h (p j)) * _=0
        rw [z,mul_zero,zero_mul]
    · have z : ternary (algebraMap ℚ R (1/3)) 0 h (c (.inl 1))=0 := by simp [ternary,root]
      unfold score
      change ternary _ _ h _ * _ * _=0
      rw [z,zero_mul,zero_mul]
  unfold value
  simp only [vertex_product]
  rw [← Finset.sum_subset (choices.image paint).subset_univ off,Finset.sum_image inj.injOn]
  unfold choices
  rw [Finset.sum_product]
  have fiber (h : Fin 3) : (∑ a ∈ ok, score es w (paint (h,a))) =
      algebraMap ℚ R (1/3) * ∑ a : {a : Fin n → Bool // DiagonalSlotRooks.independent es a}, ∏ i, if a.val i then w i else 1 := by
    rw [Finset.sum_subtype (p:=DiagonalSlotRooks.independent es) ok (fun _ => by simp [ok]) (fun a => score es w (paint (h,a))),Finset.mul_sum]
    exact Finset.sum_congr rfl (fun a _ => on_assignment es w h a.val a.property)
  simp only [fiber,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc]
  have thirds : (3:R)*algebraMap ℚ R (1/3)=1 := by
    simpa only [map_mul,map_ofNat,map_one] using congrArg (algebraMap ℚ R) (show (3:ℚ)*(1/3)=1 by norm_num)
  simp only [Nat.cast_ofNat,thirds,one_mul]

end D5.S3.Geometry.AngularReadouts.ThreeSlotIndependentSets
