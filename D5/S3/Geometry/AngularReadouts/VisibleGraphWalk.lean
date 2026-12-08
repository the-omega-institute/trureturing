/- GID: D5/S3/Geometry/AngularReadouts/VisibleGraphWalk
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/VisibleGraphWalk
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A reciprocal closed walk with one fixed block per vertex and per edge implements the uniform connected three-color extension. -/
import D5.S3.Geometry.AngularReadouts.VisibleColorConnector
import D5.S3.Geometry.AngularReadouts.VisibleWalkThreeColor

namespace D5.S3.Geometry.AngularReadouts.VisibleGraphWalk
open VisibleColorConnector RawGateColorCount VisibleGateResidue VisibleWalkThreeColor RawThreeColorPalette
set_option autoImplicit false
variable {n : ℕ}
abbrev Edges (n : ℕ) := List (Fin n × Fin n)
abbrev Tag (n : ℕ) := Unit ⊕ Fin n ⊕ (Fin n × Fin n)

def tags (es : Edges n) : List (Tag n) :=
  [.inl ()] ++ (List.finRange n).map (fun v => .inr (.inl v)) ++ es.map (fun e => .inr (.inr e))

theorem size (es : Edges n) : (tags es).length=1+n+es.length := by simp [tags]; omega
private def vpattern : Fin 12 → Fin 5 := ![0,3,1,2,3,0,4,2,1,3,2,4]
private def epattern : Fin 12 → Fin 4 := ![0,2,1,3,1,2,0,2,1,3,1,2]
private def dpattern : Fin 12 → Fin 2 := ![0,1,0,1,0,1,0,1,0,1,0,1]
private def vlabels (v : Fin n) : Fin 5 → VisibleColorConnector.Vertex n :=
  ![hub,original v,internal v 0,internal v 1,internal v 2]
private def elabels (e : Fin n × Fin n) : Fin 4 → VisibleColorConnector.Vertex n :=
  ![hub,original e.1,internal e.1 1,original e.2]

def block : Tag n → Fin 12 → VisibleColorConnector.Vertex n
  | .inl _,i => ![hub,dummy] (dpattern i)
  | .inr (.inl v),i => vlabels v (vpattern i)
  | .inr (.inr e),i => elabels e (epattern i)

abbrev period (es : Edges n) := 12*(tags es).length
theorem pos (es : Edges n) : 0<period es := by unfold period; rw [size]; omega
def tour (es : Edges n) (j : Fin (period es)) :=
  block ((tags es).get ⟨j.val/12,by have := j.isLt; change _<12*(tags es).length at this; omega⟩) ⟨j.val%12,by omega⟩

private def point (es : Edges n) (b : Fin (tags es).length) (i : Fin 12) : Fin (period es) :=
  ⟨12*b.val+i.val,by have := b.isLt; have := i.isLt; unfold period; omega⟩

private theorem at_point (es : Edges n) (b : Fin (tags es).length) (i : Fin 12) :
    visit (pos es) (tour es) (12*b.val+i.val) = block ((tags es).get b) i := by
  have hi := (point es b i).isLt
  change 12*b.val+i.val<period es at hi
  simp [visit,Nat.mod_eq_of_lt hi,tour,Nat.mul_add_div,Nat.div_eq_of_lt i.isLt,Nat.mod_eq_of_lt i.isLt]

private theorem block_zero (t : Tag n) : block t 0=hub := by rcases t with _|v|e <;> rfl

theorem home (es : Edges n) (b : ℕ) : visit (pos es) (tour es) (12*b)=hub := by
  unfold visit tour
  have h : (12*b % period es)%12=0 := by simp [period,Nat.mul_mod_mul_left]
  exact (congrArg (block _) (Fin.ext h)).trans (block_zero _)

private theorem step (es : Edges n) (b : Fin (tags es).length) (i : Fin 12) :
    visit (pos es) (tour es) ((point es b i).val+1)=block ((tags es).get b) (i+1) := by
  by_cases endpt : i.val=11
  · have z : i+1=0 := Fin.ext (by change (i.val+1)%12=0; rw [endpt])
    rw [z,block_zero,show (point es b i).val+1=12*(b.val+1) by dsimp [point]; omega,home]
  · have next : (i+1).val=i.val+1 := by change (i.val+1)%12=i.val+1; exact Nat.mod_eq_of_lt (by omega)
    rw [show (point es b i).val+1=12*b.val+(i+1).val by dsimp [point]; omega,at_point]

private theorem each (es : Edges n) (P : VisibleColorConnector.Vertex n → VisibleColorConnector.Vertex n → Prop) :
    (∀ j : Fin (period es), P (visit (pos es) (tour es) j.val) (visit (pos es) (tour es) (j.val+1))) ↔
      ∀ t ∈ tags es, ∀ i : Fin 12, P (block t i) (block t (i+1)) := by
  constructor
  · intro h t ht i
    obtain ⟨b,rfl⟩ := List.mem_iff_get.mp ht
    have hh := h (point es b i)
    rw [step] at hh
    simpa only [point,at_point] using hh
  · intro h j
    let b : Fin (tags es).length := ⟨j.val/12,by have := j.isLt; change _<12*_ at this; omega⟩
    let i : Fin 12 := ⟨j.val%12,by omega⟩
    have eq : j=point es b i := Fin.ext (by dsimp [point,b,i]; omega)
    rw [eq,step]
    exact (at_point es b i) ▸ h _ (List.get_mem ..) i

private def reverse (t : Tag n) : Fin 12 → Fin 12 :=
  match t with
  | .inl _ => fun i => i+1
  | .inr (.inl _) => ![4,8,7,9,0,11,10,2,1,3,6,5]
  | .inr (.inr _) => ![5,4,3,2,1,0,5,4,3,2,1,0]

private theorem backwards (t : Tag n) (i : Fin 12) :
    block t (reverse t i)=block t (i+1) ∧ block t (reverse t i+1)=block t i := by
  rcases t with _|v|e <;> fin_cases i <;> exact ⟨rfl,rfl⟩

theorem reciprocal (es : Edges n) : Reciprocal (pos es) (tour es) := by
  apply (each es (fun u v => ∃ j : Fin (period es), visit (pos es) (tour es) j.val=v ∧
      visit (pos es) (tour es) (j.val+1)=u)).mpr
  intro t ht i
  obtain ⟨b,rfl⟩ := List.mem_iff_get.mp ht
  refine ⟨point es b (reverse ((tags es).get b) i),?_,?_⟩
  · exact (at_point ..).trans (backwards _ i).1
  · exact (step ..).trans (backwards _ i).2

def Local (t : Tag n) (c : VisibleColorConnector.Vertex n → VisibleColorConnector.Color) :=
  ∀ i : Fin 12, c (block t i) ≠ c (block t (i+1))

private theorem dummy_ok (c : VisibleColorConnector.Vertex n → VisibleColorConnector.Color) :
    Local (.inl ()) c ↔ c dummy≠c hub := by
  have h : ∀ a : Fin 2 → Fin 3, (∀ i, a (dpattern i)≠a (dpattern (i+1))) ↔ a 1≠a 0 := by decide
  exact h (c ∘ ![hub,dummy])

private theorem vertex_ok (v : Fin n) (c : VisibleColorConnector.Vertex n → VisibleColorConnector.Color) :
    Local (.inr (.inl v)) c ↔ allows (c hub) (c (original v)) (fun i => c (internal v i)) := by
  have h : ∀ a : Fin 5 → Fin 3, (∀ i, a (vpattern i)≠a (vpattern (i+1))) ↔
      allows (a 0) (a 1) ![a 2,a 3,a 4] := by decide +kernel
  have eq : ![c (internal v 0),c (internal v 1),c (internal v 2)] = fun i => c (internal v i) := by
    funext i; fin_cases i <;> rfl
  rw [← eq]
  exact h (c ∘ vlabels v)

private theorem edge_ok (e : Fin n × Fin n) (c : VisibleColorConnector.Vertex n → VisibleColorConnector.Color) :
    Local (.inr (.inr e)) c ↔ c hub≠c (internal e.1 1) ∧ c (original e.1)≠c (internal e.1 1) ∧
      c (original e.1) ≠ c (original e.2) := by
  have h : ∀ a : Fin 4 → Fin 3, (∀ i, a (epattern i)≠a (epattern (i+1))) ↔
      a 0≠a 2 ∧ a 1≠a 2 ∧ a 1≠a 3 := by decide
  exact h (c ∘ elabels e)

theorem ternary_iff (es : Edges n) (c : VisibleColorConnector.Vertex n → Fin 3) :
    (c (visit (pos es) (tour es) 0)=1 ∧ ∀ i : Fin (period es),
      c (visit (pos es) (tour es) i.val)≠c (visit (pos es) (tour es) (i.val+1))) ↔ valid es c := by
  rw [show visit (pos es) (tour es) 0=hub from home es 0,each es (fun u v => c u≠c v)]
  change (c hub=1 ∧ ∀ t ∈ tags es, Local t c) ↔ _
  simp only [tags,List.forall_mem_append,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
    and_true,List.forall_mem_map,List.mem_finRange,true_implies,dummy_ok,vertex_ok,edge_ok,valid]
  constructor
  · rintro ⟨root,⟨h,g⟩,old⟩
    exact ⟨root,root ▸ h,fun e he => (old e he).2.2,fun v => root ▸ g v⟩
  · rintro ⟨root,h,old,g⟩
    rw [root]
    exact ⟨rfl,⟨h,g⟩,fun e he => ⟨(g e.1).1,(g e.1).2.2.2.1,old e he⟩⟩

theorem onto (es : Edges n) : Function.Surjective (tour es) := by
  have reach (t : Tag n) (ht : t∈tags es) (i : Fin 12) : ∃ j, tour es j=block t i := by
    obtain ⟨b,rfl⟩ := List.mem_iff_get.mp ht
    refine ⟨point es b i,?_⟩
    have h := at_point es b i
    have bound : 12*b.val+i.val<period es := (point es b i).isLt
    simpa only [point,visit,Nat.mod_eq_of_lt bound] using h
  intro v
  have d : Sum.inl () ∈ tags es := by simp [tags]
  cases v with
  | inl b =>
    cases b with
    | false => exact reach _ d 0
    | true => exact reach _ d 1
  | inr p =>
    obtain ⟨v,j⟩ := p
    have mem : Sum.inr (Sum.inl v) ∈ tags es := by simp [tags]
    fin_cases j
    · exact reach _ mem 3
    · exact reach _ mem 1
    · exact reach _ mem 6
    · exact reach _ mem 2

end D5.S3.Geometry.AngularReadouts.VisibleGraphWalk
