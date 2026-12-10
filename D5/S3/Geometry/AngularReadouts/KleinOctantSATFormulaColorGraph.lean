/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFormulaColorGraph
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFormulaColorGraph
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Compile arbitrary signed literal-list CNFs into numbered graph edges, with shared variable pairs and private disjoint clause chains. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATClauseColorChain
import D5.S0.Computability.BinaryMachine.SATBounds

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFormulaColorGraph
open Complexity.SAT KleinOctantSATClauseColorChain
open KleinOctantSATSharedAxisFaces (Axis)
set_option autoImplicit false

def pos (i : ℕ) := 3+2*i
def neg (i : ℕ) := pos i+1
def site (l : Literal) := if l.positive then pos l.var else neg l.var
def palette : Edges := [(0,1),(0,2),(1,2)]
def varTriangle (i : ℕ) : Edges := [(pos i,2),(neg i,2),(pos i,neg i)]
def varEdges (V : ℕ) := (List.range V).flatMap varTriangle
def occurrences (f : CNF) := f.flatten.length
def clauses (k : ℕ) : CNF → Edges
  | [] => []
  | c::f => chain k 0 (c.map site)++clauses (k+3*c.length) f

def graph (V : ℕ) (f : CNF) := palette++varEdges V++clauses (pos V) f
def vertices (V : ℕ) (f : CNF) := pos V+3*occurrences f

def InRange (V : ℕ) (f : CNF) := ∀ c∈f, ∀ l∈c, l.var<V

private theorem literal_bound (c : Clause) (l : Literal) (hl : l∈c) : l.var<(encodeClause c).length := by
  induction c with
  | nil => simp at hl
  | cons x xs ih =>
    rw [Complexity.SATBounds.encodeClause_cons_length]
    rcases List.mem_cons.mp hl with rfl | h
    · omega
    · have := ih h; omega

theorem encoded_range (f : CNF) : InRange (encode f).length f := by
  intro c hc l hl
  have lit := literal_bound c l hl
  induction f with
  | nil => simp at hc
  | cons d f ih =>
    rw [Complexity.SATBounds.encode_cons_length]
    rcases List.mem_cons.mp hc with rfl | h
    · omega
    · have := ih h; omega

private theorem low_site {V : ℕ} {l : Literal} (h : l.var<V) : site l<pos V := by
  unfold site neg pos; split <;> omega

private theorem palette_fits (V : ℕ) : Fits (pos V) (palette++varEdges V) := by
  rw [fits_append]
  constructor
  · simp [Fits,palette,pos]; omega
  · intro e he
    obtain ⟨i,hi,ei⟩ := List.mem_flatMap.mp he
    have lt := List.mem_range.mp hi
    simp only [varTriangle,List.mem_cons,List.not_mem_nil,or_false] at ei
    rcases ei with rfl | rfl | rfl <;> dsimp [pos,neg] <;> omega

theorem clauses_fits (V k : ℕ) (f : CNF) (h : InRange V f) (hk : pos V≤k) :
    Fits (k+3*occurrences f) (clauses k f) := by
  induction f generalizing k with
  | nil => simp [clauses,Fits]
  | cons c f ih =>
    have tail := ih (k+3*c.length) (fun d hd => h d (by simp [hd])) (by omega)
    have here := chain_fits k 0 (c.map site) (by unfold pos at hk; omega) (by unfold pos at hk; omega)
      (fun i hi => by obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hi; exact (low_site (h c (by simp) l hl)).trans_le hk)
    simp only [List.length_map] at here
    have size : occurrences (c::f)=c.length+occurrences f := by simp [occurrences]
    rw [clauses,fits_append,size]
    constructor
    · intro e he; have := here e he; omega
    · convert tail using 1; omega

theorem graph_fits (V : ℕ) (f : CNF) (h : InRange V f) : Fits (vertices V f) (graph V f) := by
  rw [graph,fits_append]
  refine ⟨?_,clauses_fits V _ f h le_rfl⟩
  intro e he; have := palette_fits V e he; unfold vertices; omega

private theorem lits_iff (a : Assignment) (d : Coloring) (c : Clause)
    (read : ∀ l∈c, evalLiteral a l=true ↔ d (site l)≠d 0) :
    evalClause a c=true ↔ ∃ i∈c.map site, d i≠d 0 := by
  simp only [evalClause,List.any_eq_true]
  constructor
  · rintro ⟨l,hl,h⟩; exact ⟨site l,List.mem_map.mpr ⟨l,hl,rfl⟩,(read l hl).mp h⟩
  · rintro ⟨i,hi,h⟩; obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hi; exact ⟨l,hl,(read l hl).mpr h⟩

private theorem recover (V : ℕ) (d : Coloring) (ok : Good d (palette++varEdges V)) :
    ∀ l : Literal, l.var<V → (evalLiteral (fun i => decide (d (pos i)≠d 0)) l=true ↔ d (site l)≠d 0) := by
  obtain ⟨pal,vars⟩ := (good_append ..).mp ok
  have tri : d 0≠d 1 ∧ d 0≠d 2 ∧ d 1≠d 2 := by simpa [Good,palette] using pal
  have table : ∀ f t b p n : Axis, f≠t → f≠b → t≠b → p≠b → n≠b → p≠n → (p=f ↔ n≠f) := by decide
  rintro ⟨i,sign⟩ hi
  have pair : Good d (varTriangle i) := fun e he => vars e (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,he⟩)
  have ⟨h₁,h₂,h₃⟩ : d (pos i)≠d 2 ∧ d (neg i)≠d 2 ∧ d (pos i)≠d (neg i) := by simpa [Good,varTriangle] using pair
  cases sign with
  | true => simp [evalLiteral,site]
  | false => simpa [evalLiteral,site] using table _ _ _ _ _ tri.1 tri.2.1 tri.2.2 h₁ h₂ h₃

private def bit (b : Bool) : Axis := if b then 1 else 0
private def base (a : Assignment) (j : ℕ) : Axis :=
  if j<3 then ⟨j%3,Nat.mod_lt _ (by decide)⟩ else
    let i := (j-3)/2
    bit (if (j-3)%2=0 then a i else !(a i))

private theorem base_pos (a : Assignment) (i : ℕ) : base a (pos i)=bit (a i) := by simp [base,pos]
private theorem base_neg (a : Assignment) (i : ℕ) : base a (neg i)=bit (!(a i)) := by
  have hi : (neg i-3)/2=i := by unfold neg pos; omega
  have hodd : (neg i-3)%2=1 := by unfold neg pos; omega
  simp [base,hi,hodd,show ¬neg i<3 by unfold neg pos; omega]

private theorem base_read (a : Assignment) (l : Literal) :
    evalLiteral a l=true ↔ base a (site l)≠base a 0 := by
  obtain ⟨i,s⟩ := l
  cases s <;> cases h : a i <;> simp [evalLiteral,site,base_pos,base_neg,h,bit,show base a 0=0 by rfl]

private theorem base_palette (a : Assignment) (V : ℕ) : Good (base a) (palette++varEdges V) := by
  rw [good_append]
  constructor
  · simp [Good,palette,base]
  · intro e he
    obtain ⟨i,_,h⟩ := List.mem_flatMap.mp he
    have ok : Good (base a) (varTriangle i) := by
      cases h : a i <;> simp [Good,varTriangle,base_pos,base_neg,h,bit,show base a 2=2 by rfl]
    exact ok e h

private theorem extend_formula (V k : ℕ) (f : CNF) (a : Assignment) (d : Coloring)
    (lo : pos V≤k) (bound : InRange V f) (read : ∀ l : Literal, l.var<V → (evalLiteral a l=true ↔ d (site l)≠d 0))
    (ok : evalCNF a f=true) : ∃ d', Extends k d d' ∧ Good d' (clauses k f) := by
  induction f generalizing k d with
  | nil => exact ⟨d,fun _ _ => rfl,by simp [clauses,Good]⟩
  | cons c f ih =>
    obtain ⟨hc,hf⟩ := Bool.and_eq_true_iff.mp ok
    have h₀ : 0<k := by unfold pos at lo; omega
    have bounds cMem := bound c (by simp) cMem
    have ids : ∀ j∈c.map site, j<k := by
      intro j hj; obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hj; exact (low_site (bounds l hl)).trans_le lo
    obtain ⟨b,low,here⟩ := chain_extend k 0 (c.map site) d h₀ h₀ ids
      (.inr ((lits_iff a d c (fun l hl => read l (bounds l hl))).mp hc))
    have bound' : InRange V f := fun u hu => bound u (by simp [hu])
    have reads l (hl : l.var<V) : evalLiteral a l=true ↔ b (site l)≠b 0 := by
      rw [low _ ((low_site hl).trans_le lo),low _ h₀]; exact read l hl
    obtain ⟨g,low',later⟩ := ih (k+3*c.length) b (by omega) bound' reads hf
    have fits := chain_fits k 0 (c.map site) h₀ h₀ ids
    simp only [List.length_map] at fits
    exact ⟨g,fun i hi => (low' i (by omega)).trans (low i hi),(good_append ..).mpr ⟨keep low' fits here,later⟩⟩

private theorem sound_formula (V k : ℕ) (f : CNF) (a : Assignment) (d : Coloring) (bound : InRange V f)
    (read : ∀ l : Literal, l.var<V → (evalLiteral a l=true ↔ d (site l)≠d 0))
    (ok : Good d (clauses k f)) : evalCNF a f=true := by
  induction f generalizing k with
  | nil => rfl
  | cons c f ih =>
    obtain ⟨h₁,h₂⟩ := (good_append ..).mp ok
    have someLit := chain_sound k 0 (c.map site) d h₁
    refine Bool.and_eq_true_iff.mpr ⟨(lits_iff a d c (fun l hl => read l (bound c (by simp) l hl))).mpr
      (someLit.resolve_left (fun h => h rfl)),ih _ (fun u hu => bound u (by simp [hu])) h₂⟩

theorem graph_correct (V : ℕ) (f : CNF) (h : InRange V f) : (∃ d, Good d (graph V f)) ↔ Satisfiable f := by
  constructor
  · rintro ⟨d,ok⟩
    obtain ⟨pal,cl⟩ := (good_append ..).mp ok
    exact ⟨_,sound_formula V _ f _ d h (recover V d pal) cl⟩
  · rintro ⟨a,ok⟩
    obtain ⟨d,lo,cl⟩ := extend_formula V (pos V) f a (base a) le_rfl h (fun l _ => base_read a l) ok
    exact ⟨d,(good_append ..).mpr ⟨keep lo (palette_fits V) (base_palette a V),cl⟩⟩

theorem clauses_length (k : ℕ) (f : CNF) : (clauses k f).length=5*occurrences f+f.length := by
  induction f generalizing k with
  | nil => rfl
  | cons c f ih =>
    simp only [clauses,List.length_append,chain_length,List.length_map,ih,List.length_cons]
    simp [occurrences]; omega

theorem graph_length (V : ℕ) (f : CNF) : (graph V f).length=3+3*V+5*occurrences f+f.length := by
  have vs : ∀ n, (varEdges n).length=3*n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp [varEdges,List.range_succ,List.flatMap_append,varTriangle] at ih ⊢; omega
  simp only [graph,List.length_append,show palette.length=3 by rfl,vs,clauses_length]; omega

end D5.S3.Geometry.AngularReadouts.KleinOctantSATFormulaColorGraph
