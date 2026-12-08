/- GID: D5/S3/Geometry/AngularReadouts/SectionRayBoxSum
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SectionRayBoxSum
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Bounded residual enumeration and disjoint start bands compute the native shared-table weighted witness sum in a rectangular primitive-ray box, with pins and windows. -/
import D5.S3.Geometry.AngularReadouts.SectionRayBands

namespace D5.S3.Geometry.AngularReadouts.SectionRayBoxSum
open SectionRayBands SectionRayDecision SectionRaySeeds QuotientRayWalk WidthTwoFrames WidthTwoDecision
open IntervalSlotReader IntervalBlueprintSlots BlueprintRayAddress ProjectiveRayTerminal SortedRayRecords
open SparsePinnedRay SparseSlotOrientations IntervalTape
set_option autoImplicit false

/-- The number of permitted starts for this residual word and leading-run residue. -/
def limit (n X : ℕ) (q : Ray) (r : Fin 3) (w : Word) :=
  let x := (extend r.val q).1
  if r.val+w.length≤3*n ∧ x≤X then
    min ((3*n-(r.val+w.length))/3) ((X-x)/(3*(q.2.1+q.2.2)))+1 else 0

theorem below (n X : ℕ) (q : Ray) (pos : positive q) (r : Fin 3) (w : Word) (k : ℕ) :
    k<limit n X q r w ↔ 3*k+r.val+w.length≤3*n ∧ (extend (3*k+r.val) q).1≤X := by
  let a := q.2.1+q.2.2
  let x := (extend r.val q).1
  have ha : 0<a := by dsimp [a]; have := pos.2.1; omega
  have coord : (extend (3*k+r.val) q).1=x+k*(3*a) := by
    dsimp [extend,x,a]; ring
  rw [coord,limit]
  change (k < if r.val+w.length≤3*n ∧ x≤X then _ else 0) ↔ _
  split
  · rename_i start
    rw [Nat.lt_succ_iff,le_min_iff,Nat.le_div_iff_mul_le (by decide),
      Nat.le_div_iff_mul_le (by omega : 0<3*a)]
    omega
  · rename_i bad
    omega

variable {R : Type*} [CommSemiring R] {n : ℕ}

/-- Each accepted integer triple contributes the product on its decoded ordered frames. -/
def native (row : Slot → R) (ps : Pins n) (ws : List Window) (c : Fin 3) (p : Ray) : R :=
  if verify ps ws c p then
    ((primitiveRead (3*n) p).bind fun ds => (parse ds).map fun bs =>
      SlotWeightFilter.term (List.replicate n row) ((gates c bs).map slot)).getD 0 else 0

private theorem term_at (row : Slot → R) (ps : Pins n) (ws : List Window) (c : Fin 3)
    {q : Ray} (pos : positive q) {w : Word} (found : seed q=some w) (r : Fin 3) (k : ℕ)
    (fit : 3*k+r.val+w.length≤3*n) :
    native row ps ws c (extend (3*k+r.val) q)=
      let mid := gates c (transition r w)
      if observed ps ws k (headGate c) mid then
        SlotWeightFilter.term (List.replicate n row) ((tape n k (headGate c) mid).map slot) else 0 := by
  simp only [native,←observes ps ws c pos found r k fit,read_frames pos found r k fit,
    Option.bind_some,parse_word,Option.map_some,Option.getD_some,surround_gates]

def compute (row : Slot → R) (ps : Pins n) (ws : List Window) (c : Fin 3) (X Y Z : ℕ) :=
  ∑ q ∈ (residuals Y Z).toFinset, match seed q with
    | none => 0
    | some w => ∑ r : Fin 3, evaluate row ps ws (limit n X q r w) (headGate c) (gates c (transition r w))

private def lengthFor (n X : ℕ) (q : Ray) (r : Fin 3) := ((seed q).map (limit n X q r)).getD 0

private theorem expand (row : Slot → R) (ps : Pins n) (ws : List Window) (c : Fin 3) (X Y Z : ℕ) :
    compute row ps ws c X Y Z =
      ∑ q ∈ (residuals Y Z).toFinset, ∑ r : Fin 3, ∑ k ∈ Finset.range (lengthFor n X q r),
        native row ps ws c (extend (3*k+r.val) q) := by
  apply Finset.sum_congr rfl
  intro q hq
  have pos := ((in_section ..).mp (List.mem_toFinset.mp hq)).1
  cases found : seed q with
  | none => simp [found,lengthFor]
  | some w =>
    simp only [found,lengthFor,Option.map_some,Option.getD_some]
    apply Finset.sum_congr rfl
    intro r _
    have good (k : ℕ) (hk : k<limit n X q r w) := ((below n X q pos r w k).mp hk).1
    rw [exact_sum _ _ _ _ _ _ (by
      intro k hk; have := good k hk; rw [gates_length,transition_length]; omega)]
    exact Finset.sum_congr rfl fun k hk => (term_at row ps ws c pos found r k (good k (Finset.mem_range.mp hk))).symm

theorem exact_box (row : Slot → R) (ps : Pins n) (ws : List Window) (c : Fin 3) (X Y Z : ℕ) :
    compute row ps ws c X Y Z=∑ p ∈ Finset.Iic ((X,Y,Z) : Ray), native row ps ws c p := by
  rw [expand]
  simp_rw [Finset.sum_sigma' (Finset.univ : Finset (Fin 3))]
  rw [Finset.sum_sigma']
  let ray := fun (t : (_ : Ray) × (_ : Fin 3) × ℕ) => extend (3*t.2.2+t.2.1.val) t.1
  apply Finset.sum_bij_ne_zero (fun t _ _ => ray t)
  · rintro ⟨q,r,k⟩ ht _
    obtain ⟨hq,hr⟩ := Finset.mem_sigma.mp ht
    have hq' := List.mem_toFinset.mp hq
    have sec := (in_section ..).mp hq'
    have hk := Finset.mem_range.mp (Finset.mem_sigma.mp hr).2
    change k<lengthFor n X q r at hk
    cases found : seed q with
    | none => simp [lengthFor,found] at hk
    | some w =>
      simp only [lengthFor,found,Option.map_some,Option.getD_some] at hk
      have cap := ((below n X q sec.1 r w k).mp hk).2
      exact Finset.mem_Iic.mpr ⟨cap,sec.2.2⟩
  · rintro ⟨q,r,k⟩ ht _ ⟨q',r',k'⟩ hu _ eq
    have f := recover (List.mem_toFinset.mp (Finset.mem_sigma.mp ht).1) (3*k+r.val)
    have g := recover (List.mem_toFinset.mp (Finset.mem_sigma.mp hu).1) (3*k'+r'.val)
    change extend (3*k+r.val) q=extend (3*k'+r'.val) q' at eq
    have qr : q=q' := f.2.symm.trans ((congrArg remainder eq).trans g.2)
    have runs := f.1.symm.trans ((congrArg ones eq).trans g.1)
    have rr : r=r' := Fin.ext (by have := r.isLt; have := r'.isLt; omega)
    have kk : k=k' := by omega
    subst q'; subst r'; subst k'; rfl
  · intro p hp nz
    have ok : verify ps ws c p=true := by by_contra h; simp [native,h] at nz
    obtain ⟨hq,w,found,fit,back⟩ := verified_seed ps ws c (Finset.mem_Iic.mp hp) ok
    let s := ones p
    let k := s/3
    let r : Fin 3 := ⟨s%3,Nat.mod_lt _ (by decide)⟩
    have eq : 3*k+r.val=ones p := by dsimp [r,k,s]; omega
    have pos := ((in_section ..).mp hq).1
    have bound : k<lengthFor n X (remainder p) r := by
      rw [lengthFor,found,Option.map_some,Option.getD_some,below _ _ _ pos,eq,back]
      exact ⟨fit,(Finset.mem_Iic.mp hp).1⟩
    have re : extend (3*k+r.val) (remainder p)=p := by rw [eq,back]
    refine ⟨⟨remainder p,r,k⟩,Finset.mem_sigma.mpr ⟨List.mem_toFinset.mpr hq,
      Finset.mem_sigma.mpr ⟨Finset.mem_univ r,Finset.mem_range.mpr bound⟩⟩,?_,re⟩
    change native row ps ws c (extend (3*k+r.val) (remainder p))≠0
    rwa [re]
  · intros; rfl

end D5.S3.Geometry.AngularReadouts.SectionRayBoxSum
