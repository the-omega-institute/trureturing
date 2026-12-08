/- GID: D5/S3/Geometry/AngularReadouts/SecondAxisBands
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SecondAxisBands
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: With arbitrary sparse pins and windows, the accepted second coordinates of a unit-transverse box form disjoint arithmetic progressions of stride 54. -/
import D5.S3.Geometry.AngularReadouts.AxisRaySums

namespace D5.S3.Geometry.AngularReadouts.SecondAxisBands
open SectionRayBands SectionRayBoxSum AxisRaySums SectionRayDecision WidthTwoDecision WidthTwoFrames
open IntervalBlueprintSlots IntervalSlotReader IntervalTape SparseSlotOrientations SparsePinnedRay
open BlueprintRayAddress ProjectiveRayTerminal QuotientRayWalk
set_option autoImplicit false
variable {n : ℕ}

private def origin : Ray := (1,1,1)
private theorem good : positive origin := ⟨by decide,by decide,by decide⟩
private theorem seed : SectionRaySeeds.seed origin=some [] := by decide

def limitFor (n Y : ℕ) (r : Fin 3) := limit n Y origin r []
def sites (ps : Pins n) (ws : List Window) := shifted 1 ps ws
private def mid (c r : Fin 3) := gates (c+1) (transition r [])
private theorem short (c r : Fin 3) : (mid c r).length≤1 := by
  rw [mid,gates_length,transition_length]
  simp only [List.length_nil,Nat.add_zero]
  have := r.isLt
  omega

private theorem coordinate (s : ℕ) : extend s origin=(2*s+1,1,1) := by
  simp [extend,origin,Nat.mul_comm,Nat.add_comm]

private theorem test (ps : Pins n) (ws : List Window) (c r : Fin 3) (k : ℕ) (fit : 3*k+r.val≤3*n) :
    observed ps ws k (headGate (c+1)) (mid c r)=verify ps ws c (1,2*(3*k+r.val)+1,1) := by
  have h := observes ps ws (c+1) good seed r k (by simpa using fit)
  rw [coordinate] at h
  exact h.trans (verify_cycle ps ws c (1,2*(3*k+r.val)+1,1))

private theorem line (ps : Pins n) (ws : List Window) (c : Fin 3) (Y y : ℕ) :
    y≤Y ∧ verify ps ws c (1,y,1)=true ↔ ∃ (r : Fin 3) (k : ℕ),
      k<limitFor n Y r ∧ y=2*(3*k+r.val)+1 ∧ observed ps ws k (headGate (c+1)) (mid c r)=true := by
  have bound (r : Fin 3) (k : ℕ) : k<limitFor n Y r ↔ 3*k+r.val≤3*n ∧ 2*(3*k+r.val)+1≤Y := by
    simpa only [limitFor,List.length_nil,Nat.add_zero,coordinate] using below n Y origin good r [] k
  constructor
  · rintro ⟨hy,yes⟩
    have rot := (verify_cycle ps ws c (1,y,1)).trans yes
    obtain ⟨bs,rd,_,_⟩ := (verify_iff ..).mp rot
    obtain ⟨s,hs,eq,_⟩ := (UnitWidthRay.read_line ..).mp rd
    change y=2*s+1 at eq
    let r : Fin 3 := ⟨s%3,Nat.mod_lt _ (by decide)⟩
    have parts : 3*(s/3)+r.val=s := by dsimp [r]; omega
    have fit : 3*(s/3)+r.val≤3*n := by rw [parts]; exact hs
    refine ⟨r,s/3,(bound ..).mpr ⟨fit,by omega⟩,by omega,?_⟩
    rw [test ps ws c r _ fit,parts,←eq]
    exact yes
  · rintro ⟨r,k,hk,rfl,ok⟩
    obtain ⟨fit,le⟩ := (bound ..).mp hk
    exact ⟨le,(test ps ws c r k fit) ▸ ok⟩

/-- For each cut b and two small residues return (first coordinate, number of terms).
    Nonempty segments advance the second coordinate by 54 each time. -/
def segment (ps : Pins n) (ws : List Window) (c : Fin 3) (Y : ℕ) (r : Fin 3) (b : ℕ) (d : Fin 9) :=
  let N := limitFor n Y r
  let end_ := stop (starts (sites ps ws) N) N b
  (2*(3*(b+d.val)+r.val)+1,
    if observed ps ws (b+d.val) (headGate (c+1)) (mid c r) then terms b end_ d.val else 0)

theorem cover (ps : Pins n) (ws : List Window) (c : Fin 3) (Y y : ℕ) :
    y≤Y ∧ verify ps ws c (1,y,1)=true ↔ ∃ (r : Fin 3) (b : ℕ) (d : Fin 9) (i : ℕ),
      b∈starts (sites ps ws) (limitFor n Y r) ∧
      i<(segment ps ws c Y r b d).2 ∧ y=(segment ps ws c Y r b d).1+54*i := by
  rw [line]
  let js := sites ps ws
  have agrees (r : Fin 3) (b : ℕ) (d : Fin 9) (i : ℕ)
      (last : b+d.val+9*i<stop (starts js (limitFor n Y r)) (limitFor n Y r) b) :
      observed ps ws (b+d.val) (headGate (c+1)) (mid c r)=
        observed ps ws (b+d.val+9*i) (headGate (c+1)) (mid c r) :=
    observed_agrees 1 (by decide) ps ws _ _ (by omega) (by omega)
      (comparisons js _ b _ _ (by omega) (by omega) last) _ _ (short ..)
  constructor
  · rintro ⟨r,k,hk,eq,ok⟩
    obtain ⟨b,⟨hb,lo,hi⟩,_⟩ := cell js _ k hk
    let d : Fin 9 := ⟨(k-b)%9,Nat.mod_lt _ (by decide)⟩
    let i := (k-b)/9
    have split : b+d.val+9*i=k := by dsimp [d,i]; omega
    have verdict := agrees r b d i (split ▸ hi)
    rw [split,ok] at verdict
    refine ⟨r,b,d,i,hb,?_,?_⟩
    · simp only [segment,verdict,ite_true,terms]
      change i<(stop (starts js (limitFor n Y r)) (limitFor n Y r) b-b+8-d.val)/9
      have := d.isLt
      omega
    · change y=2*(3*(b+d.val)+r.val)+1+54*i
      omega
  · rintro ⟨r,b,d,i,hb,inside,eq⟩
    let N := limitFor n Y r
    let end_ := stop (starts js N) N b
    have first : observed ps ws (b+d.val) (headGate (c+1)) (mid c r)=true := by
      by_contra h; simp [segment,h] at inside
    simp only [segment,first,ite_true,terms] at inside
    change i<(end_-b+8-d.val)/9 at inside
    change y=2*(3*(b+d.val)+r.val)+1+54*i at eq
    have last : b+d.val+9*i<end_ := by have := d.isLt; omega
    have cap : end_≤N := Finset.min'_le _ _ (Finset.mem_insert_self ..)
    exact ⟨r,b+d.val+9*i,last.trans_le cap,by omega,(agrees r b d i last).symm.trans first⟩

/-- An accepted coordinate selects one residue, one cut, one offset, and one index. -/
theorem unique (ps : Pins n) (ws : List Window) (c : Fin 3) (Y : ℕ)
    (r t : Fin 3) (b e : ℕ) (d f : Fin 9) (i j : ℕ)
    (hb : b∈starts (sites ps ws) (limitFor n Y r)) (he : e∈starts (sites ps ws) (limitFor n Y t))
    (hi : i<(segment ps ws c Y r b d).2) (hj : j<(segment ps ws c Y t e f).2)
    (eq : (segment ps ws c Y r b d).1+54*i=(segment ps ws c Y t e f).1+54*j) :
    r=t ∧ b=e ∧ d=f ∧ i=j := by
  change 2*(3*(b+d.val)+r.val)+1+54*i=2*(3*(e+f.val)+t.val)+1+54*j at eq
  have sameR : r=t := Fin.ext (by have := r.isLt; have := t.isLt; omega)
  subst t
  let k := b+d.val+9*i
  have other : k=e+f.val+9*j := by dsimp [k]; omega
  let cs := starts (sites ps ws) (limitFor n Y r)
  have inside (a : ℕ) (o : Fin 9) (l : ℕ) (h : l<(segment ps ws c Y r a o).2) :
      a+o.val+9*l<stop cs (limitFor n Y r) a := by
    change l<(if _ then terms a (stop cs (limitFor n Y r) a) o.val else 0) at h
    split at h <;> try omega
    exact inside_terms o.isLt h
  have upper := inside b d i hi
  have beyond := inside e f j hj
  have stopCap : stop cs (limitFor n Y r) b≤limitFor n Y r :=
    Finset.min'_le _ _ (Finset.mem_insert_self ..)
  have lt : k<limitFor n Y r := upper.trans_le stopCap
  obtain ⟨base,_,only⟩ := cell (sites ps ws) _ k lt
  have B := only b ⟨hb,by dsimp [k]; omega,upper⟩
  have E := only e ⟨he,by omega,other ▸ beyond⟩
  have be := B.trans E.symm
  rw [←be] at other
  have sameD : d=f := Fin.ext (by dsimp [k] at other; have := d.isLt; have := f.isLt; omega)
  exact ⟨rfl,be,sameD,by dsimp [k] at other; rw [sameD] at other; omega⟩

theorem segment_bound (ps : Pins n) (ws : List Window) (Y : ℕ) :
    (∑ r : Fin 3, (starts (sites ps ws) (limitFor n Y r)).card*9) ≤
      27*(1+2*(2*ws.length+ps.entries.length)) := by
  have card := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin 3))) (fun r _ =>
    group_bound (sites ps ws) (limitFor n Y r))
  simp only [sites,shift_count,one_mul,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul] at card ⊢
  omega

end D5.S3.Geometry.AngularReadouts.SecondAxisBands
