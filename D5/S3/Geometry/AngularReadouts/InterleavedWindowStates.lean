/- GID: D5/S3/Geometry/AngularReadouts/InterleavedWindowStates
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/InterleavedWindowStates
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: For a cut in the intersection of two interleaved windows the two shell and overlap profiles decide simultaneous hidden completion. All pairs occur on sixteen frames. -/
import D5.S3.Geometry.AngularReadouts.NestedWindowRank

namespace D5.S3.Geometry.AngularReadouts.InterleavedWindowStates
open IntervalTape IntervalSlotReader PartialSlotFeasibility FreeSlotPolynomial
open SingleWindowStates NestedWindowStates CrossingSlotProfiles LaminarSlotWindows SlotCompletion
set_option autoImplicit false

def overlap (u v : Window) : Window := ⟨v.first,u.last,0⟩

def Interleaved (u v : Window) (c : ℕ) :=
  u.first ≤ v.first ∧ v.first ≤ c ∧ c ≤ u.last ∧ u.last ≤ v.last

/-- Each overlap half contributes one residue to both original tests. -/
def compatible (a b : Fin 9) (l r : Pair) : Bool :=
  decide (∃ p q : Fin 9, contains l.2 p=true ∧ contains r.2 q=true ∧
    contains l.1 (a-(p+q))=true ∧ contains r.1 (b-(p+q))=true)

def accepts {c n : ℕ} (u v : Window) (l : Fin c → Name) (r : Fin n → Name) :=
  compatible (target u) (target v) (classifyPair 0 u (overlap u v) l)
    (classifyPair c v (overlap u v) r)

theorem feasible_split {c n : ℕ} (u v : Window) (h : Interleaved u v c)
    (l : Fin c → Name) (r : Fin n → Name) :
    accepts u v l r=true ↔ feasible (Fin.append (fun i => some (l i)) (fun i => some (r i))) [u,v] := by
  let w := overlap u v
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  have uw : Nested u w := ⟨h₁,le_rfl⟩
  have vw : Nested v w := ⟨le_rfl,h₄⟩
  have spec (f : Fin c → Gate) (g : Fin n → Gate) :
      tests (List.ofFn (Fin.append f g)) [u,v] ↔
      score 0 (List.ofFn f) u+score c (List.ofFn g) w=target u ∧
      score 0 (List.ofFn f) w+score c (List.ofFn g) v=target v := by
    have left := score_congr 0 v w f (fun i => by
      apply Bool.eq_iff_iff.mpr; simp only [inside,w,overlap,decide_eq_true_eq,Nat.zero_add]; have := i.isLt; omega)
    have right := score_congr c u w g (fun i => by
      apply Bool.eq_iff_iff.mpr; simp only [inside,w,overlap,decide_eq_true_eq]; omega)
    rw [at_zero,List.ofFn_add (f:=Fin.append f g)]
    simp [score_append,left,right]
  simp only [accepts,compatible,decide_eq_true_eq]
  constructor
  · rintro ⟨p,q,hp,hq,hx,hy⟩
    obtain ⟨f,hf,fu,fw⟩ := (attainable 0 u w uw l _ p).mp ⟨hx,hp⟩
    obtain ⟨g,hg,gv,gw⟩ := (attainable c v w vw r _ q).mp ⟨hy,hq⟩
    refine ⟨Fin.append f g,?_,(spec f g).mpr ?_⟩
    · intro i
      induction i using Fin.addCases with
      | left i => simpa only [Fin.append_left] using hf i
      | right i => simpa only [Fin.append_right] using hg i
    · rw [fu,fw,gv,gw]; constructor <;> abel
  · rintro ⟨z,hz,yes⟩
    let f := fun i => z (Fin.castAdd n i)
    let g := fun i => z (Fin.natAdd c i)
    let p := score 0 (List.ofFn f) w
    let q := score c (List.ofFn g) w
    have eq : Fin.append f g=z := Fin.append_castAdd_natAdd
    obtain ⟨hu,hv⟩ := (spec f g).mp (eq.symm ▸ yes)
    have L := (attainable 0 u w uw l (target u-(p+q)) p).mpr
      ⟨f,fun i => by simpa [f] using hz (Fin.castAdd n i),by rw [←hu]; dsimp [p,q]; abel,rfl⟩
    have R := (attainable c v w vw r (target v-(p+q)) q).mpr
      ⟨g,fun i => by simpa [g] using hz (Fin.natAdd c i),by rw [←hv]; dsimp [p,q]; abel,rfl⟩
    exact ⟨p,q,L.2,R.2,L.1,R.1⟩

open NestedWindowRank in
theorem sixteen (a b : Fin 3) (s t : Pair) :
    compatible (residue a) (residue b) s t=true ↔
    feasible (Fin.append (fun i => some (leftWord s i)) (fun i => some (rightWord t i)))
      [⟨0,12,a⟩,⟨4,16,b⟩] := by
  have h : Interleaved ⟨0,12,a⟩ ⟨4,16,b⟩ 8 := by change 0 ≤ 4 ∧ 4 ≤ 8 ∧ 8 ≤ 12 ∧ 12 ≤ 16; decide
  have l := outer_congr 0 ⟨0,12,a⟩ ⟨0,16,a⟩ ⟨4,12,0⟩ (leftWord s)
    (fun i => by apply Bool.eq_iff_iff.mpr; simp only [inside,decide_eq_true_eq]; have := i.isLt; omega)
  have r := outer_congr 8 ⟨4,16,b⟩ ⟨0,16,b⟩ ⟨4,12,0⟩ (rightWord t)
    (fun i => by apply Bool.eq_iff_iff.mpr; simp only [inside,decide_eq_true_eq]; omega)
  rw [←feasible_split _ _ h]
  change _ ↔ compatible _ _ (classifyPair 0 ⟨0,12,a⟩ ⟨4,12,0⟩ (leftWord s))
    (classifyPair 8 ⟨4,16,b⟩ ⟨4,12,0⟩ (rightWord t))=true
  rw [l,r,(witnesses a 0 s).1,(witnesses b 0 t).2]
  rfl

end D5.S3.Geometry.AngularReadouts.InterleavedWindowStates
