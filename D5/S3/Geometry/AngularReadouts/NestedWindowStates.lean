/- GID: D5/S3/Geometry/AngularReadouts/NestedWindowStates
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/NestedWindowStates
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The inner interval and the rest of an enclosing window give independent attainable sums, with 27 states each, on any segment. -/
import D5.S3.Geometry.AngularReadouts.SingleWindowFactors

namespace D5.S3.Geometry.AngularReadouts.NestedWindowStates
open SingleWindowStates SingleWindowRank IntervalTape IntervalSlotReader SlotCompletion FreeSlotPolynomial
open PartialSlotFeasibility CrossingSlotProfiles LaminarSlotWindows
set_option autoImplicit false

def inside (w : Window) (i : ℕ) := decide (w.first ≤ i ∧ i < w.last)
def Nested (o w : Window) := o.first≤w.first ∧ w.last≤o.last

private theorem incl {o w : Window} (h : Nested o w) {i : ℕ} (hw : inside w i=true) : inside o i=true := by
  obtain ⟨l,r⟩ := of_decide_eq_true hw
  exact decide_eq_true ⟨h.1.trans l,r.trans_le h.2⟩

private def blank : Name := ⟨(0,0),by decide⟩

private theorem emptySlot : ∀ g : Gate, permits (some blank) g ↔ g=0 := by unfold permits; decide

private def shellName {n : ℕ} (a : ℕ) (w : Window) (s : Fin n → Name) (i : Fin n) :=
  if inside w (a+i.val) then blank else s i

abbrev Pair := State × State
def classifyPair {n : ℕ} (a : ℕ) (o w : Window) (s : Fin n → Name) : Pair :=
  (classify a o (List.ofFn (shellName a w s)),classify a w (List.ofFn s))

private theorem sameState {n : ℕ} (a : ℕ) (w : Window) (s t : Fin n → Name)
    (h : ∀ i, inside w (a+i.val)=true → s i=t i) :
    classify a w (List.ofFn s)=classify a w (List.ofFn t) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have tail := ih (a+1) (fun i => s i.succ) (fun i => t i.succ)
      (fun i hi => h i.succ (by simpa [Nat.add_assoc,Nat.add_comm 1] using hi))
    rw [List.ofFn_succ,List.ofFn_succ (f:=t),classify,classify,tail]
    split
    · next h0 => rw [h 0 (by simpa [inside] using h0)]
    · rfl

theorem sameShell {n : ℕ} (a : ℕ) (o w : Window) (s t : Fin n → Name)
    (h : ∀ i, inside o (a+i.val)=true → inside w (a+i.val)=false → s i=t i) :
    (classifyPair a o w s).1=(classifyPair a o w t).1 := by
  apply sameState
  intro i hi
  cases eq : inside w (a+i.val) <;> simp [shellName,eq,h i hi]

theorem sameInner {n : ℕ} (a : ℕ) (o w : Window) (s t : Fin n → Name)
    (h : ∀ i, inside w (a+i.val)=true → s i=t i) :
    (classifyPair a o w s).2=(classifyPair a o w t).2 := sameState a w s t h

private def total {n : ℕ} (a : ℕ) (v : Window) (f : Fin n → Gate) :=
  ∑ i, if inside v (a+i.val) then modNine (f i) else 0

private theorem total_score {n : ℕ} (a : ℕ) (v : Window) (f : Fin n → Gate) :
    total a v f=score a (List.ofFn f) v := by
  induction n generalizing a with
  | zero => simp [total,score]
  | succ n ih =>
    rw [total,Fin.sum_univ_succ,List.ofFn_succ,score]
    have tail := ih (a+1) (fun i => f i.succ)
    simp only [total,Fin.val_succ] at tail ⊢
    rw [←tail]
    apply congrArg₂ (·+·)
    · simp [inside]; rfl
    · apply Finset.sum_congr rfl
      intro i _
      simp only [show a+(i.val+1)=a+1+i.val by omega]

theorem score_eq_sum {n : ℕ} (a : ℕ) (w : Window) (f : Fin n → Gate) :
    score a (List.ofFn f) w=∑ i, if inside w (a+i.val) then modNine (f i) else 0 :=
  (total_score a w f).symm

/-- Only the positions of this segment can affect its window score. -/
theorem score_congr {n : ℕ} (a : ℕ) (u v : Window) (f : Fin n → Gate)
    (h : ∀ i : Fin n, inside u (a+i.val)=inside v (a+i.val)) :
    score a (List.ofFn f) u=score a (List.ofFn f) v := by
  simp only [←total_score,total]
  apply Finset.sum_congr rfl
  intro i _
  rw [h i]

theorem outer_congr {n : ℕ} (a : ℕ) (u v w : Window) (s : Fin n → Name)
    (h : ∀ i : Fin n, inside u (a+i.val)=inside v (a+i.val)) :
    classifyPair a u w s=classifyPair a v w s := by
  refine Prod.ext ?_ rfl
  apply distinct
  funext x
  apply Bool.eq_iff_iff.mpr
  simp only [classifyPair,possible]
  exact exists_congr fun f => and_congr_right fun _ => by rw [score_congr a u v f h]

private def eraseInner {n : ℕ} (a : ℕ) (w : Window) (f : Fin n → Gate) (i : Fin n) : Gate :=
  if inside w (a+i.val) then 0 else f i

private theorem split_score {n : ℕ} (a : ℕ) {o w : Window} (nest : Nested o w) (f : Fin n → Gate) :
    score a (List.ofFn f) o = score a (List.ofFn (eraseInner a w f)) o + score a (List.ofFn f) w := by
  simp only [←total_score,total,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : inside w (a+i.val)=true
  · simp [eraseInner,h,incl nest h,show modNine 0=0 by decide]
  · simp [eraseInner,h]

/-- The first state measures the outer contribution remaining after the inner part is removed. -/
theorem attainable {n : ℕ} (a : ℕ) (o w : Window) (nest : Nested o w) (s : Fin n → Name) (x y : Fin 9) :
    (contains (classifyPair a o w s).1 x=true ∧ contains (classifyPair a o w s).2 y=true) ↔
      ∃ f : Fin n → Gate, (∀ i, permits (some (s i)) (f i)) ∧
        score a (List.ofFn f) o=x+y ∧ score a (List.ofFn f) w=y := by
  simp only [classifyPair,possible]
  constructor
  · rintro ⟨⟨g,hg,go⟩,f,hf,fw⟩
    let p (i : Fin n) := if inside w (a+i.val) then f i else g i
    have exactShell : eraseInner a w p=g := by
      funext i
      by_cases h : inside w (a+i.val)=true
      · have z := (emptySlot _).mp (by simpa [shellName,h] using hg i)
        simp [eraseInner,h,z]
      · simp [eraseInner,p,h]
    have exactInner : score a (List.ofFn p) w=y := by
      rw [←fw,←total_score,←total_score]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : inside w (a+i.val)=true <;> simp [p,h]
    refine ⟨p,?_,?_,exactInner⟩
    · intro i
      by_cases h : inside w (a+i.val)=true
      · simpa [p,h] using hf i
      · simpa [p,shellName,h] using hg i
    · rw [split_score a nest p,exactShell,go,exactInner]
  · rintro ⟨f,hf,ho,hw⟩
    refine ⟨⟨eraseInner a w f,?_,?_⟩,f,hf,hw⟩
    · intro i
      by_cases h : inside w (a+i.val)=true
      · simp [shellName,eraseInner,h,emptySlot]
      · simpa [shellName,eraseInner,h] using hf i
    · rw [split_score a nest f,hw] at ho
      exact add_right_cancel ho

/-- A pair records outer and inner sums after changing back to the original coordinates. -/
def signature (p : Pair) (z : Fin 9 × Fin 9) :=
  contains p.1 (z.1-z.2) && contains p.2 z.2

theorem signature_injective : Function.Injective signature := by
  have nonempty : ∀ i : State, ∃ x : Fin 9, contains i x=true := by decide
  intro p q eq
  have components (x y : Fin 9) :
      (contains p.1 x && contains p.2 y)=(contains q.1 x && contains q.2 y) := by
    simpa [signature] using congrFun eq (x+y,y)
  have project (a b c d : Bool) (eq : (a && b)=(c && d)) (ha : a=true) (hb : b=true) :
      c=true ∧ d=true := by simpa [ha,hb] using eq.symm
  obtain ⟨x,hx⟩ := nonempty p.1
  obtain ⟨y,hy⟩ := nonempty p.2
  obtain ⟨hx',hy'⟩ := project _ _ _ _ (components x y) hx hy
  apply Prod.ext <;> apply distinct <;> funext i
  · simpa [hy,hy'] using components i y
  · simpa [hx,hx'] using components x i

def accepts {c n : ℕ} (o w : Window) (l : Fin c → Name) (r : Fin n → Name) :=
  let a := classifyPair 0 o w l
  let b := classifyPair c o w r
  hit (target o - target w) a.1 b.1 && hit (target w) a.2 b.2

theorem feasible_split {c n : ℕ} (o w : Window) (nest : Nested o w)
    (l : Fin c → Name) (r : Fin n → Name) :
    accepts o w l r=true ↔ feasible (Fin.append (fun i => some (l i)) (fun i => some (r i))) [o,w] := by
  have spec (f : Fin c → Gate) (g : Fin n → Gate) :
      tests (List.ofFn (Fin.append f g)) [o,w] ↔
      score 0 (List.ofFn f) o+score c (List.ofFn g) o=target o ∧
      score 0 (List.ofFn f) w+score c (List.ofFn g) w=target w := by
    rw [at_zero,List.ofFn_add (f:=Fin.append f g)]
    simp [score_append]
  simp only [accepts,Bool.and_eq_true,hit,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨x,hx,rx⟩,y,hy,ry⟩
    obtain ⟨f,hf,fo,fw⟩ := (attainable 0 o w nest l x y).mp ⟨hx,hy⟩
    obtain ⟨g,hg,go,gw⟩ := (attainable c o w nest r _ _).mp ⟨rx,ry⟩
    refine ⟨Fin.append f g,?_,(spec f g).mpr ?_⟩
    · intro i; induction i using Fin.addCases with
      | left i => simpa only [Fin.append_left] using hf i
      | right i => simpa only [Fin.append_right] using hg i
    · rw [fo,fw,go,gw]; constructor <;> abel
  · rintro ⟨p,hp,ok⟩
    let f := fun i => p (Fin.castAdd n i)
    let g := fun i => p (Fin.natAdd c i)
    have eq : Fin.append f g=p := Fin.append_castAdd_natAdd
    obtain ⟨outer,inner⟩ := (spec f g).mp (eq.symm ▸ ok)
    let x := score 0 (List.ofFn f) o-score 0 (List.ofFn f) w
    let y := score 0 (List.ofFn f) w
    have L := (attainable 0 o w nest l x y).mpr ⟨f,fun i => by simpa [f] using hp (Fin.castAdd n i),
      by simp [x,y],rfl⟩
    have R := (attainable c o w nest r (target o-target w-x) (target w-y)).mpr
      ⟨g,fun i => by simpa [g] using hp (Fin.natAdd c i),
        by rw [←outer,←inner]; dsimp [x,y]; abel, by rw [←inner]; dsimp [y]; abel⟩
    exact ⟨⟨x,L.1,R.1⟩,y,L.2,R.2⟩

end D5.S3.Geometry.AngularReadouts.NestedWindowStates
