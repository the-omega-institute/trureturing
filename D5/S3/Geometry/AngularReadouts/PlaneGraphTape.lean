/- GID: D5/S3/Geometry/AngularReadouts/PlaneGraphTape
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/PlaneGraphTape
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Every proper nine-color assignment compiles to eight plane gates satisfying the original graph windows, with controlled growth and the specified prefix color at every vertex. -/
import D5.S3.Geometry.AngularReadouts.PlaneGateBlocks

namespace D5.S3.Geometry.AngularReadouts.PlaneGraphTape
open IntervalSlotReader IntervalGraphCompiler PlaneGateBlocks
open IntervalTape (Window Fits edgeChecks)
set_option autoImplicit false

def total (gs : List Gate) := (gs.map modNine).sum
def pref (gs : List Gate) (i : ℕ) := total (gs.take i)

theorem pref_old (xs ys : List Gate) {i : ℕ} (h : i≤xs.length) : pref (xs++ys) i=pref xs i := by
  simp [pref,List.take_append,Nat.sub_eq_zero_of_le h]

theorem pref_new (xs ys : List Gate) (i : ℕ) :
    pref (xs++ys) (xs.length+i)=total xs+pref ys i := by simp [pref,total,List.take_append,List.take_of_length_le (show (xs.map modNine).length ≤ xs.length+i by simp)]

theorem end_step (gs : List Gate) (i : ℕ) (g : Gate) (atGate : gs[i]?=some g) :
    pref gs (i+1)=pref gs i+modNine g := by
  unfold pref; rw [List.take_add_one,atGate]; simp [total]

def Delta (gs : List Gate) (ws : List Window) :=
  ∀ w ∈ ws, pref gs w.last-pref gs w.first=IntervalRayColoring.obs w.color-1

theorem delta_tests (gs : List Gate) (ws : List Window) (ordered : ∀ w ∈ ws, w.first≤w.last) :
    Delta gs ws ↔ SlotCompletion.tests gs ws := by
  unfold Delta SlotCompletion.tests
  apply forall_congr'; intro w
  apply forall_congr'; intro hw
  rw [SlotCompletion.slice,endpoint_difference _ _ _ (ordered w hw)]
  simp only [prefixValue,fold_add]
  change _ ↔ 1+(1+pref gs w.last)-(1+pref gs w.first)=_
  exact (show ∀ a b k : Fin 9, a-b=k-1 ↔ 1+(1+a)-(1+b)=k by decide) _ _ _

def Growing (gs : List Gate) := ∀ (t : ℕ) (q : ℕ × ℕ), q≤(t,t) →
  run gs q≤(4^gs.length*t,4^gs.length*t)

structure Tape (n : ℕ) (ws : List Window) (last : Fin 9) (gs : List Gate) : Prop where
  len : gs.length=n
  windows : Delta gs ws
  finish : total gs=last
  plane : ∀ g ∈ gs, planeGate g
  bound : Growing gs

private theorem local_bridge (xs : List Gate) (r : Fin 9) (extra : List Gate) :
    Delta (xs++(bridge r++extra)) (IntervalTape.bridge xs.length) := by
  intro w hw
  have a (k : ℕ) : pref (xs++(bridge r++extra)) (xs.length+k)=total xs+pref (bridge r++extra) k := pref_new ..
  have old : pref (xs++(bridge r++extra)) xs.length=total xs := by rw [pref_old _ _ le_rfl]; simp [pref]
  have short (k : ℕ) (fit : k≤6) : pref (bridge r++extra) k=pref (bridge r) k :=
    pref_old _ _ ((parts r).1 ▸ fit)
  have tab : ∀ r : Fin 9, pref (bridge r) 4=3 ∧ pref (bridge r) 6-pref (bridge r) 2=0 := by decide
  simp only [IntervalTape.bridge,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl
  · change pref (xs++(bridge r++extra)) (xs.length+4)-pref (xs++(bridge r++extra)) xs.length=(_ : Fin 9)
    rw [show IntervalRayColoring.obs 1 - 1=(3:Fin 9) by decide]
    rw [a,old,short _ (by decide),(tab r).1]; abel
  · change pref (xs++(bridge r++extra)) (xs.length+6)-pref (xs++(bridge r++extra)) (xs.length+2)=(_ : Fin 9)
    rw [show IntervalRayColoring.obs 0 - 1=(0:Fin 9) by decide]
    rw [a,a,short _ (by decide),short _ (by decide)]
    rw [show ∀ x a b : Fin 9, (x+a)-(x+b)=a-b by decide]; exact (tab r).2

private theorem append_block {n : ℕ} {ws : List Window} {v : Fin 9} {xs : List Gate}
    (tape : Tape n ws v xs) (fit : ∀ w ∈ ws, Fits n w) (r : Fin 9) (e : Option (Fin 9)) :
    let ys := bridge r++(e.map lastGate).toList
    Tape (n+ys.length) (ws++IntervalTape.bridge n) (v+total ys) (xs++ys) := by
  dsimp only
  let ys := bridge r++(e.map lastGate).toList
  refine ⟨by simp [tape.len],?_,by simp [total,←tape.finish],?_,?_⟩
  · intro w hw
    rcases List.mem_append.mp hw with old|localWin
    · obtain ⟨ord,last⟩ := fit w old
      rw [←tape.len] at last
      rw [pref_old _ _ last,pref_old _ _ (ord.trans last)]
      exact tape.windows w old
    · rw [←tape.len] at localWin
      exact local_bridge xs r _ w localWin
  · intro g hg
    rcases List.mem_append.mp hg with a|b
    · exact tape.plane _ a
    · rcases List.mem_append.mp b with a|b
      · exact (parts r).2.1 _ a
      · cases e with
        | none => simp at b
        | some j => simp at b; subst g; exact (parts j).2.2.1
  · intro t q inside
    simp only [run,List.foldr_append]
    have b := tape.bound _ _ (bridge_box r e q t inside)
    simpa only [ys,run,List.foldr_append,List.length_append,pow_add,Nat.mul_assoc] using b

def vertexEnd (j : ℕ → Fin 9) (v : ℕ) := match v with | 0 => 0 | n+1 => j n
def edgeEnd {v : ℕ} (j : ℕ → Fin 9) (es : List (Edge v)) :=
  match es with | [] => vertexEnd j v | e::_ => j e.2+6

def marks (j : ℕ → Fin 9) (v : ℕ) (gs : List Gate) := ∀ i<v, pref gs (mark i)=j i

private theorem vertices_fit (n : ℕ) (w : Window) (hw : w∈vertices n) : Fits (6*n) w := by
  obtain ⟨f⟩ := compiled_fiber (fun _ => 0) ([] : List (Edge n))
  exact f.windows_fit w hw

private theorem vertices_tape (j : ℕ → Fin 9) (v : ℕ) :
    ∃ gs, Tape (6*v) (vertices v) (vertexEnd j v) gs ∧ marks j v gs := by
  induction v with
  | zero => exact ⟨[],⟨rfl,by intro w hw; contradiction,rfl,by simp,by intro t q h; simpa [run] using h⟩,by simp [marks]⟩
  | succ v ih =>
    obtain ⟨xs,t,marked⟩ := ih
    let r := j v-vertexEnd j v
    have step := append_block t (vertices_fit v) r none
    have sum : total (bridge r)=r := (increments r).2.2
    simp only [Option.map_none,Option.toList_none,List.append_nil,(parts r).1,sum] at step
    refine ⟨xs++bridge r,?_,?_⟩
    · simpa [vertexEnd,vertices,Nat.mul_succ,r] using step
    · intro i hi
      by_cases h : i<v
      · rw [pref_old _ _ (by rw [t.len,mark]; omega)]; exact marked i h
      · have eq : i=v := by omega
        subst i
        rw [mark,←t.len,pref_new]
        simp [pref,(parts r).1 ▸ (List.take_length (l:=bridge r)),t.finish,sum,r]

def sites {v : ℕ} : List (Edge v) → List (Edge v × ℕ)
  | [] => []
  | e::es => (e,length es+6)::sites es

theorem site_bounds {v : ℕ} (es : List (Edge v)) (a : Edge v × ℕ) (ha : a ∈ sites es) :
    a.1∈es ∧ a.2<length es := by
  induction es with
  | nil => simp [sites] at ha
  | cons e es ih =>
    rcases List.mem_cons.mp ha with eq|old
    · subst a; simp [length,Nat.mul_succ]; omega
    · obtain ⟨mem,lt⟩ := ih old
      exact ⟨List.mem_cons_of_mem _ mem,by simp only [length,List.length_cons,Nat.mul_succ] at *; omega⟩

theorem site_windows {v : ℕ} (es : List (Edge v)) (a : Edge v × ℕ) (ha : a∈sites es) :
    (⟨mark a.1.1,a.2,0⟩ : Window)∈compile es ∧ (⟨mark a.1.2,a.2+1,2⟩ : Window)∈compile es := by
  induction es with
  | nil => simp [sites] at ha
  | cons e es ih =>
    rcases List.mem_cons.mp ha with eq|old
    · subst a; simp [compile,edgeChecks]
    · obtain ⟨x,y⟩ := ih old
      exact ⟨List.mem_append_left _ x,List.mem_append_left _ y⟩

theorem construct {v : ℕ} (j : ℕ → Fin 9) (es : List (Edge v)) (proper : ∀ e ∈ es, j e.1≠j e.2) :
    ∃ gs, Tape (length es) (compile es) (edgeEnd j es) gs ∧ marks j v gs ∧
      ∀ a ∈ sites es, gs[a.2]?=some (lastGate (j a.1.2+6-j a.1.1)) := by
  induction es with
  | nil =>
    obtain ⟨xs,t,marked⟩ := vertices_tape j v
    exact ⟨xs,by simpa [length,compile,edgeEnd] using t,marked,by simp [sites]⟩
  | cons e es ih =>
    obtain ⟨xs,t,marked,oldsites⟩ := ih (fun p hp => proper p (List.mem_cons_of_mem _ hp))
    let r := j e.1-edgeEnd j es
    let s := j e.2+6-j e.1
    let ys := bridge r++[lastGate s]
    have nz : s≠6 := by
      have law : ∀ x y : Fin 9, x≠y → y+6-x≠6 := by decide
      exact law _ _ (proper e List.mem_cons_self)
    have slot := (parts s).2.2.2 nz
    have tot : total ys=r+s := by simp [ys,total,(increments r).2.2,slot]
    have size : ys.length=7 := by simp [ys,(parts r).1]
    obtain ⟨f⟩ := compiled_fiber (fun _ => 0) es
    have step := append_block t f.windows_fit r (some s)
    change Tape (length es+ys.length) _ _ (xs++ys) at step
    have nextLen : length (e::es)=length es+7 := by simp [length,Nat.mul_succ,Nat.add_assoc]
    have atMark (i : Fin v) : pref (xs++ys) (mark i)=j i := by
      rw [pref_old _ _ (by rw [t.len,length,mark]; have := i.isLt; omega)]; exact marked i i.isLt
    have atSix : pref (xs++ys) (length es+6)=j e.1 := by
      rw [←t.len,pref_new,t.finish]
      have localSix : pref ys 6=r := by
        dsimp only [ys]; rw [show 6=(bridge r).length from (parts r).1.symm,pref_old _ _ le_rfl]
        simpa [pref,total] using (increments r).2.2
      rw [localSix]; dsimp [r]; abel
    have ending : total (xs++ys)=j e.2+6 := by
      have use : total (xs++ys)=edgeEnd j es+total ys := step.finish
      rw [use,tot]; dsimp [r,s]; abel
    refine ⟨xs++ys,⟨by simp [size,t.len,nextLen],?_,ending,step.plane,step.bound⟩,?_,?_⟩
    · intro w hw
      rcases List.mem_append.mp hw with old|edge
      · exact step.windows w (List.mem_append_left _ old)
      · rcases List.mem_append.mp edge with b|ties
        · exact step.windows w (List.mem_append_right _ b)
        · simp only [List.mem_cons,List.not_mem_nil,or_false] at ties
          rcases ties with rfl|rfl
          · change pref (xs++ys) (length es+6)-pref (xs++ys) (mark e.1)=(_ : Fin 9)
            rw [show IntervalRayColoring.obs 0 - 1=(0:Fin 9) by decide]
            rw [atSix,atMark,sub_self]
          · change pref (xs++ys) (length es+7)-pref (xs++ys) (mark e.2)=(_ : Fin 9)
            rw [show IntervalRayColoring.obs (2-0) - 1=(6:Fin 9) by decide]
            have full : (xs++ys).length=length es+7 := by simp [size,t.len]
            rw [←full,pref,List.take_length,ending,atMark]; abel
    · intro i hi; exact atMark ⟨i,hi⟩
    · intro a ha
      rcases List.mem_cons.mp ha with eq|old
      · subst a
        change (xs++(bridge r++[lastGate s]))[length es+6]?=some _
        rw [←t.len,←(parts r).1,List.getElem?_append_right (by omega)]
        simp [s]
      · rw [List.getElem?_append_left (t.len ▸ (site_bounds es a old).2)]
        exact oldsites a old

end D5.S3.Geometry.AngularReadouts.PlaneGraphTape
