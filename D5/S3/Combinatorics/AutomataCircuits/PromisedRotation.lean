/- GID: D5/S3/Combinatorics/AutomataCircuits/PromisedRotation
   generality: G
   mirror-B: D5/B/S3/Combinatorics/AutomataCircuits/PromisedRotation
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Mask-weight rotation from locally constrained stable ternary sorting. -/

import Mathlib.Data.List.GetD
import Mathlib.Data.List.Range

/-!
The gate model and stable deletion order follow Regan's question, Lean4Human
4B9C. The unrestricted rotation reduction appears in its discussion #2.
Research #236 gives the local coding used here.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PromisedRotation

abbrev T := Fin 3
abbrev Gate := (T → T → T) × Nat × Nat

def step (w : List T) (g : Gate) : List T :=
  w ++ [g.1 (w.getD g.2.1 0) (w.getD g.2.2 0)]

def run474 (gs : List Gate) (out : List Nat) (x : List T) :=
  out.map fun i => (gs.foldl step x).getD i 0

def stable474 : List T → List T
  | [] => []
  | a :: x => if a = 2 then stable474 x ++ [2] else a :: stable474 x

def bit (b : Bool) : T := if b then 1 else 0

def control (b : Bool) : List T :=
  if b then [0,1,2,0,2,1,2,0,2,1,0,2] else [0,1,0,2,1,0,1,2,1,0,1,2]

def payload (b : Bool) : List T := [bit b,bit (!b),2]

def encode (x m : List Bool) :=
  m.flatMap control ++ (x ++ x).flatMap payload ++ m.flatMap (fun b => control (!b))

/-- The two adjacent letters must differ. A full four-letter window must cover
all symbols. The recursive check advances by one, including every suffix. -/
def front : List T → Bool
  | a :: b :: c :: d :: _ =>
    a != b && [0,1,2].all (fun t : T => [a,b,c,d].contains t)
  | a :: b :: _ => a != b
  | _ => true

def windows : List T → Bool
  | [] => true
  | a :: w => front ((a :: w).take 4) && windows w

def promised (n : Nat) (w : List T) : Prop :=
  w.length = 30*n ∧ (∀ a : T, w.count a = 10*n) ∧ windows w = true

def triples (w : List T) : Prop :=
  ∀ i, i + 2 < w.length → ∀ t : T,
    t ∈ [w.getD i 0,w.getD (i+1) 0,w.getD (i+2) 0]

private theorem periodic (i : Nat) (w : List T) (h : triples w) (hi : i + 3 < w.length) :
    w.getD i 0 = w.getD (i+3) 0 := by
  have aux : ∀ a b c d : T, (∀ t : T, t ∈ [a,b,c]) → (∀ t : T, t ∈ [b,c,d]) →
      a = d := by decide
  exact aux _ _ _ _ (h i (by omega)) (h (i+1) (by omega))

private def piece (p : Bool × Bool) := if p.1 then control p.2 else payload p.2

private theorem glue (u v z : List T) (hv : windows v = true) (hz : windows (u ++ z) = true)
    (same : v.take 3 = z.take 3) : windows (u ++ v) = true := by
  induction u with
  | nil => exact hv
  | cons a u ih =>
    have eq : (u ++ v).take 3 = (u ++ z).take 3 := by
      have e := congrArg (List.take (3 - u.length)) same
      simp only [List.take_take, Nat.min_eq_left (Nat.sub_le 3 u.length)] at e
      rw [List.take_append,List.take_append,e]
    simp only [List.cons_append, windows, Bool.and_eq_true, List.take_succ_cons] at hz ⊢
    exact ⟨by rw [eq]; exact hz.1, ih hz.2⟩

private theorem allWindows (l : List (Bool × Bool)) : windows (l.flatMap piece) = true := by
  have pair : ∀ p q : Bool × Bool, windows (piece p ++ piece q) = true := by
    rintro ⟨a,b⟩ ⟨c,d⟩
    cases a <;> cases b <;> cases c <;> cases d <;> decide
  have single : ∀ p : Bool × Bool, windows (piece p) = true := by
    rintro ⟨a,b⟩
    cases a <;> cases b <;> decide
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [List.flatMap_cons]
    cases l with
    | nil => simpa using single p
    | cons q l =>
      apply glue _ _ (piece q) ih (pair p q)
      rw [List.flatMap_cons,List.take_append_of_le_length]
      rcases q with ⟨a,b⟩
      cases a <;> cases b <;> decide

private theorem encodingWindows (x m : List Bool) : windows (encode x m) = true := by
  have h := allWindows (m.map (fun b => (true,b)) ++
    (x ++ x).map (fun b => (false,b)) ++ m.map (fun b => (true,!b)))
  simpa only [List.flatMap_append,List.flatMap_map,Function.comp_def,piece,
    Bool.false_eq_true,ite_true,ite_false,encode] using h

private theorem controls (m : List Bool) (a : T) :
    (m.flatMap control).count a + (m.flatMap (fun b => control (!b))).count a =
      8*m.length := by
  have unit : ∀ b : Bool, ∀ t : T, (control b).count t + (control (!b)).count t = 8 := by decide
  induction m with
  | nil => simp
  | cons b m ih =>
    simp only [List.length_cons,List.flatMap_cons,List.count_append]
    have := unit b a
    omega

private theorem payloadCount (x : List Bool) (a : T) :
    (x.flatMap payload).count a = x.length := by
  have unit : ∀ b : Bool, ∀ t : T, (payload b).count t = 1 := by decide
  induction x with
  | nil => simp
  | cons b x ih =>
    rw [List.flatMap_cons,List.count_append,unit,ih,List.length_cons,Nat.add_comm]

private theorem flatLength (f : Bool → List T) (r : Nat) (h : ∀ b, (f b).length = r)
    (x : List Bool) : (x.flatMap f).length = r*x.length := by
  induction x with
  | nil => simp
  | cons b x ih =>
    rw [List.flatMap_cons,List.length_append,h,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]

private theorem valid {n : Nat} (x m : List Bool) (hx : x.length = n) (hm : m.length = n) :
    promised n (encode x m) := by
  refine ⟨?_,?_,encodingWindows x m⟩
  · unfold encode
    rw [List.length_append,List.length_append,flatLength control 12 (by decide),
      flatLength payload 3 (by decide),flatLength (fun b => control (!b)) 12 (by decide),
      List.length_append,hx,hm]
    omega
  · intro a
    unfold encode
    rw [List.count_append,List.count_append,payloadCount,List.length_append]
    have := controls m a
    omega

private def keep (w : List T) := w.filter (· != 2)

private theorem stablePrefix (w : List T) : ∃ z, stable474 w = keep w ++ z := by
  induction w with
  | nil => exact ⟨[],rfl⟩
  | cons a w ih =>
    obtain ⟨z,h⟩ := ih
    by_cases e : a = 2
    · exact ⟨z ++ [2],by simp [stable474,e,h,keep]⟩
    · exact ⟨z,by simp [stable474,e,h,keep]⟩

private theorem keptControls (m : List Bool) :
    (keep (m.flatMap control)).length + 2*m.count true = 9*m.length := by
  induction m with
  | nil => rfl
  | cons b m ih =>
    have unit : ∀ t : Bool, (keep (control t)).length + 2*(if t then 1 else 0) = 9 := by decide
    unfold keep at *
    rw [List.flatMap_cons,List.filter_append,List.length_append,List.count_cons,List.length_cons]
    have u := unit b
    cases b <;> simp at u ⊢ <;> omega

private theorem payloadRead (x : List Bool) (z : List T) (i : Nat) (hi : i < x.length) :
    (keep (x.flatMap payload) ++ z).getD (2*i) 0 = bit (x.getD i false) := by
  induction x generalizing i with
  | nil => simp at hi
  | cons b x ih =>
    have head : keep ((b :: x).flatMap payload) =
        bit b :: bit (!b) :: keep (x.flatMap payload) := by
      rw [List.flatMap_cons]
      unfold keep
      rw [List.filter_append]
      cases b <;> rfl
    rw [head]
    cases i with
    | zero => rfl
    | succ i =>
      rw [Nat.mul_succ]
      exact ih i (by simpa using hi)

private theorem rotation {n : Nat} (x m : List Bool) (hx : x.length = n) (hm : m.length = n)
    (i : Nat) (hi : i < n) :
    (stable474 (encode x m)).getD (9*n+2*i) 0 = bit (x.getD ((i+m.count true)%n) false) := by
  obtain ⟨z,hz⟩ := stablePrefix (encode x m)
  have len := keptControls m
  have bound : m.count true ≤ m.length := List.count_le_length
  unfold keep at hz len
  rw [hz,encode,List.filter_append,List.filter_append,List.append_assoc,List.append_assoc,
    List.getD_append_right _ _ _ _ (by omega),
    show 9*n+2*i - ((m.flatMap control).filter (· != 2)).length = 2*(i+m.count true) by omega]
  erw [payloadRead (x ++ x) _ _ (by rw [List.length_append]; omega)]
  by_cases e : i+m.count true < n
  · rw [List.getD_append _ _ _ _ (by omega),Nat.mod_eq_of_lt e]
  · rw [List.getD_append_right _ _ _ _ (by omega),hx,Nat.mod_eq_sub_mod (by omega),
      Nat.mod_eq_of_lt (by omega)]

/- Each gate in the encoder consults just one original input. -/
private def gates (src r : Nat) (f : Bool → List T) (i : Nat) : List Gate :=
  (List.range r).map fun j =>
    ((fun a _ => (f (a == 1)).getD j 0),src + i,src + i)

private def layer (n src r : Nat) (f : Bool → List T) :=
  (List.range n).flatMap (gates src r f)

private theorem readRange (l : List T) (r : Nat) (h : l.length = r) :
    (List.range r).map (fun j => l.getD j 0) = l := by
  apply List.ext_getElem (by simp [h])
  intro j _ hj
  rw [List.getElem_map,List.getElem_range,List.getD_eq_getElem _ _ hj]

private theorem oneBlock (w : List T) (s : Nat) (hs : s < w.length)
    (b : Bool) (hb : w.getD s 0 = bit b) (f : Bool → List T) (js : List Nat) :
    (js.map (fun j => (((fun a _ => (f (a == 1)).getD j 0),s,s) : Gate))).foldl step w =
      w ++ js.map (fun j => (f b).getD j 0) := by
  induction js generalizing w with
  | nil => simp
  | cons j js ih =>
    have e : (w.getD s 0 == 1) = b := by rw [hb]; cases b <;> rfl
    simp only [List.map_cons,List.foldl_cons,step,e]
    rw [ih (w ++ [(f b).getD j 0]) (by simp; omega)
      (by rw [List.getD_append _ _ _ _ hs,hb]),List.append_assoc]
    rfl

private theorem layerAux (idx : List Nat) (x : List Bool) (src r : Nat) (f : Bool → List T)
    (hf : ∀ b, (f b).length = r) (w : List T)
    (bounds : ∀ i ∈ idx, src + i < w.length)
    (hx : idx.map (fun i => w.getD (src + i) 0) = x.map bit) :
    (idx.flatMap (gates src r f)).foldl step w = w ++ x.flatMap f := by
  induction idx generalizing x w with
  | nil =>
    cases x with
    | nil => simp
    | cons => simp at hx
  | cons i idx ih =>
    cases x with
    | nil => simp at hx
    | cons b x =>
      simp only [List.map_cons,List.cons.injEq] at hx
      rw [List.flatMap_cons,List.foldl_append]
      unfold gates at ih ⊢
      rw [oneBlock w (src + i) (bounds i (by simp)) b hx.1 f,readRange _ r (hf b)]
      have sub : ∀ j ∈ idx, src + j < w.length :=
        fun j hj => bounds j (List.mem_cons_of_mem i hj)
      have validRead : idx.map (fun j => (w ++ f b).getD (src + j) 0) = x.map bit := by
        rw [← hx.2]
        exact List.map_congr_left fun j hj => List.getD_append _ _ _ _ (sub j hj)
      rw [ih x (w ++ f b) (by
        intro j hj
        rw [List.length_append]
        exact Nat.lt_add_right _ (sub j hj)) validRead]
      rw [List.flatMap_cons,List.append_assoc]

private theorem layerRuns (n src r : Nat) (f : Bool → List T) (hf : ∀ b, (f b).length = r)
    (w : List T) (x : List Bool) (hx : x.length = n) (bound : src + n ≤ w.length)
    (read : ∀ i < n, w.getD (src + i) 0 = (x.map bit).getD i 0) :
    (layer n src r f).foldl step w = w ++ x.flatMap f := by
  apply layerAux _ _ _ _ _ hf
  · intro i hi
    have := List.mem_range.mp hi
    omega
  · rw [List.map_congr_left (fun i hi => read i (List.mem_range.mp hi))]
    exact readRange _ _ (by simp [hx])

private def encoder (n : Nat) :=
  layer n n 12 control ++ layer n 0 3 payload ++ layer n 0 3 payload ++
    layer n n 12 (fun b => control (!b))

private theorem cost (n : Nat) : (encoder n).length = 30*n := by
  have len (src r : Nat) (f : Bool → List T) : (layer n src r f).length = n*r := by
    simp [layer,List.length_flatMap,gates]
  simp only [encoder,List.length_append,len]
  omega

private theorem encoderRuns {n : Nat} (x m : List Bool) (hx : x.length = n) (hm : m.length = n) :
    (encoder n).foldl step (x.map bit ++ m.map bit) =
      (x.map bit ++ m.map bit) ++ encode x m := by
  have mx (z : List T) :
      (layer n 0 3 payload).foldl step (x.map bit ++ z) =
        (x.map bit ++ z) ++ x.flatMap payload := by
    apply layerRuns _ _ _ _ (by decide) _ _ hx (by simp [hx])
    intro i hi
    rw [Nat.zero_add,List.getD_append _ _ _ _ (by simpa [hx] using hi)]
  have mm (z : List T) (f : Bool → List T) (hf : ∀ b, (f b).length = 12) :
      (layer n n 12 f).foldl step (x.map bit ++ (m.map bit ++ z)) =
        (x.map bit ++ (m.map bit ++ z)) ++ m.flatMap f := by
    apply layerRuns _ _ _ _ hf _ _ hm (by simp [hx,hm])
    intro i hi
    rw [List.getD_append_right _ _ _ _ (by simp [hx]),List.length_map,hx,
      Nat.add_sub_cancel_left,List.getD_append _ _ _ _ (by simpa [hm] using hi)]
  have start := mm [] control (by decide)
  simp only [List.append_nil] at start
  simp only [encoder,List.foldl_append,start,List.append_assoc,mx,
    mm _ (fun b => control (!b)) (by decide),
    encode,List.flatMap_append]

private def shift (p : Nat) (g : Gate) : Gate := (g.1,p + g.2.1,p + g.2.2)

/-- Shifting all references also preserves out-of-range reads at each prefix. -/
private theorem shifted (gs : List Gate) (w z : List T) :
    (gs.map (shift w.length)).foldl step (w ++ z) = w ++ gs.foldl step z := by
  induction gs generalizing z with
  | nil => rfl
  | cons g gs ih =>
    have read (i : Nat) : (w ++ z).getD (w.length + i) 0 = z.getD i 0 := by
      rw [List.getD_append_right _ _ _ _ (by omega),Nat.add_sub_cancel_left]
    simp only [List.map_cons,List.foldl_cons,step,shift,read,List.append_assoc]
    exact ih _

def compiled (n : Nat) (gs : List Gate) := encoder n ++ gs.map (shift (2 * n))

def projection (n : Nat) (out : List Nat) :=
  (List.range n).map fun i => 2 * n + out.getD (9 * n + 2 * i) 0

private theorem readOutput (gs : List Gate) (out : List Nat) (w : List T)
    (j : Nat) (hj : j < out.length) :
    (run474 gs out w).getD j 0 = (gs.foldl step w).getD (out.getD j 0) 0 := by
  unfold run474
  rw [List.getD_eq_getElem _ _ (by simpa using hj),List.getElem_map,
    List.getD_eq_getElem out _ hj]

/-- One fixed circuit works for every pair of binary words, including the empty pair.
The first conjunct records what happens when the window width is lowered to three. -/
theorem promised_rotation :
    (∀ (i : Nat) (w : List T), triples w → i + 3 < w.length →
      w.getD i 0 = w.getD (i + 3) 0) ∧
    ∀ (n : Nat) (gs : List Gate) (out : List Nat), out.length = 30 * n →
      (∀ w, promised n w → run474 gs out w = stable474 w) →
      (compiled n gs).length = gs.length + 30 * n ∧ (projection n out).length = n ∧
      ∀ x m : List Bool, x.length = n → m.length = n →
        promised n (encode x m) ∧
        ∀ i < n, (run474 (compiled n gs) (projection n out) (x.map bit ++ m.map bit)).getD i 0 =
          bit (x.getD ((i + m.count true) % n) false) := by
  refine ⟨periodic,?_⟩
  intro n gs out ho sort
  refine ⟨by simp only [compiled,List.length_append,List.length_map,cost,Nat.add_comm],
    by simp [projection],?_⟩
  intro x m hx hm
  have h := valid x m hx hm
  refine ⟨h,?_⟩
  intro i hi
  have hp : i < (projection n out).length := by simpa [projection] using hi
  have pos : (projection n out).getD i 0 = 2*n + out.getD (9*n+2*i) 0 := by
    unfold projection at hp ⊢
    rw [List.getD_eq_getElem _ _ hp,List.getElem_map,List.getElem_range]
  have len : (x.map bit ++ m.map bit).length = 2*n := by
    rw [List.length_append,List.length_map,List.length_map,hx,hm]
    omega
  have hs := shifted gs (x.map bit ++ m.map bit) (encode x m)
  rw [len] at hs
  rw [readOutput _ _ _ _ hp,pos,compiled,List.foldl_append,encoderRuns x m hx hm,hs,
    List.getD_append_right _ _ _ _ (by rw [len]; omega),len,Nat.add_sub_cancel_left,
    ← readOutput gs out _ _ (by omega),sort _ h]
  exact rotation x m hx hm i hi

end PromisedRotation
