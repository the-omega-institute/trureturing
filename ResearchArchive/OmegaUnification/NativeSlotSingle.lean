import NativeSlotUniversal
namespace NativeSlotSingle
open NativeSlotRational NativeSlotFiber NativeSlotOrbit NativeSlotSuffix NativeSlotJoint
open NativeSlotSearch NativeSlotTwoBits NativeSlotPlane NativeSlotArcExact NativeSlotArcCover
open NativeSlotShrink (energy)
open NativeSlotUniform NativeSlotSelector
section

def Pole (w : W) := direct w = direct [8] ∨ direct w = direct [11]
def close (x : R) (w : W) := d (direct w) (embed x) < 2/3
def pick (x : R) (w : W) := ∃ t ∈ Set.Icc (0:ℝ) 1,
    w = chooseGate t ∧ d (arc t) (embed x) ≤ (299/500)^2

theorem weighted (u v z x : V) (a : d u v = 2) (b : d v z ≥ 2-Real.sqrt 2)
    (c : 2 ≤ d u z) (i : d u x < 2/3) (j : d z x < 2/3)
    (k : d v x ≤ (299/500)^2) : False := by
  have f (a b c e : ℝ) :
      756*1000*(a-b)^2+49*1000*(b-c)^2+756*49*(a-c)^2 ≤
      1805*(756*(a-e)^2+1000*(b-e)^2+49*(c-e)^2) := by
    linarith only [sq_nonneg (756*a+1000*b+49*c-1805*e)]
  have l : Real.sqrt 2 < 14143/10000 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  unfold d at *
  linarith only [a,b,c,i,j,k,l,f u.1 v.1 z.1 x.1,f u.2.1 v.2.1 z.2.1 x.2.1,
    f u.2.2 v.2.2 z.2.2 x.2.2]

theorem poleDist (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) (w : W) (h : Pole w) :
    d (direct w) (arc t) = 2 := by
  have a := (circle t ht).1
  have z : (arc t).2.1 = 0 := rfl
  rcases h with e|e <;> rw [e] <;> simp only [poles.1,poles.2,d,z] <;> linarith

theorem forced (x : R) (u z w : W) (hu : Pole u) (hz : ¬Pole z)
    (i : close x u) (j : close x z) (h : pick x w) : direct w = direct z := by
  obtain ⟨t,ht,rfl,k⟩ := h
  by_contra n
  have g := gap _ _ n
  have m := covers t ht
  have b : d (arc t) (direct z) ≥ 2-Real.sqrt 2 := by
    by_contra! l
    have a := (circle t ht).1
    have r : (arc t).2.1 = 0 := rfl
    have eq : (direct (chooseGate t)).1*(direct z).1+
        (direct (chooseGate t)).2.1*(direct z).2.1+
        (direct (chooseGate t)).2.2*(direct z).2.2 ≤ 0 := by
      have p := NativeSlotShrink.unit (chooseGate t)
      have q := NativeSlotShrink.unit z
      unfold NativeSlotShrink.energy at p q
      unfold d at g
      linarith
    have s := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    have f := NativeSlotShrink.unit (chooseGate t)
    have q := NativeSlotShrink.unit z
    unfold NativeSlotShrink.energy at f q
    have aux (p q r : ℝ) : 2*r*(p+q) ≤ Real.sqrt 2*r^2+(Real.sqrt 2/2)*(p+q)^2 := by
      have a := mul_nonneg (Real.sqrt_nonneg 2) (sq_nonneg (Real.sqrt 2*r-(p+q)))
      have b := congrArg (fun e : ℝ => e*(Real.sqrt 2*r^2-2*r*(p+q))) s
      linarith
    unfold d at m l
    generalize direct (chooseGate t) = U at m eq f
    generalize direct z = Z at l eq q
    generalize arc t = V' at a r l m
    have o := mul_le_mul_of_nonneg_left eq (Real.sqrt_nonneg 2)
    have F := congrArg (fun e : ℝ => Real.sqrt 2*e) f
    have Q := congrArg (fun e : ℝ => Real.sqrt 2*e) q
    have A := congrArg (fun e : ℝ => Real.sqrt 2*e) a
    rw [r] at m l
    linarith only [a,m,l,f,q,o,F,Q,A,aux U.1 Z.1 V'.1,aux U.2.1 Z.2.1 0,aux U.2.2 Z.2.2 V'.2.2]
  exact weighted _ _ _ _ (poleDist t ht u hu) b
    (gap u z (fun e => hz (by unfold Pole; rw [← e]; exact hu))) i j k

theorem positive (u v x : V) (b : energy v = 1)
    (p : d u v ≤ 2-Real.sqrt 2) (q : d v x ≤ (299/500)^2) : 0 < dot u x := by
  have k (i j l : ℝ) : 2*i*(j-l) ≤ i^2+(j-l)^2 := by nlinarith [sq_nonneg (i-(j-l))]
  have r : (14:ℝ)/10 < Real.sqrt 2 := by
    nlinarith [Real.sqrt_nonneg 2,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  unfold energy at *
  unfold dot
  unfold d at *
  linarith only [b,p,q,r,k u.1 v.1 x.1,k u.2.1 v.2.1 x.2.1,k u.2.2 v.2.2 x.2.2]


theorem planarPick (x : R) (w : W) (h : pick x w) :
    ¬Pole w ∧ 0 < dot (direct w) (embed x) := by
  obtain ⟨t,ht,rfl,k⟩ := h
  have a := covers t ht
  constructor
  · intro z
    rw [poleDist t ht _ z] at a
    linarith [Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)]
  · apply positive _ _ _ _ a k
    rw [NativeSlotShrink.energy,show (arc t).2.1 = 0 by rfl]
    simpa using (circle t ht).1

def endWord (x : R) : W := if x.1 > 0 then [] else [6]

theorem choices (x : R) (w : W) (h : pick x w) : w = [2] ∨ w = endWord x := by
  have p := (planarPick x w h).2
  obtain ⟨t,_,rfl,_⟩ := h
  unfold chooseGate at p ⊢
  by_cases a : Real.sqrt 2/2 < (arc t).1
  · simp only [a, ↓reduceIte] at p ⊢
    rw [show direct [] = (1,0,0) by norm_num [direct,image,axisQ,evalQ]] at p
    norm_num [dot,embed] at p
    simp [endWord,p]
  simp only [a, ↓reduceIte] at p ⊢
  by_cases b : (arc t).1 < -(Real.sqrt 2/2)
  · simp only [b, ↓reduceIte] at p ⊢
    rw [direct,NativeSlotOrbit.read,show view (state [6]) = (-4,0,0) by decide] at p
    norm_num [dot,embed,scale] at p
    exact Or.inr (by rw [endWord,ite_eq_right (by linarith)])
  simp [b]

def one (x : R) (w : W) : Bits :=
  if near x w then (true, signBit (state w)) else (false,decide (w = [2]))
def undo (x : R) (b : Bits) : W :=
  if b.1 then decodeWord x b else if b.2 then [2] else endWord x

def ok (x : R) (enc : W → Bits) (dec : Bits → W) :=
  ∀ w, close x w ∨ pick x w →
    evalQ w = evalQ (dec (enc w)) ∨ evalQ w = -evalQ (dec (enc w))

theorem onlyPole (x : R) (h : ∀ w, close x w → Pole w) : ok x (one x) (undo x) := by
  intro w hw
  by_cases n : near x w = true
  · have a := (test x w).mp n
    obtain ⟨s,m,j⟩ := rep w
    have k : near x s = true := by simpa only [near,j] using n
    let u := first (near x) samples
    have b := (test x u).mp (found (near x) samples ⟨s,m,k⟩)
    have e : direct w = direct u := by
      have l := h w a
      have r := h u b
      rcases l with l|l <;> rcases r with r|r <;>
        rw [l] at a ⊢ <;> rw [r] at b ⊢
      all_goals
        simp only [poles.1,poles.2,d] at a b
        nlinarith [sq_nonneg (embed x).1,sq_nonneg (embed x).2.2]
    simp only [direct,NativeSlotOrbit.read,faithful.eq_iff] at e
    have eq : undo x (one x w) = decodeWord x (encode x w) := by
      simp [undo,one,n,encode,e,u]
    rw [eq]
    exact decodeOK x w a
  · have a := hw.resolve_left (fun j => n ((test x w).mpr j))
    have e : undo x (one x w) = w := by
      simp only [undo,one,n]
      rcases choices x w a with j|j
      · simp [j]
      · split <;> simp_all
    exact Or.inl (congrArg evalQ e.symm)

def polar (x : R) := near x [8] || near x [11]
def flat (x : R) := near x [] || near x [6] || near x [1] || near x [2]

theorem casesFlat (x : R) : flat x = true ↔ ∃ z, close x z ∧ ¬Pole z := by
  have p : direct [] = (1,0,0) := by norm_num [direct,image,axisQ,evalQ]
  have q : direct [6] = (-1,0,0) := by
    rw [direct,NativeSlotOrbit.read,show view (state [6]) = (-4,0,0) by decide]; norm_num [scale]
  have r : direct [1] = (0,0,1) := by
    rw [direct,NativeSlotOrbit.read,show view (state [1]) = (0,0,4) by decide]; norm_num [scale]
  have s : direct [2] = (0,0,-1) := by
    rw [direct,NativeSlotOrbit.read,show view (state [2]) = (0,0,-4) by decide]; norm_num [scale]
  simp only [flat,Bool.or_eq_true,test,close,Pole]
  constructor
  · rintro (((h|h)|h)|h)
    · exact ⟨[],h,by norm_num [p,poles.1,poles.2]⟩
    · exact ⟨[6],h,by norm_num [q,poles.1,poles.2]⟩
    · exact ⟨[1],h,by norm_num [r,poles.1,poles.2]⟩
    · exact ⟨[2],h,by norm_num [s,poles.1,poles.2]⟩
  · rintro ⟨z,h,n⟩
    have j := axes z
    grind

def codec (x : R) : (W → Bits) × (Bits → W) :=
  if polar x then
    if flat x then (encode x,decodeWord x) else (one x,undo x)
  else (send2 x,recv2 x)

theorem all (x : R) : ok x (codec x).1 (codec x).2 := by
  unfold codec
  split
  · rename_i p
    split
    · rename_i f
      obtain ⟨z,j,k⟩ := (casesFlat x).mp f
      have l : ∃ u, Pole u ∧ close x u := by
        simp only [polar,Bool.or_eq_true,test] at p
        rcases p with p|p
        · exact ⟨[8],Or.inl rfl,p⟩
        · exact ⟨[11],Or.inr rfl,p⟩
      obtain ⟨u,a,b⟩ := l
      intro w hw
      apply decodeOK x w
      rcases hw with h|h
      · exact h
      rw [forced x u z w a k b j h]
      exact j
    · rename_i n
      apply onlyPole
      intro w h
      by_contra g
      exact n ((casesFlat x).mpr ⟨w,h,g⟩)
  · rename_i n
    intro w hw
    rcases hw with h|h
    · exact NativeSlotPlane.retained x w h
    obtain ⟨a,b⟩ := planarPick x w h
    apply decodeOK (prep x) w
    rw [show prep x = plane x from ite_eq_right n]
    exact planar x w b (fun e => a (Or.inl e)) (fun e => a (Or.inr e))

theorem gain : NativeSlotPlaneLimit.radius < 299/500 := by
  obtain ⟨a,b,c,e⟩ := NativeSlotPlaneLimit.facts
  have j : (8164:ℝ)/10000 < NativeSlotPlaneLimit.r := by nlinarith
  nlinarith [mul_pos (sub_pos.mpr j) c]

def trial : R := (-41/100,43/100,-41/100)
theorem four : (([[11],[14],[2],[6]] : List W).map (codec trial).1).Nodup := by decide +kernel
#print axioms four
#eval ([([11] : W),[14],[2],[6]]).map fun w =>
  let b := (codec trial).1 w
  (b,(codec trial).2 b)
#print axioms all
#print axioms gain
#print axioms casesFlat
#print axioms positive
#print axioms planarPick
#print axioms weighted
#print axioms poleDist
#print axioms onlyPole
#print axioms choices
#print axioms forced
end
end NativeSlotSingle
