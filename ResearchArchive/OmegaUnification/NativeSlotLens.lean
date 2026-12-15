import NativeSlotSingle
namespace NativeSlotLens
open NativeSlotRational NativeSlotFiber NativeSlotOrbit NativeSlotSuffix NativeSlotJoint
open NativeSlotSearch NativeSlotTwoBits NativeSlotPlane NativeSlotArcExact NativeSlotArcCover
open NativeSlotShrink (energy)
open NativeSlotUniform NativeSlotSelector
open NativeSlotSingle (Pole close poleDist one undo endWord polar flat codec casesFlat)
noncomputable section

def T := Real.sqrt (15/2-6*c)
def P := (T-1+c)/2
def Q := (T-1-c)/2
def budget := 1/4+(T-1)^2/6

theorem cs : c^2 = 1/2 := by
  unfold c
  rw [div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

theorem limits : T^2 = 15/2-6*c ∧ 0 < P ∧ 0 < Q ∧ budget < 2/5 := by
  have a : 0 < c := by unfold c; positivity
  have l : 7/10 < c := by nlinarith [cs]
  have r : c < 71/100 := by nlinarith [cs]
  have p : 0 < 15/2-6*c := by linarith
  have e : T^2 = 15/2-6*c := Real.sq_sqrt p.le
  have b : 0 < T := Real.sqrt_pos.mpr p
  have j : 7/4 < T := by nlinarith
  have k : T < 19/10 := by nlinarith
  unfold P Q budget
  exact ⟨e,by linarith,by linarith,by nlinarith⟩

theorem dual :
    (P+1+Q)*(P*(2/3)+budget+Q*(2/3)) = P*2+Q*(2-Real.sqrt 2)+P*Q*2 := by
  rw [show Real.sqrt 2 = 2*c by unfold c; ring]
  unfold P Q budget
  linear_combination (T-1)/6 * limits.1 - cs/2

theorem weighted (u v z x : V) (a : d u v = 2) (b : d v z ≥ 2-Real.sqrt 2)
    (h : 2 ≤ d u z) (i : d u x < 2/3) (j : d z x < 2/3)
    (k : d v x ≤ budget) : False := by
  obtain ⟨_,p,q,_⟩ := limits
  have f (a b c e : ℝ) :
      P*(a-b)^2+Q*(b-c)^2+P*Q*(a-c)^2 ≤
      (P+1+Q)*(P*(a-e)^2+(b-e)^2+Q*(c-e)^2) := by
    linarith only [sq_nonneg (P*(a-e)+(b-e)+Q*(c-e))]
  have g : P*d u v+Q*d v z+P*Q*d u z ≤
      (P+1+Q)*(P*d u x+d v x+Q*d z x) := by
    unfold d
    linarith only [f u.1 v.1 z.1 x.1,f u.2.1 v.2.1 z.2.1 x.2.1,f u.2.2 v.2.2 z.2.2 x.2.2]
  rw [a] at g
  have l := g.trans_lt (mul_lt_mul_of_pos_left
    (add_lt_add (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left i p) k)
      (mul_lt_mul_of_pos_left j q)) (by positivity : 0 < P+1+Q))
  rw [dual] at l
  linarith only [l,mul_le_mul_of_nonneg_left b q.le,mul_le_mul_of_nonneg_left h (mul_pos p q).le]

def pick (x : R) (w : W) := ∃ t ∈ Set.Icc (0:ℝ) 1,
    w = chooseGate t ∧ d (arc t) (embed x) ≤ budget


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
    (p : d u v ≤ 2-Real.sqrt 2) (q : d v x ≤ budget) : 0 < dot u x := by
  have k (i j l : ℝ) : 2*i*(j-l) ≤ i^2+(j-l)^2 := by nlinarith [sq_nonneg (i-(j-l))]
  have r : (14:ℝ)/10 < Real.sqrt 2 := by
    nlinarith [Real.sqrt_nonneg 2,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  unfold energy at *
  unfold dot
  unfold d at *
  linarith only [b,p,q,r,limits.2.2.2,k u.1 v.1 x.1,k u.2.1 v.2.1 x.2.1,k u.2.2 v.2.2 x.2.2]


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


theorem cross (D : ℝ) (p : budget < D) :
    ∃ a b : ℚ, (c-a)^2+(b:ℝ)^2+(c-b)^2 < D ∧
      (a:ℝ)^2+(1-b)^2+(b:ℝ)^2 < 2/3 := by
  have t : 1 < T := by
    have h := limits.2.2.1
    have g : 0 < c := by unfold c; positivity
    unfold Q at h
    linarith
  have j : T-1 < Real.sqrt (6*(D-1/4)) := by
    unfold budget at p
    have m : 0 ≤ 6*(D-1/4) := by nlinarith [sq_nonneg (T-1)]
    nlinarith [Real.sq_sqrt m,Real.sqrt_nonneg (6*(D-1/4))]
  obtain ⟨r,L,h⟩ := exists_between (show max (0:ℝ) (T-Real.sqrt (6*(D-1/4))) < 1 from
    max_lt (by norm_num) (by linarith))
  obtain ⟨r0,l⟩ := max_lt_iff.mp L
  let s := r/T
  have st : s*T = r := div_mul_cancel₀ _ (by linarith)
  let a := c*s
  let b := (1+(c-1)*s)/2
  have e : c^2+(c-1)^2/2 = T^2/6 := by linarith [limits.1,cs]
  have A : (c-a)^2+b^2+(c-b)^2 < D := by
    calc
      _ = 1/4+(1-s)^2*(c^2+(c-1)^2/2) := by unfold a b; linarith only [cs]
      _ = 1/4+(T-r)^2/6 := by rw [e,← mul_div_assoc,← mul_pow,sub_mul,one_mul,st]
      _ < D := by
        have m : 0 ≤ 6*(D-1/4) := by unfold budget at p; nlinarith [sq_nonneg (T-1)]
        nlinarith [Real.sq_sqrt m]
  have B : a^2+(1-b)^2+b^2 < 2/3 := by
    calc
      _ = 1/2+s^2*(c^2+(c-1)^2/2) := by unfold a b; ring
      _ = 1/2+r^2/6 := by rw [e,← mul_div_assoc,← mul_pow,st]
      _ < 2/3 := by nlinarith
  have q : DenseRange (fun x : ℚ => (x:ℝ)) := Rat.denseRange_cast
  have O : IsOpen {z : ℝ × ℝ | (c-z.1)^2+z.2^2+(c-z.2)^2 < D ∧
      z.1^2+(1-z.2)^2+z.2^2 < 2/3} := by
    exact (isOpen_lt (f := fun z : ℝ × ℝ => (c-z.1)^2+z.2^2+(c-z.2)^2)
      (by fun_prop) (continuous_const (y := D))).inter (isOpen_lt
      (f := fun z : ℝ × ℝ => z.1^2+(1-z.2)^2+z.2^2) (by fun_prop) (continuous_const (y := (2:ℝ)/3)))
  obtain ⟨z,g⟩ := (q.prodMap q).exists_mem_open O ⟨(a,b),A,B⟩
  exact ⟨z.1,z.2,g⟩

def four (b : Bool) : Fin 4 → W :=
  if b then ![[11],[14],[4],[2]] else ![[11],[14],[3],[6]]

def key (w : W) := (view (state w),signBit (state w))

theorem unique (b : Bool) : Function.Injective (fun i => key (four b i)) := by
  have j : ∀ t : Bool, ∀ i k : Fin 4, key (four t i) = key (four t k) → i = k := by decide +kernel
  exact fun i k => j b i k

def rival (b : Bool) : V := if b then (0,0,-1) else (-1,0,0)

theorem loc (b : Bool) (i : Fin 4) :
    direct (four b i) = direct [11] ∨ direct (four b i) = rival b := by
  have f : ∀ t : Bool, ∀ j : Fin 4, view (state (four t j)) = (0,4,0) ∨
      view (state (four t j)) = (if t then (0,0,-4) else (-4,0,0)) := by decide +kernel
  rw [poles.2,direct,NativeSlotOrbit.read]
  rcases f b i with e|e <;> rw [e] <;> cases b <;> norm_num [scale,rival]

theorem conflict (D : ℝ) (p : budget < D) (w : W)
    (h : d (direct w) (arc (1-mid)) ≤ 2-Real.sqrt 2) :
    ∃ (x : R) (b : Bool), d (arc (1-mid)) (embed x) < D ∧
      ∀ i, close x (four b i) ∧ direct (four b i) ≠ direct w := by
  obtain ⟨a,b,l,k⟩ := cross D p
  rcases options w h with e|e
  · refine ⟨(-a,b,-b),true,?_,?_⟩
    · rw [points.2]; simp only [d,embed,Rat.cast_neg]; linarith
    intro i
    unfold close
    rw [e]
    rcases loc true i with f|f <;> rw [f] <;> norm_num [poles.2,rival,d,embed] <;> linarith
  · refine ⟨(-b,b,-a),false,?_,?_⟩
    · rw [points.2]; simp only [d,embed,Rat.cast_neg]; linarith
    intro i
    unfold close
    rw [e]
    rcases loc false i with f|f <;> rw [f] <;> norm_num [poles.2,rival,d,embed] <;> linarith

theorem keyEq (w v : W) (e : evalQ w = evalQ v ∨ evalQ w = -evalQ v) :
    key w = key v := by
  have h := (complete _ _).mpr e
  have a : direct w = direct v := h []
  simp only [direct,NativeSlotOrbit.read,faithful.eq_iff] at a
  have b : image (evalQ (63 :: w)) = image (evalQ (63 :: v)) := h [63]
  have j : signBit (state w) = signBit (state v) := by
    apply Bool.eq_iff_iff.mpr
    rw [bit,bit,b]
  exact Prod.ext a j

def spec (D : ℝ) (s : ℝ → W) (enc : R → W → Bits) (dec : R → Bits → W) :=
  (∀ t ∈ Set.Icc (0:ℝ) 1, d (direct (s t)) (arc t) ≤ 2-Real.sqrt 2) ∧
  ∀ x w, close x w ∨ (∃ t ∈ Set.Icc (0:ℝ) 1, w = s t ∧ d (arc t) (embed x) ≤ D) →
    evalQ w = evalQ (dec x (enc x w)) ∨ evalQ w = -evalQ (dec x (enc x w))

theorem optimal (D : ℝ) : (∃ s enc dec, spec D s enc dec) ↔ D ≤ budget := by
  constructor
  · rintro ⟨s,enc,dec,cov,h⟩
    by_contra! p
    have ht : 1-mid ∈ Set.Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr inside.2,sub_le_self _ inside.1⟩
    obtain ⟨x,b,l,k⟩ := conflict D p _ (cov _ ht)
    let w := s (1-mid)
    have a := keyEq _ _ (h x w (Or.inr ⟨_,ht,rfl,l.le⟩))
    have f (i) := keyEq _ _ (h x (four b i) (Or.inl (k i).1))
    let g := fun i => enc x (four b i)
    have inj : Function.Injective g := by
      intro i j e
      apply unique b
      exact (f i).trans ((congrArg (fun z => key (dec x z)) e).trans (f j).symm)
    have bij : Function.Bijective g :=
      (Fintype.bijective_iff_injective_and_card g).mpr ⟨inj,by simp [Bits]⟩
    obtain ⟨i,e⟩ := bij.2 (enc x w)
    have eq := (f i).trans ((congrArg (fun z => key (dec x z)) e).trans a.symm)
    apply (k i).2
    rw [direct,direct,NativeSlotOrbit.read,NativeSlotOrbit.read]
    exact congrArg scale (congrArg Prod.fst eq)
  · intro p
    refine ⟨chooseGate,fun x => (codec x).1,fun x => (codec x).2,covers,?_⟩
    intro x w h
    apply all
    rcases h with h|⟨t,ht,e,j⟩
    · exact Or.inl h
    · exact Or.inr ⟨t,ht,e,j.trans p⟩

#print axioms optimal
#print axioms keyEq
#print axioms unique
#print axioms loc
#print axioms dual
#print axioms conflict
#print axioms cross
#print axioms all
#print axioms weighted
end
end NativeSlotLens
