import NativeSlotJoint
namespace NativeSlotTwoBits
open NativeSlotRational NativeSlotFiber NativeSlotOrbit NativeSlotSuffix NativeSlotJoint
noncomputable section
abbrev W := List Gate
abbrev Bits := Bool × Bool
def valid (D : ℝ) (code : V → W → Bits) :=
  ∀ (x : V) (w v : W), d (direct w) x ≤ D → d (direct v) x ≤ D →
    code x w = code x v → evalQ w = evalQ v ∨ evalQ w = -evalQ v

theorem triple (x a b c : V) :
    d a b + d b c + d c a ≤ 3*(d a x+d b x+d c x) := by
  have p (a b c x : ℝ) : (a-b)^2+(b-c)^2+(c-a)^2 ≤ 3*((a-x)^2+(b-x)^2+(c-x)^2) := by
    nlinarith [sq_nonneg (a+b+c-3*x)]
  unfold d
  linarith only [p a.1 b.1 c.1 x.1,p a.2.1 b.2.1 c.2.1 x.2.1,p a.2.2 b.2.2 c.2.2 x.2.2]

theorem adaptive (D : ℝ) (p : D < 2/3) : ∃ code, valid D code := by
  classical
  have pick (x : V) : ∃ u : W, (∃ w, d (direct w) x ≤ D) → d (direct u) x ≤ D := by
    by_cases h : ∃ w, d (direct w) x ≤ D
    · exact ⟨h.choose,fun _ => h.choose_spec⟩
    exact ⟨[],fun a => (h a).elim⟩
  choose u h using pick
  refine ⟨fun x w => (decide (direct w = direct (u x)),signBit (state w)),?_⟩
  intro x w v a b e
  simp only [Prod.mk.injEq,decide_eq_decide] at e
  apply identify _ _ _ e.2
  change direct w = direct v
  by_contra n
  have f : direct w ≠ direct (u x) := fun l => n (l.trans (e.1.mp l).symm)
  have g : direct v ≠ direct (u x) := fun l => f (e.1.mpr l)
  linarith only [triple x (direct w) (direct v) (direct (u x)),a,b,h x ⟨w,a⟩,
    gap w v n,gap v _ g,gap _ w (Ne.symm f),p]

def sample : Fin 5 → W := ![[],[5],[4],[2],[8]]
def tag (i : Fin 5) := (view (state (sample i)),signBit (state (sample i)))

theorem separate (i j : Fin 5) (e : evalQ (sample i) = evalQ (sample j) ∨
    evalQ (sample i) = -evalQ (sample j)) : i = j := by
  have h := (complete _ _).mpr e
  have a : direct (sample i) = direct (sample j) := h []
  simp only [direct,read,faithful.eq_iff] at a
  have b : image (evalQ (63 :: sample i)) = image (evalQ (63 :: sample j)) := h [63]
  have c : signBit (state (sample i)) = signBit (state (sample j)) := by
    apply Bool.eq_iff_iff.mpr
    rw [bit,bit,b]
  apply (by decide +kernel : ∀ i j : Fin 5, tag i = tag j → i = j) i j
  exact Prod.ext a c

theorem positions (i : Fin 5) :
    direct (sample i) = (1,0,0) ∨ direct (sample i) = (0,0,-1) ∨
      direct (sample i) = (0,-1,0) := by
  have h : ∀ j : Fin 5, view (state (sample j)) = (4,0,0) ∨
      view (state (sample j)) = (0,0,-4) ∨ view (state (sample j)) = (0,-4,0) := by decide +kernel
  rw [direct,read]
  rcases h i with e|e|e <;> rw [e] <;> norm_num [scale]

theorem impossible (f : Fin 5 → Bits) (h : Function.Injective f) : False := by
  have a := Fintype.card_le_of_injective f h
  norm_num [Bits] at a

theorem exactAdaptive (D : ℝ) : (∃ code, valid D code) ↔ D < 2/3 := by
  refine ⟨?_,adaptive D⟩
  rintro ⟨code,h⟩
  by_contra! p
  let x : V := (1/3,-1/3,-1/3)
  have a (i : Fin 5) : d (direct (sample i)) x ≤ D := by
    rcases positions i with e|e|e <;> rw [e] <;> norm_num [d,x] <;> linarith
  apply impossible (fun i => code x (sample i))
  intro i j e
  exact separate i j (h x _ _ (a i) (a j) e)

theorem exactFixed (D : ℝ) : (∃ code : W → Bits, valid D (fun _ => code)) ↔ D < 1/2 := by
  constructor
  · rintro ⟨code,h⟩
    by_contra! p
    apply impossible (fun i => code (sample i))
    intro i j e
    let mid (a b : V) : V := ((a.1+b.1)/2,(a.2.1+b.2.1)/2,(a.2.2+b.2.2)/2)
    have a : d (direct (sample i)) (mid (direct (sample i)) (direct (sample j))) ≤ D ∧
        d (direct (sample j)) (mid (direct (sample i)) (direct (sample j))) ≤ D := by
      rcases positions i with u|u|u <;> rcases positions j with v|v|v <;>
        rw [u,v] <;> norm_num [mid,d] <;> linarith
    exact separate i j (h _ _ _ a.1 a.2 e)
  · intro p
    refine ⟨fun w => (signBit (state w),false),?_⟩
    intro x w v a b e
    have q : 0 < NativeSlotMargin.r := by unfold NativeSlotMargin.r; positivity
    apply safe D 0 p q w v x 0 0 a b (by simp) (by simp)
    have j : signBit (state w) = signBit (state v) := congrArg Prod.fst e
    unfold B
    rw [NativeSlotMargin.robust w 0 (by simpa using q),
      NativeSlotMargin.robust v 0 (by simpa using q),j]

#print axioms positions
#print axioms impossible
#print axioms exactAdaptive
#print axioms exactFixed
#print axioms adaptive
#print axioms triple
#print axioms separate
end
end NativeSlotTwoBits
