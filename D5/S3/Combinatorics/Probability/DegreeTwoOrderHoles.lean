/- GID: D5/S3/Combinatorics/Probability/DegreeTwoOrderHoles
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Probability/DegreeTwoOrderHoles
   mirror-E: none(waiver:finite-group-degree-two-positive-completion)
   anchors: []
   utility: none
   digest: Exact degree-two rectangle integrality, involution and commuting reverse obstruction, and actual signed four-face criterion. -/
import D5.S3.Combinatorics.Probability.TwistedOrderCompletion
import Mathlib.Tactic

set_option autoImplicit false

namespace D5.S3.Combinatorics.Probability.DegreeTwoOrderHoles
open Finset
open D5.S3.Combinatorics.Probability.GroupProductMarginal
open D5.S3.Combinatorics.Probability.BothOrderGroupMarginal
open D5.S3.Combinatorics.Probability.GlobalOrderDefect
open D5.S3.Combinatorics.Probability.TwistedOrderCompletion
open D5.S3.Combinatorics.Probability.AnchoredFacetMarginal

noncomputable section
variable {X : Type*} [DecidableEq X]

def realDelta (a : X) (z : X) : ℝ := if z = a then 1 else 0

def word (a b c d : X) (t : ℝ) (z : X) : ℝ :=
  t * (realDelta a z + realDelta b z) +
    (1-t) * (realDelta c z + realDelta d z)

def IntegralWord (v : X → ℝ) : Prop := ∀ z, ∃ k : ℤ, (k : ℝ) = v z

private theorem int_not_open_unit (r : ℝ) (h0 : 0 < r) (h1 : r < 1)
    (k : ℤ) (hk : (k : ℝ) = r) : False := by
  have k0 : (0 : ℤ) < k := by exact_mod_cast (show (0:ℝ)<(k:ℝ) by linarith)
  have k1 : k < (1 : ℤ) := by exact_mod_cast (show (k:ℝ)<(1:ℝ) by linarith)
  omega

/-- An interior segment of four cross-disjoint atoms is integer exactly at
the midpoint of two disjoint doubled atoms. -/
theorem interior_word_iff (a b c d : X) (t : ℝ) (h0 : 0 < t) (h1 : t < 1)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    IntegralWord (word a b c d t) ↔ a=b ∧ c=d ∧ t=1/2 := by
  constructor
  · intro hi
    have hab : a=b := by
      by_contra hn
      obtain ⟨k,hk⟩ := hi a
      exact int_not_open_unit t h0 h1 k (by simpa [word,realDelta,hn,hac,had] using hk)
    have hcd : c=d := by
      by_contra hn
      obtain ⟨k,hk⟩ := hi c
      exact int_not_open_unit (1-t) (by linarith) (by linarith) k
        (by simpa [word,realDelta,hn,Ne.symm hac,Ne.symm hbc] using hk)
    obtain ⟨k,hk⟩ := hi a
    have hk' : (k:ℝ)=2*t := by
      simp [word,realDelta,hab,hbc,hbd] at hk
      linarith
    have k0 : (0 : ℤ) < k := by exact_mod_cast (show (0:ℝ)<(k:ℝ) by linarith)
    have k2 : k < (2 : ℤ) := by exact_mod_cast (show (k:ℝ)<(2:ℝ) by linarith)
    have hk1 : k=1 := by omega
    rw [hk1] at hk'
    exact ⟨hab,hcd,by norm_num at hk' ⊢; linarith⟩
  · rintro ⟨rfl,rfl,rfl⟩ z
    by_cases ha : z=a
    · subst z
      exact ⟨1,by norm_num [word,realDelta,hac]⟩
    · by_cases hc : z=c
      · subst z
        exact ⟨1,by norm_num [word,realDelta,ha]⟩
      · exact ⟨0,by simp [word,realDelta,ha,hc]⟩

section RealPush
variable [Fintype X] {Y : Type*} [DecidableEq Y]

def realPush (f : X → Y) (w : X → ℝ) (y : Y) : ℝ :=
  ∑ x, if f x=y then w x else 0

omit [DecidableEq X] in
theorem realPush_add (f : X → Y) (w v : X → ℝ) :
    realPush f (w+v)=realPush f w+realPush f v := by
  ext z
  simp only [realPush,Pi.add_apply,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  split <;> simp_all

omit [DecidableEq X] in
theorem realPush_smul (f : X → Y) (r : ℝ) (w : X → ℝ) :
    realPush f (r • w)=r • realPush f w := by
  ext z
  simp only [realPush,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  split <;> simp_all

theorem realPush_delta (f : X → Y) (a : X) :
    realPush f (realDelta a)=realDelta (f a) := by
  ext z
  unfold realPush realDelta
  rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ a)]
  have hh : (∑ x ∈ Finset.univ.erase a, if f x=z then if x=a then (1:ℝ) else 0 else 0)=0 := by
    apply Finset.sum_eq_zero
    intro x hx
    simp [(Finset.mem_erase.mp hx).1]
  rw [hh]
  simp [eq_comm]

theorem realPush_word (f : X → Y) (a b c d : X) (t : ℝ) :
    realPush f (word a b c d t)=word (f a) (f b) (f c) (f d) t := by
  change realPush f (t • (realDelta a+realDelta b)+(1-t) • (realDelta c+realDelta d)) = _
  rw [realPush_add,realPush_smul,realPush_smul,realPush_add,realPush_add]
  simp only [realPush_delta]
  rfl

omit [DecidableEq X] in
theorem realPush_cast (f : X → Y) (w : X → ℤ) (z : Y) :
    realPush f (fun x => (w x:ℝ)) z = (push f w z : ℝ) := by
  unfold realPush push
  rw [Int.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  split <;> simp_all

end RealPush

variable {G : Type*} [Group G] [DecidableEq G]

def forwardWord (x₀ x₁ y₀ y₁ : G) (t : ℝ) : G → ℝ :=
  word (x₀*y₀) (x₁*y₁) (x₀*y₁) (x₁*y₀) t

def reverseWord (x₀ x₁ y₀ y₁ : G) (t : ℝ) : G → ℝ :=
  word (y₀*x₀) (y₁*x₁) (y₁*x₀) (y₀*x₁) t

theorem forward_integral_iff (x₀ x₁ y₀ y₁ : G) (hx : x₀ ≠ x₁) (hy : y₀ ≠ y₁)
    (t : ℝ) (h0 : 0 < t) (h1 : t < 1) :
    IntegralWord (forwardWord x₀ x₁ y₀ y₁ t) ↔
      x₀*y₀=x₁*y₁ ∧ x₀*y₁=x₁*y₀ ∧ t=1/2 := by
  apply interior_word_iff _ _ _ _ t h0 h1
  · intro h; exact hy (mul_left_cancel h)
  · intro h; exact hx (mul_right_cancel h)
  · intro h; exact hx (mul_right_cancel h).symm
  · intro h; exact hy (mul_left_cancel h).symm

theorem reverse_integral_iff (x₀ x₁ y₀ y₁ : G) (hx : x₀ ≠ x₁) (hy : y₀ ≠ y₁)
    (t : ℝ) (h0 : 0 < t) (h1 : t < 1) :
    IntegralWord (reverseWord x₀ x₁ y₀ y₁ t) ↔
      y₀*x₀=y₁*x₁ ∧ y₁*x₀=y₀*x₁ ∧ t=1/2 := by
  apply interior_word_iff _ _ _ _ t h0 h1
  · intro h; exact hy (mul_right_cancel h)
  · intro h; exact hx (mul_left_cancel h)
  · intro h; exact hx (mul_left_cancel h).symm
  · intro h; exact hy (mul_right_cancel h).symm

omit [DecidableEq G] in
theorem intercalate_iff (x₀ x₁ y₀ y₁ : G) :
    (x₀*y₀=x₁*y₁ ∧ x₀*y₁=x₁*y₀) ↔
      let h := x₀⁻¹*x₁
      h*h=1 ∧ y₁=h*y₀ := by
  dsimp
  constructor
  · rintro ⟨hd,ho⟩
    have he : y₁=(x₀⁻¹*x₁)*y₀ := by
      calc
        y₁ = x₀⁻¹*(x₀*y₁) := by group
        _ = x₀⁻¹*(x₁*y₀) := by rw [ho]
        _ = _ := by group
    refine ⟨?_,he⟩
    have hh : y₀=(x₀⁻¹*x₁)*(x₀⁻¹*x₁)*y₀ := by
      calc
        y₀ = x₀⁻¹*(x₀*y₀) := by group
        _ = x₀⁻¹*(x₁*y₁) := by rw [hd]
        _ = _ := by rw [he]; group
    apply mul_right_cancel (b:=y₀)
    simpa only [one_mul] using hh.symm
  · rintro ⟨hh,he⟩
    constructor
    · rw [he]
      calc
        x₀*y₀ = x₀*1*y₀ := by simp
        _ = x₀*((x₀⁻¹*x₁)*(x₀⁻¹*x₁))*y₀ := by rw [hh]
        _ = _ := by group
    · rw [he]; group

omit [DecidableEq G] in
theorem anchored_reverse_iff (x y h : G) (hh : h*h=1) :
    (y*x=(h*y)*(x*h) ∧ (h*y)*x=y*(x*h)) ↔ Commute h (y*x) := by
  constructor
  · rintro ⟨_,ho⟩
    change h*(y*x)=(y*x)*h
    simpa [mul_assoc] using ho
  · intro hc
    have he : h*(y*x)=(y*x)*h := hc
    constructor
    · calc
        y*x = (y*x)*1 := by simp
        _ = (y*x)*(h*h) := by rw [hh]
        _ = ((y*x)*h)*h := by group
        _ = (h*(y*x))*h := by rw [he]
        _ = _ := by group
    · simpa [mul_assoc] using he

/-- The two ordered product words of a strict interior two-by-two law are
integer exactly for an involution-generated midpoint with commuting return. -/
theorem both_integral_iff (x₀ x₁ y₀ y₁ : G) (hx : x₀ ≠ x₁) (hy : y₀ ≠ y₁)
    (t : ℝ) (h0 : 0<t) (h1 : t<1) :
    (IntegralWord (forwardWord x₀ x₁ y₀ y₁ t) ∧ IntegralWord (reverseWord x₀ x₁ y₀ y₁ t)) ↔
    let h := x₀⁻¹*x₁
    h ≠ 1 ∧ h*h=1 ∧ y₁=h*y₀ ∧ Commute h (y₀*x₀) ∧ t=1/2 := by
  rw [forward_integral_iff _ _ _ _ hx hy t h0 h1,reverse_integral_iff _ _ _ _ hx hy t h0 h1]
  dsimp
  have hne : x₀⁻¹*x₁≠1 := by
    intro he
    apply hx
    calc x₀ = x₀*1 := by simp
         _ = x₀*(x₀⁻¹*x₁) := by rw [he]
         _ = x₁ := by group
  have he : x₀*(x₀⁻¹*x₁)=x₁ := by group
  constructor
  · rintro ⟨⟨hd,ho,ht⟩,⟨hrd,hro,_⟩⟩
    obtain ⟨hh,hy'⟩ := (intercalate_iff x₀ x₁ y₀ y₁).mp ⟨hd,ho⟩
    refine ⟨hne,hh,hy',?_,ht⟩
    apply (anchored_reverse_iff x₀ y₀ (x₀⁻¹*x₁) hh).mp
    rw [←hy',he]
    exact ⟨hrd,hro⟩
  · rintro ⟨_,hh,hy',hc,ht⟩
    obtain ⟨hd,ho⟩ := (intercalate_iff x₀ x₁ y₀ y₁).mpr ⟨hh,hy'⟩
    obtain ⟨hrd,hro⟩ := (anchored_reverse_iff x₀ y₀ (x₀⁻¹*x₁) hh).mpr hc
    rw [←hy',he] at hrd hro
    exact ⟨⟨hd,ho,ht⟩,⟨hrd,hro,ht⟩⟩


variable [Fintype G]

def rowSum (w : G × G → ℝ) (x : G) : ℝ := ∑ y : G, w (x,y)
def colSum (w : G × G → ℝ) (y : G) : ℝ := ∑ x : G, w (x,y)

omit [Group G] in
theorem real_left (w : G × G → ℝ) (x : G) :
    realPush Prod.fst w x=rowSum w x := by
  unfold realPush rowSum
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  simp

omit [Group G] in
theorem real_right (w : G × G → ℝ) (y : G) :
    realPush Prod.snd w y=colSum w y := by
  unfold realPush colSum
  rw [Fintype.sum_prod_type]
  simp

def rectangleLaw (x₀ x₁ y₀ y₁ : G) (t : ℝ) : G × G → ℝ :=
  word (x₀,y₀) (x₁,y₁) (x₀,y₁) (x₁,y₀) t

omit [Group G] [Fintype G] in
theorem rectangleLaw_nonneg (x₀ x₁ y₀ y₁ : G) (t : ℝ) (h0 : 0≤t) (h1 : t≤1) :
    ∀ p, 0≤rectangleLaw x₀ x₁ y₀ y₁ t p := by
  intro p
  unfold rectangleLaw word realDelta
  positivity

omit [Group G] in
theorem rectangleLaw_rows (x₀ x₁ y₀ y₁ : G) (t : ℝ) :
    realPush Prod.fst (rectangleLaw x₀ x₁ y₀ y₁ t)=realDelta x₀+realDelta x₁ := by
  unfold rectangleLaw
  rw [realPush_word]
  ext z
  unfold word
  simp only [Pi.add_apply]
  ring

omit [Group G] in
theorem rectangleLaw_cols (x₀ x₁ y₀ y₁ : G) (t : ℝ) :
    realPush Prod.snd (rectangleLaw x₀ x₁ y₀ y₁ t)=realDelta y₀+realDelta y₁ := by
  unfold rectangleLaw
  rw [realPush_word]
  ext z
  unfold word
  simp only [Pi.add_apply]
  ring

theorem rectangleLaw_forward (x₀ x₁ y₀ y₁ : G) (t : ℝ) :
    realPush (fun p : G × G => p.1*p.2) (rectangleLaw x₀ x₁ y₀ y₁ t)=forwardWord x₀ x₁ y₀ y₁ t := by
  unfold rectangleLaw forwardWord
  rw [realPush_word]

theorem rectangleLaw_reverse (x₀ x₁ y₀ y₁ : G) (t : ℝ) :
    realPush (fun p : G × G => p.2*p.1) (rectangleLaw x₀ x₁ y₀ y₁ t)=reverseWord x₀ x₁ y₀ y₁ t := by
  unfold rectangleLaw reverseWord
  rw [realPush_word]


omit [Group G] in
theorem sum_two_support (f : G → ℝ) (a b : G) (hab : a≠b)
    (hf : ∀ z, z≠a → z≠b → f z=0) :
    (∑ z : G, f z)=f a+f b := by
  have he : (∑ z ∈ ({a,b}:Finset G), f z)=∑ z : G, f z := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro z _ hz
    apply hf
    · intro h; apply hz; simp [h]
    · intro h; apply hz; simp [h]
  rw [← he]
  simp [hab]

omit [Group G] in
/-- A real nonnegative law with unit two-label marginals has exactly the
one-dimensional transportation form; this is not an assumed parameterization. -/
theorem rectangleLaw_of_marginals (w : G × G → ℝ) (hw : ∀ p, 0≤w p)
    (x₀ x₁ y₀ y₁ : G) (hx : x₀≠x₁) (hy : y₀≠y₁)
    (hr : realPush Prod.fst w=realDelta x₀+realDelta x₁)
    (hc : realPush Prod.snd w=realDelta y₀+realDelta y₁) :
    ∃ t : ℝ, 0≤t ∧ t≤1 ∧ w=rectangleLaw x₀ x₁ y₀ y₁ t ∧ t=w (x₀,y₀) := by
  have R (x : G) : rowSum w x=realDelta x₀ x+realDelta x₁ x := by
    rw [←real_left,hr]; rfl
  have C (y : G) : colSum w y=realDelta y₀ y+realDelta y₁ y := by
    rw [←real_right,hc]; rfl
  have lbR (x y : G) : w (x,y)≤rowSum w x := by
    unfold rowSum
    exact Finset.single_le_sum (fun b _ => hw (x,b)) (Finset.mem_univ y)
  have lbC (x y : G) : w (x,y)≤colSum w y := by
    unfold colSum
    exact Finset.single_le_sum (fun a _ => hw (a,y)) (Finset.mem_univ x)
  have zr (x y : G) (h0 : x≠x₀) (h1 : x≠x₁) : w (x,y)=0 := by
    have h := lbR x y
    rw [R] at h
    simp [realDelta,h0,h1] at h
    exact le_antisymm h (hw _)
  have zc (x y : G) (h0 : y≠y₀) (h1 : y≠y₁) : w (x,y)=0 := by
    have h := lbC x y
    rw [C] at h
    simp [realDelta,h0,h1] at h
    exact le_antisymm h (hw _)
  have rs (x : G) : rowSum w x=w (x,y₀)+w (x,y₁) :=
    sum_two_support _ _ _ hy (zc x)
  have cs (y : G) : colSum w y=w (x₀,y)+w (x₁,y) :=
    sum_two_support _ _ _ hx (fun x h0 h1 => zr x y h0 h1)
  have r₀ := R x₀
  have r₁ := R x₁
  have c₀ := C y₀
  rw [rs] at r₀ r₁
  rw [cs] at c₀
  simp [realDelta,hx,hy,Ne.symm hx] at r₀ r₁ c₀
  let t := w (x₀,y₀)
  have v01 : w (x₀,y₁)=1-t := by dsimp [t]; linarith
  have v10 : w (x₁,y₀)=1-t := by dsimp [t]; linarith
  have v11 : w (x₁,y₁)=t := by dsimp [t]; linarith
  refine ⟨t,hw _,?_,?_,rfl⟩
  · dsimp [t]; linarith [hw (x₀,y₁)]
  · ext p
    rcases p with ⟨x,y⟩
    by_cases ax : x=x₀
    · subst x
      by_cases ay : y=y₀
      · subst y; simp [rectangleLaw,word,realDelta,Prod.mk.injEq,hx,hy,t]
      · by_cases by' : y=y₁
        · subst y; simp [rectangleLaw,word,realDelta,Prod.mk.injEq,hx,Ne.symm hy,v01]
        · simp [rectangleLaw,word,realDelta,Prod.mk.injEq,ay,by',zc _ _ ay by']
    · by_cases bx : x=x₁
      · subst x
        by_cases ay : y=y₀
        · subst y; simp [rectangleLaw,word,realDelta,Prod.mk.injEq,Ne.symm hx,hy,v10]
        · by_cases by' : y=y₁
          · subst y; simp [rectangleLaw,word,realDelta,Prod.mk.injEq,Ne.symm hx,Ne.symm hy,v11]
          · simp [rectangleLaw,word,realDelta,Prod.mk.injEq,ay,by',zc _ _ ay by']
      · simp [rectangleLaw,word,realDelta,Prod.mk.injEq,ax,bx,zr _ _ ax bx]


def pair (x y : G) : G → ℤ := delta x + delta y

omit [Group G] in
theorem total_pair (x y : G) : (∑ g : G, pair x y g)=2 := by
  simp [pair,Finset.sum_add_distrib,total_delta]

omit [Group G] in
theorem moment_pair {A : Type*} [AddCommGroup A] (U : G → A) (x y : G) :
    moment U (pair x y)=U x+U y := by
  unfold pair moment
  simp only [Pi.add_apply,add_zsmul,Finset.sum_add_distrib]
  change moment U (delta x)+moment U (delta y)=_
  rw [moment_delta_generic,moment_delta_generic]

def twistedGroupProjection : Twisted G →* Abelianization G where
  toFun := fun x => Abelianization.of x.g
  map_one' := by change Abelianization.of (1:G)=1; simp
  map_mul' := by intro x y; rw [twisted_mul_g,map_mul]

def twistedProjection : TwistedAb G →+ Additive (Abelianization G) :=
  (Abelianization.lift (twistedGroupProjection (G:=G))).toAdditive

theorem projection_U (x : G) :
    twistedProjection (twistedU x)=Additive.ofMul (Abelianization.of x) := by
  change Abelianization.lift (twistedGroupProjection (G:=G)) (Abelianization.of (⟨x,0⟩ : Twisted G)) = Abelianization.of x
  rw [Abelianization.lift_apply_of]
  rfl

theorem projection_S (s : OrderWedge G) : twistedProjection (twistedS s)=0 := by
  change Abelianization.lift (twistedGroupProjection (G:=G)) (Abelianization.of (⟨(1:G),s⟩ : Twisted G)) = 1
  rw [Abelianization.lift_apply_of]
  change Abelianization.of (1:G)=1
  simp

def abWedge (y : G) : Abelianization G →* Multiplicative (OrderWedge G) :=
  Abelianization.lift ({
    toFun := fun x : G => Multiplicative.ofAdd (wedge x y)
    map_one' := by change wedge 1 y=0; simp
    map_mul' := by intro x z; change wedge (x*z) y=wedge x y+wedge z y; rw [wedge_mul_left]
  } : G →* Multiplicative (OrderWedge G))

theorem wedge_zero_of_abelianization (h y : G) (ha : Abelianization.of h=1) :
    wedge h y=0 := by
  have he := congrArg (abWedge y) ha
  rw [map_one] at he
  change Abelianization.lift _ (Abelianization.of h)=1 at he
  rw [Abelianization.lift_apply_of] at he
  exact he

/-- The scalar signed obstruction of the literal midpoint target. -/
theorem rectangle_omega (x y h : G) :
    omega twistedU twistedK (pair x (x*h)) (pair y (h*y))
      (pair (x*y) (x*(h*y))) (pair (y*x) ((h*y)*x)) =
      -twistedU h - twistedS (wedge x h) := by
  unfold omega
  simp only [moment_pair]
  have r₁ := twisted_order_relation (G:=G) x y
  have r₂ := twisted_order_relation (G:=G) x (h*y)
  have r₃ := twistedU_defect (G:=G) x h
  unfold OrderRelation defect at r₁ r₂
  unfold defect at r₃
  have p₁ : twistedU (x*y)-twistedK (x*y)+twistedK (y*x)=twistedU x+twistedU y := by
    calc
      _ = (twistedU (x*y)-twistedU x-twistedU y)-(twistedK (x*y)-twistedK (y*x))+twistedU x+twistedU y := by abel
      _ = _ := by rw [r₁]; abel
  have p₂ : twistedU (x*(h*y))-twistedK (x*(h*y))+twistedK ((h*y)*x)=twistedU x+twistedU (h*y) := by
    calc
      _ = (twistedU (x*(h*y))-twistedU x-twistedU (h*y))-(twistedK (x*(h*y))-twistedK ((h*y)*x))+twistedU x+twistedU (h*y) := by abel
      _ = _ := by rw [r₂]; abel
  calc
    _ = -(twistedU x+twistedU (x*h))-(twistedU y+twistedU (h*y))+
       (twistedU (x*y)-twistedK (x*y)+twistedK (y*x))+
       (twistedU (x*(h*y))-twistedK (x*(h*y))+twistedK ((h*y)*x)) := by abel
    _ = twistedU x-twistedU (x*h) := by rw [p₁,p₂]; abel
    _ = -(twistedU (x*h)-twistedU x-twistedU h)-twistedU h := by abel
    _ = _ := by rw [r₃]; abel

theorem rectangle_omega_zero_iff (x y h : G) :
    omega twistedU twistedK (pair x (x*h)) (pair y (h*y))
      (pair (x*y) (x*(h*y))) (pair (y*x) ((h*y)*x))=0 ↔ twistedU h=0 := by
  rw [rectangle_omega]
  constructor
  · intro hz
    have hp := congrArg (twistedProjection (G:=G)) hz
    rw [map_sub,map_neg,projection_U,projection_S,sub_zero,map_zero,neg_eq_zero] at hp
    have ha : Abelianization.of h=1 := hp
    rw [wedge_skew h x,wedge_zero_of_abelianization h x ha,neg_zero,map_zero,sub_zero,neg_eq_zero] at hz
    exact hz
  · intro hz
    have hp := congrArg (twistedProjection (G:=G)) hz
    rw [projection_U,map_zero] at hp
    have ha : Abelianization.of h=1 := hp
    rw [hz,wedge_skew h x,wedge_zero_of_abelianization h x ha]
    simp

theorem rectangle_class (x y h : G) :
    push classRep (pair (x*y) (x*(h*y))) =
      push classRep (pair (y*x) ((h*y)*x)) := by
  have e₁ : classRep (x*y)=classRep (y*x) := by
    apply classRep_eq; exact isConj_iff.mpr ⟨x⁻¹,by group⟩
  have e₂ : classRep (x*(h*y))=classRep ((h*y)*x) := by
    apply classRep_eq; exact isConj_iff.mpr ⟨x⁻¹,by group⟩
  unfold pair
  simp only [push_as_hom,map_add]
  simp only [← push_as_hom,push_delta,e₁,e₂]

/-- Literal four actual face marginals of the midpoint target admit an integer
signed law if and only if the involution's true twisted moment vanishes. -/
theorem actual_rectangle_signed_iff (x y h : G) :
    (∃ w : G × G → ℤ,
      (∀ z, faceMarginal anchor4 {0} (graphTable4 w) (slot4 0 z)=pair x (x*h) z) ∧
      (∀ z, faceMarginal anchor4 {1} (graphTable4 w) (slot4 1 z)=pair y (h*y) z) ∧
      (∀ z, faceMarginal anchor4 {2} (graphTable4 w) (slot4 2 z)=pair (x*y) (x*(h*y)) z) ∧
      (∀ z, faceMarginal anchor4 {3} (graphTable4 w) (slot4 3 z)=pair (y*x) ((h*y)*x) z)) ↔
      twistedU h=0 := by
  rw [actual_face4_complete_twisted]
  simp only [total_pair,true_and,rectangle_class,rectangle_omega_zero_iff]


omit [Group G] [Fintype G] in
theorem cast_pair (a b : G) :
    (fun z => (pair a b z : ℝ))=realDelta a+realDelta b := by
  ext z
  unfold pair delta realDelta
  simp only [Pi.add_apply,Int.cast_add]
  split <;> split <;> simp_all

omit [Fintype G] in
theorem forward_midpoint (x y h : G) (hh : h*h=1) :
    forwardWord x (x*h) y (h*y) (1/2)=
      (fun z => (pair (x*y) (x*(h*y)) z:ℝ)) := by
  have hd : (x*h)*(h*y)=x*y := by
    calc
      _ = x*(h*h)*y := by group
      _ = _ := by rw [hh]; simp
  have ho : (x*h)*y=x*(h*y) := by group
  rw [cast_pair]
  ext z
  simp only [forwardWord,word,hd,ho,Pi.add_apply]
  ring

omit [Fintype G] in
theorem reverse_midpoint (x y h : G) (hh : h*h=1) (hc : Commute h (y*x)) :
    reverseWord x (x*h) y (h*y) (1/2)=
      (fun z => (pair (y*x) ((h*y)*x) z:ℝ)) := by
  obtain ⟨hd,ho⟩ := (anchored_reverse_iff x y h hh).mpr hc
  rw [cast_pair]
  ext z
  simp only [reverseWord,word,←hd,←ho,Pi.add_apply]
  ring

/-- A real, nonnegative midpoint realizing every target marginal. -/
theorem rectangle_real_feasible (x y h : G) (hh : h*h=1) (hc : Commute h (y*x)) :
    ∃ v : G × G → ℝ, (∀ p, 0≤v p) ∧
      realPush Prod.fst v=(fun z => (pair x (x*h) z:ℝ)) ∧
      realPush Prod.snd v=(fun z => (pair y (h*y) z:ℝ)) ∧
      realPush (fun p : G × G => p.1*p.2) v=(fun z => (pair (x*y) (x*(h*y)) z:ℝ)) ∧
      realPush (fun p : G × G => p.2*p.1) v=(fun z => (pair (y*x) ((h*y)*x) z:ℝ)) := by
  refine ⟨rectangleLaw x (x*h) y (h*y) (1/2),rectangleLaw_nonneg _ _ _ _ _ (by norm_num) (by norm_num),?_,?_,?_,?_⟩
  · rw [rectangleLaw_rows,cast_pair]
  · rw [rectangleLaw_cols,cast_pair]
  · rw [rectangleLaw_forward,forward_midpoint _ _ _ hh]
  · rw [rectangleLaw_reverse,reverse_midpoint _ _ _ hh hc]

/-- The identical literal four integer marginals have no nonnegative integer
law. In fact the forward marginal already forces the unique real half law. -/
theorem actual_rectangle_no_nonnegative (x y h : G) (hne : h≠1) (hh : h*h=1) :
    ¬ ∃ w : G × G → ℤ, (∀ p, 0≤w p) ∧
      (∀ z, faceMarginal anchor4 {0} (graphTable4 w) (slot4 0 z)=pair x (x*h) z) ∧
      (∀ z, faceMarginal anchor4 {1} (graphTable4 w) (slot4 1 z)=pair y (h*y) z) ∧
      (∀ z, faceMarginal anchor4 {2} (graphTable4 w) (slot4 2 z)=pair (x*y) (x*(h*y)) z) ∧
      (∀ z, faceMarginal anchor4 {3} (graphTable4 w) (slot4 3 z)=pair (y*x) ((h*y)*x) z) := by
  rintro ⟨w,hw,ha,hb,hc,_⟩
  have ea : left w=pair x (x*h) := by funext z; rw [←face4_zero]; exact ha z
  have eb : right w=pair y (h*y) := by funext z; rw [←face4_one]; exact hb z
  have ec : product w=pair (x*y) (x*(h*y)) := by funext z; rw [←face4_two]; exact hc z
  let v : G × G → ℝ := fun p => (w p:ℝ)
  have hn : ∀ p, 0≤v p := by intro p; change (0:ℝ)≤(w p:ℝ); exact_mod_cast hw p
  have ar : realPush Prod.fst v=realDelta x+realDelta (x*h) := by
    rw [←cast_pair]
    funext z
    rw [realPush_cast]
    change (left w z:ℝ) = _
    rw [ea]
  have ac : realPush Prod.snd v=realDelta y+realDelta (h*y) := by
    rw [←cast_pair]
    funext z
    rw [realPush_cast]
    change (right w z:ℝ) = _
    rw [eb]
  have hx : x≠x*h := by intro he; apply hne; apply mul_left_cancel (a:=x); simpa using he.symm
  have hy : y≠h*y := by intro he; apply hne; apply mul_right_cancel (b:=y); simpa using he.symm
  obtain ⟨t,h0,h1,hv,ht⟩ := rectangleLaw_of_marginals v hn x (x*h) y (h*y) hx hy ar ac
  have hp : realPush (fun p : G × G => p.1*p.2) v=(fun z => (pair (x*y) (x*(h*y)) z:ℝ)) := by
    funext z
    rw [realPush_cast]
    change (product w z:ℝ) = _
    rw [ec]
  rw [hv,rectangleLaw_forward] at hp
  have hprod : x*y≠x*(h*y) := by intro he; exact hy (mul_left_cancel he)
  have hd : (x*h)*(h*y)=x*y := by
    calc
      _ = x*(h*h)*y := by group
      _ = _ := by rw [hh]; simp
  have ho : (x*h)*y=x*(h*y) := by group
  have hz := congrFun hp (x*y)
  simp [forwardWord,word,realDelta,hd,ho,pair,delta,hprod] at hz
  have he : t=1/2 := by linarith
  exact int_not_open_unit t (by rw [he]; norm_num) (by rw [he]; norm_num) (w (x,y)) ht.symm

/-- Genuine relative-lattice holes on every eligible involution rectangle:
real feasible, signed integer feasible exactly by twisted moment, and never
nonnegative integer feasible. -/
theorem actual_involution_hole (x y h : G) (hne : h≠1) (hh : h*h=1)
    (hc : Commute h (y*x)) (hu : twistedU h=0) :
    (∃ v : G × G → ℝ, (∀ p, 0≤v p) ∧
      realPush Prod.fst v=(fun z => (pair x (x*h) z:ℝ)) ∧
      realPush Prod.snd v=(fun z => (pair y (h*y) z:ℝ)) ∧
      realPush (fun p : G × G => p.1*p.2) v=(fun z => (pair (x*y) (x*(h*y)) z:ℝ)) ∧
      realPush (fun p : G × G => p.2*p.1) v=(fun z => (pair (y*x) ((h*y)*x) z:ℝ))) ∧
    (∃ w : G × G → ℤ,
      (∀ z, faceMarginal anchor4 {0} (graphTable4 w) (slot4 0 z)=pair x (x*h) z) ∧
      (∀ z, faceMarginal anchor4 {1} (graphTable4 w) (slot4 1 z)=pair y (h*y) z) ∧
      (∀ z, faceMarginal anchor4 {2} (graphTable4 w) (slot4 2 z)=pair (x*y) (x*(h*y)) z) ∧
      (∀ z, faceMarginal anchor4 {3} (graphTable4 w) (slot4 3 z)=pair (y*x) ((h*y)*x) z)) ∧
    (¬ ∃ w : G × G → ℤ, (∀ p, 0≤w p) ∧
      (∀ z, faceMarginal anchor4 {0} (graphTable4 w) (slot4 0 z)=pair x (x*h) z) ∧
      (∀ z, faceMarginal anchor4 {1} (graphTable4 w) (slot4 1 z)=pair y (h*y) z) ∧
      (∀ z, faceMarginal anchor4 {2} (graphTable4 w) (slot4 2 z)=pair (x*y) (x*(h*y)) z) ∧
      (∀ z, faceMarginal anchor4 {3} (graphTable4 w) (slot4 3 z)=pair (y*x) ((h*y)*x) z)) := by
  exact ⟨rectangle_real_feasible x y h hh hc,
    (actual_rectangle_signed_iff x y h).mpr hu,actual_rectangle_no_nonnegative x y h hne hh⟩

def RealReads (v : G × G → ℝ) (a b c d : G → ℤ) : Prop :=
    realPush Prod.fst v=(fun z => (a z:ℝ)) ∧
    realPush Prod.snd v=(fun z => (b z:ℝ)) ∧
    realPush (fun p : G × G => p.1*p.2) v=(fun z => (c z:ℝ)) ∧
    realPush (fun p : G × G => p.2*p.1) v=(fun z => (d z:ℝ))

def ActualReads (w : G × G → ℤ) (a b c d : G → ℤ) : Prop :=
    (∀ z, faceMarginal anchor4 {0} (graphTable4 w) (slot4 0 z)=a z) ∧
    (∀ z, faceMarginal anchor4 {1} (graphTable4 w) (slot4 1 z)=b z) ∧
    (∀ z, faceMarginal anchor4 {2} (graphTable4 w) (slot4 2 z)=c z) ∧
    (∀ z, faceMarginal anchor4 {3} (graphTable4 w) (slot4 3 z)=d z)

def RealFeasible (a b c d : G → ℤ) : Prop :=
  ∃ v : G × G → ℝ, (∀ p, 0≤v p) ∧ RealReads v a b c d

def SignedFeasible (a b c d : G → ℤ) : Prop :=
  ∃ w : G × G → ℤ, ActualReads w a b c d

def PositiveFeasible (a b c d : G → ℤ) : Prop :=
  ∃ w : G × G → ℤ, (∀ p, 0≤w p) ∧ ActualReads w a b c d

theorem actual_reads_of_cast (w : G × G → ℤ) (a b c d : G → ℤ)
    (hv : RealReads (fun p => (w p:ℝ)) a b c d) : ActualReads w a b c d := by
  rcases hv with ⟨ha,hb,hc,hd⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro z; rw [face4_zero]
    have h := congrFun ha z
    rw [realPush_cast] at h
    exact_mod_cast h
  · intro z; rw [face4_one]
    have h := congrFun hb z
    rw [realPush_cast] at h
    exact_mod_cast h
  · intro z; rw [face4_two]
    have h := congrFun hc z
    rw [realPush_cast] at h
    exact_mod_cast h
  · intro z; rw [face4_three]
    have h := congrFun hd z
    rw [realPush_cast] at h
    exact_mod_cast h

omit [Group G] [Fintype G] in
theorem endpoint_cast_zero (x₀ x₁ y₀ y₁ : G) :
    rectangleLaw x₀ x₁ y₀ y₁ 0=(fun p => (pair (x₀,y₁) (x₁,y₀) p:ℝ)) := by
  rw [cast_pair]
  ext p
  simp [rectangleLaw,word]

omit [Group G] [Fintype G] in
theorem endpoint_cast_one (x₀ x₁ y₀ y₁ : G) :
    rectangleLaw x₀ x₁ y₀ y₁ 1=(fun p => (pair (x₀,y₀) (x₁,y₁) p:ℝ)) := by
  rw [cast_pair]
  ext p
  simp [rectangleLaw,word]

omit [Group G] [Fintype G] in
theorem pair_nonnegative (u v : G × G) : ∀ p, 0≤pair u v p := by
  intro p
  unfold pair delta
  change 0 ≤ (if p=u then (1:ℤ) else 0)+(if p=v then 1 else 0)
  split <;> split <;> norm_num

/-- Complete degree-two relative-hole criterion on two distinct unit marginals.
There is no restriction on the two supplied integer product targets. -/
theorem exact_two_unit_hole (x₀ x₁ y₀ y₁ : G) (hx : x₀≠x₁) (hy : y₀≠y₁)
    (c d : G → ℤ) :
    (RealFeasible (pair x₀ x₁) (pair y₀ y₁) c d ∧
      SignedFeasible (pair x₀ x₁) (pair y₀ y₁) c d ∧
      ¬ PositiveFeasible (pair x₀ x₁) (pair y₀ y₁) c d) ↔
    ∃ h : G, h≠1 ∧ h*h=1 ∧ x₁=x₀*h ∧ y₁=h*y₀ ∧ Commute h (y₀*x₀) ∧
      c=pair (x₀*y₀) (x₀*(h*y₀)) ∧ d=pair (y₀*x₀) ((h*y₀)*x₀) ∧ twistedU h=0 := by
  constructor
  · rintro ⟨⟨v,hv,hr,hc,hd,he⟩,hs,hn⟩
    have hr' : realPush Prod.fst v=realDelta x₀+realDelta x₁ := by rw [hr,cast_pair]
    have hc' : realPush Prod.snd v=realDelta y₀+realDelta y₁ := by rw [hc,cast_pair]
    obtain ⟨t,h0,h1,ht,_⟩ := rectangleLaw_of_marginals v hv x₀ x₁ y₀ y₁ hx hy hr' hc'
    have t0 : t≠0 := by
      intro z
      apply hn
      rw [ht,z,endpoint_cast_zero] at hr hc hd he
      exact ⟨pair (x₀,y₁) (x₁,y₀),pair_nonnegative _ _,actual_reads_of_cast _ _ _ _ _ ⟨hr,hc,hd,he⟩⟩
    have t1 : t≠1 := by
      intro z
      apply hn
      rw [ht,z,endpoint_cast_one] at hr hc hd he
      exact ⟨pair (x₀,y₀) (x₁,y₁),pair_nonnegative _ _,actual_reads_of_cast _ _ _ _ _ ⟨hr,hc,hd,he⟩⟩
    rw [ht,rectangleLaw_forward] at hd
    rw [ht,rectangleLaw_reverse] at he
    have hf : IntegralWord (forwardWord x₀ x₁ y₀ y₁ t) := by intro z; exact ⟨c z,(congrFun hd z).symm⟩
    have hb : IntegralWord (reverseWord x₀ x₁ y₀ y₁ t) := by intro z; exact ⟨d z,(congrFun he z).symm⟩
    obtain ⟨hne,hh,hy',hcomm,ht'⟩ := (both_integral_iff x₀ x₁ y₀ y₁ hx hy t
      (lt_of_le_of_ne h0 (Ne.symm t0)) (lt_of_le_of_ne h1 t1)).mp ⟨hf,hb⟩
    let h := x₀⁻¹*x₁
    have hx' : x₁=x₀*h := by dsimp [h]; group
    refine ⟨h,hne,hh,hx',hy',hcomm,?_,?_,?_⟩
    · rw [hx',hy',ht',forward_midpoint _ _ _ hh] at hd
      funext z
      exact_mod_cast (congrFun hd z).symm
    · rw [hx',hy',ht',reverse_midpoint _ _ _ hh hcomm] at he
      funext z
      exact_mod_cast (congrFun he z).symm
    · have ec : c=pair (x₀*y₀) (x₀*(h*y₀)) := by
        rw [hx',hy',ht',forward_midpoint _ _ _ hh] at hd
        funext z
        exact_mod_cast (congrFun hd z).symm
      have ed : d=pair (y₀*x₀) ((h*y₀)*x₀) := by
        rw [hx',hy',ht',reverse_midpoint _ _ _ hh hcomm] at he
        funext z
        exact_mod_cast (congrFun he z).symm
      rw [hx',hy',ec,ed] at hs
      exact (actual_rectangle_signed_iff x₀ y₀ h).mp hs
  · rintro ⟨h,hne,hh,rfl,rfl,hcomm,rfl,rfl,hu⟩
    exact actual_involution_hole x₀ y₀ h hne hh hcomm hu


end
end D5.S3.Combinatorics.Probability.DegreeTwoOrderHoles
