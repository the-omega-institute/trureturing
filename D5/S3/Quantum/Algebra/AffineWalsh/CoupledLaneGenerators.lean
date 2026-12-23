/- GID: D5/S3/Quantum/Algebra/AffineWalsh/CoupledLaneGenerators
   generality: G
   mirror-B: D5/B/S3/Quantum/Algebra/AffineWalsh/CoupledLaneGenerators
   mirror-E: none(waiver:matrix-transformations)
   anchors: []
   utility: none
   digest: Closures and cardinalities for one affine shear or lane exchange -/

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Ring

namespace D5.S3.Quantum.Algebra.AffineWalsh.CoupledLaneGenerators

variable {ι K : Type*} [Field K]

private abbrev State (ι K : Type*) := K × K × (ι → K)

structure Parameters (ι K : Type*) where
  firstScale : K
  crossScale : K
  firstShift : K
  secondScale : K
  secondShift : K
  tailScale : ι → K
  tailShift : ι → K

def evaluate (p : Parameters ι K) : Function.End (State ι K) := fun x =>
  (p.firstScale * x.1 + p.crossScale * x.2.1 + p.firstShift,
   p.secondScale * x.2.1 + p.secondShift,
   fun i => p.tailScale i * x.2.2 i + p.tailShift i)

def shear : Function.End (State ι K) := fun x => (x.1 + x.2.1, x.2.1, x.2.2)

def diagonalMaps : Set (Function.End (State ι K)) :=
  {f | ∃ p : Parameters ι K, p.crossScale = 0 ∧ evaluate p = f}

private def product (p q : Parameters ι K) : Parameters ι K :=
  ⟨p.firstScale * q.firstScale, p.firstScale * q.crossScale + p.crossScale * q.secondScale,
   p.firstScale * q.firstShift + p.crossScale * q.secondShift + p.firstShift,
   p.secondScale * q.secondScale, p.secondScale * q.secondShift + p.secondShift,
   fun i => p.tailScale i * q.tailScale i,
   fun i => p.tailScale i * q.tailShift i + p.tailShift i⟩

private theorem evaluate_product (p q : Parameters ι K) :
    evaluate (product p q) = evaluate p * evaluate q := by
  funext x
  change evaluate (product p q) x = evaluate p (evaluate q x)
  apply Prod.ext
  · simp only [evaluate, product]
    ring
  · apply Prod.ext
    · simp only [evaluate, product]
      ring
    · funext i
      simp only [evaluate, product]
      ring

private def triangularMaps : Submonoid (Function.End (State ι K)) where
  carrier := Set.range evaluate
  one_mem' := ⟨⟨1, 0, 0, 1, 0, fun _ => 1, fun _ => 0⟩, by
    funext x
    change evaluate _ x = x
    simp [evaluate]⟩
  mul_mem' := by
    rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
    exact ⟨product p q, evaluate_product p q⟩

theorem shear_closure :
    Submonoid.closure (insert (shear : Function.End (State ι K)) diagonalMaps) =
      triangularMaps := by
  let T := Submonoid.closure (insert (shear : Function.End (State ι K)) diagonalMaps)
  change T = triangularMaps
  apply le_antisymm
  · apply Submonoid.closure_le.mpr
    rintro _ (rfl | ⟨p, -, rfl⟩)
    · refine ⟨⟨1, 1, 0, 1, 0, fun _ => 1, fun _ => 0⟩, ?_⟩
      funext x
      simp [evaluate, shear]
    · exact ⟨p, rfl⟩
  · rintro _ ⟨p, rfl⟩
    have diagonal (q : Parameters ι K) (hq : q.crossScale = 0) : evaluate q ∈ T :=
      Submonoid.subset_closure (Set.mem_insert_of_mem _ ⟨q, hq, rfl⟩)
    by_cases h : p.crossScale = 0
    · exact diagonal p h
    · let f : Parameters ι K :=
        ⟨p.firstScale, 0, 0, p.crossScale, 0, p.tailScale, p.tailShift⟩
      let g : Parameters ι K :=
        ⟨1, 0, p.firstShift, p.secondScale / p.crossScale, p.secondShift, fun _ => 1, fun _ => 0⟩
      have hs : shear ∈ T := Submonoid.subset_closure (Set.mem_insert _ _)
      have hm := T.mul_mem (diagonal g rfl) (T.mul_mem hs (diagonal f rfl))
      have he : evaluate g * (shear * evaluate f) = evaluate p := by
        funext x
        change evaluate g (shear (evaluate f x)) = evaluate p x
        simp [g, f, evaluate, shear]
        rw [← mul_assoc, div_mul_cancel₀ p.secondScale h]
      rwa [he] at hm



theorem evaluate_injective : Function.Injective (evaluate : Parameters ι K → _) := by
  rintro ⟨a,b,c,d,e,l,m⟩ ⟨a',b',c',d',e',l',m'⟩ h
  have h0 := congrFun h (0, 0, fun _ => 0)
  have h1 := congrFun h (1, 0, fun _ => 1)
  have h2 := congrFun h (0, 1, fun _ => 0)
  simp only [evaluate, mul_zero, mul_one, add_zero, zero_add, Prod.mk.injEq] at h0 h1 h2
  obtain ⟨rfl, rfl, hm⟩ := h0
  change m = m' at hm
  subst m'
  obtain ⟨ha, -, hl⟩ := h1
  obtain ⟨hb, hd, -⟩ := h2
  have hl' (i : ι) := congrFun hl i
  simp only [add_left_inj] at ha hb hd hl'
  have hL : l = l' := funext hl'
  cases hL
  cases ha
  cases hb
  cases hd
  rfl

private def paramCoords : Parameters ι K ≃ K × K × K × K × K × (ι → K) × (ι → K) where
  toFun p := (p.firstScale, p.crossScale, p.firstShift, p.secondScale, p.secondShift,
    p.tailScale, p.tailShift)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1,
    p.2.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem card_shear_closure [Fintype K] [Fintype ι]
    [Fintype (Submonoid.closure (insert (shear : Function.End (State ι K)) diagonalMaps))] :
    Fintype.card (Submonoid.closure (insert (shear : Function.End (State ι K)) diagonalMaps)) =
      Fintype.card K ^ (5 + 2 * Fintype.card ι) := by
  classical
  let T := Submonoid.closure (insert (shear : Function.End (State ι K)) diagonalMaps)
  have hSet : Set.range (evaluate : Parameters ι K → _) = (T : Set (Function.End (State ι K))) := by
    unfold T
    rw [shear_closure]
    rfl
  let e : Parameters ι K ≃ T := (Equiv.ofInjective _ evaluate_injective).trans (Set.equivOfEq hSet)
  have hCard := Fintype.card_congr (e.symm.trans paramCoords)
  rw [hCard]
  simp [Fintype.card_prod, pow_add, two_mul, pow_succ]
  ring




def exchange : Function.End (State ι K) := fun x => (x.2.1, x.1, x.2.2)

private def maybeExchange (b : Bool) : Function.End (State ι K) :=
  if b then exchange else 1

private def exchangeParameters (b : Bool) (p : Parameters ι K) : Parameters ι K :=
  if b then ⟨p.secondScale, 0, p.secondShift, p.firstScale, p.firstShift,
    p.tailScale, p.tailShift⟩ else p

private theorem exchangeParameters_cross (b : Bool) (p : Parameters ι K) (hp : p.crossScale = 0) :
    (exchangeParameters b p).crossScale = 0 := by
  cases b <;> simp [exchangeParameters, hp]

private theorem exchange_evaluate (b : Bool) (p : Parameters ι K) (hp : p.crossScale = 0) :
    maybeExchange b * evaluate p = evaluate (exchangeParameters b p) * maybeExchange b := by
  funext x
  change maybeExchange b (evaluate p x) = evaluate (exchangeParameters b p) (maybeExchange b x)
  cases b
  · rfl
  · simp [maybeExchange, exchangeParameters, exchange, evaluate, hp]

omit [Field K] in
private theorem exchange_mul (b c : Bool) :
    (maybeExchange b * maybeExchange c : Function.End (State ι K)) = maybeExchange (b ^^ c) := by
  cases b <;> cases c <;> rfl

private def diagonalThenExchange : Submonoid (Function.End (State ι K)) where
  carrier := {f | ∃ (p : Parameters ι K) (b : Bool), p.crossScale = 0 ∧
    evaluate p * maybeExchange b = f}
  one_mem' := ⟨⟨1, 0, 0, 1, 0, fun _ => 1, fun _ => 0⟩, false, rfl, by
    funext x
    change evaluate _ x = x
    simp [evaluate]⟩
  mul_mem' := by
    rintro _ _ ⟨p, b, hp, rfl⟩ ⟨q, c, hq, rfl⟩
    let q' := exchangeParameters b q
    have hq' : q'.crossScale = 0 := exchangeParameters_cross b q hq
    refine ⟨product p q', b ^^ c, ?_, ?_⟩
    · simp [product, hp, hq']
    · rw [evaluate_product, ← exchange_mul]
      change (evaluate p * evaluate q') * (maybeExchange b * maybeExchange c) = _
      rw [mul_assoc, ← mul_assoc (evaluate q'), ← exchange_evaluate b q hq]
      simp only [mul_assoc]

theorem exchange_closure :
    Submonoid.closure (insert (exchange : Function.End (State ι K)) diagonalMaps) =
      diagonalThenExchange := by
  let T := Submonoid.closure (insert (exchange : Function.End (State ι K)) diagonalMaps)
  change T = diagonalThenExchange
  apply le_antisymm
  · apply Submonoid.closure_le.mpr
    rintro _ (rfl | ⟨p, hp, rfl⟩)
    · refine ⟨⟨1, 0, 0, 1, 0, fun _ => 1, fun _ => 0⟩, true, rfl, ?_⟩
      funext x
      change evaluate _ (exchange x) = exchange x
      simp [evaluate]
    · refine ⟨p, false, hp, ?_⟩
      simp [maybeExchange]
  · rintro _ ⟨p, b, hp, rfl⟩
    apply T.mul_mem (Submonoid.subset_closure (Set.mem_insert_of_mem _ ⟨p, hp, rfl⟩))
    cases b
    · exact T.one_mem
    · exact Submonoid.subset_closure (Set.mem_insert _ _)



private abbrev DiagonalCoordinates (ι K : Type*) := K × K × K × K × (ι → K) × (ι → K)
private abbrev ConstantCoordinates (ι K : Type*) := K × K × (ι → K) × (ι → K)

private def diagParam (q : DiagonalCoordinates ι K) : Parameters ι K :=
  ⟨q.1, 0, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2⟩

private def diagFunc (q : DiagonalCoordinates ι K) : Function.End (State ι K) :=
  evaluate (diagParam q)

private def antiFunc (q : DiagonalCoordinates ι K) : Function.End (State ι K) :=
  diagFunc q * exchange

private def constFunc (q : ConstantCoordinates ι K) : Function.End (State ι K) :=
  diagFunc (0, q.1, 0, q.2.1, q.2.2.1, q.2.2.2)

private theorem diag_injective : Function.Injective (diagFunc : DiagonalCoordinates ι K → _) := by
  intro x y h
  obtain he := evaluate_injective h
  exact congrArg (fun p : Parameters ι K =>
    (p.firstScale,p.firstShift,p.secondScale,p.secondShift,p.tailScale,p.tailShift)) he

private theorem anti_injective : Function.Injective (antiFunc : DiagonalCoordinates ι K → _) := by
  intro x y h
  apply diag_injective
  funext z
  exact congrFun h (exchange z)

private theorem const_injective : Function.Injective (constFunc : ConstantCoordinates ι K → _) := by
  intro x y h
  obtain he := diag_injective h
  exact congrArg (fun p : DiagonalCoordinates ι K => (p.2.1,p.2.2.2.1,p.2.2.2.2.1,p.2.2.2.2.2)) he

private theorem exchange_union :
    (↑(diagonalThenExchange (ι := ι) (K := K)) : Set (Function.End (State ι K))) =
      Set.range diagFunc ∪ Set.range antiFunc := by
  ext f
  constructor
  · rintro ⟨⟨a,b,c,d,e,l,m⟩, s, hs, rfl⟩
    change b = 0 at hs
    subst b
    cases s
    · exact Or.inl ⟨(a,c,d,e,l,m), by simp [maybeExchange]; rfl⟩
    · exact Or.inr ⟨(a,c,d,e,l,m), rfl⟩
  · rintro (⟨q, rfl⟩ | ⟨q, rfl⟩)
    · exact ⟨diagParam q, false, rfl, by simp [diagFunc, maybeExchange]⟩
    · exact ⟨diagParam q, true, rfl, rfl⟩

private theorem antiFunc_apply (q : DiagonalCoordinates ι K) (x : State ι K) :
    antiFunc q x = diagFunc q (exchange x) := rfl

private theorem exchange_overlap :
    Set.range (diagFunc : DiagonalCoordinates ι K → _) ∩ Set.range antiFunc =
      Set.range constFunc := by
  ext f
  constructor
  · rintro ⟨⟨⟨a,c,d,e,l,m⟩, rfl⟩, ⟨⟨a',c',d',e',l',m'⟩, h⟩⟩
    have h0 := congrFun h (0,0,fun _ => 0)
    have h1 := congrFun h (1,0,fun _ => 0)
    have h2 := congrFun h (0,1,fun _ => 0)
    have h0' : c' = c ∧ e' = e := by
      simpa [antiFunc_apply, diagFunc, diagParam, evaluate, exchange, Prod.mk.injEq]
        using And.intro (congrArg Prod.fst h0) (congrArg (Prod.fst ∘ Prod.snd) h0)
    have ha : a = 0 := by
      have hfirst := congrArg Prod.fst h1
      simpa [antiFunc_apply, diagFunc, diagParam, evaluate, exchange, eq_comm (a := 0), h0'.1] using hfirst
    have hd : d = 0 := by
      have hsecond := congrArg (Prod.fst ∘ Prod.snd) h2
      simpa [antiFunc_apply, diagFunc, diagParam, evaluate, exchange, eq_comm (a := 0), h0'.2] using hsecond
    subst a
    subst d
    exact ⟨(c,e,l,m), rfl⟩
  · rintro ⟨⟨c,e,l,m⟩, rfl⟩
    refine ⟨⟨(0,c,0,e,l,m), rfl⟩, ⟨(0,c,0,e,l,m), ?_⟩⟩
    funext x
    change diagFunc (0,c,0,e,l,m) (exchange x) = constFunc (c,e,l,m) x
    simp [constFunc, diagFunc, diagParam, evaluate, exchange]

theorem ncard_exchange_closure [Fintype K] [Fintype ι] :
    (↑(Submonoid.closure (insert (exchange : Function.End (State ι K)) diagonalMaps)) :
      Set (Function.End (State ι K))).ncard =
      (2 * Fintype.card K ^ 2 - 1) * Fintype.card K ^ (2 + 2 * Fintype.card ι) := by
  classical
  rw [exchange_closure, exchange_union]
  have h := Set.ncard_union_add_ncard_inter
    (Set.range (diagFunc : DiagonalCoordinates ι K → _)) (Set.range antiFunc)
  rw [exchange_overlap, Set.ncard_range_of_injective diag_injective,
    Set.ncard_range_of_injective anti_injective, Set.ncard_range_of_injective const_injective] at h
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun] at h
  let q := Fintype.card K
  let n := Fintype.card ι
  let z := q ^ n
  change (Set.range (diagFunc : DiagonalCoordinates ι K → _) ∪ Set.range antiFunc).ncard +
      q * (q * (z * z)) = q * (q * (q * (q * (z * z)))) +
      q * (q * (q * (q * (z * z)))) at h
  have hPower : q ^ (2 + 2 * n) = q * (q * (z * z)) := by
    simp only [pow_add, mul_comm 2 n, pow_mul, pow_two, z]
    ring
  have hpos : 0 < q := Fintype.card_pos
  have h1 : 1 ≤ 2 * q ^ 2 := by
    have hp : 0 < 2 * q ^ 2 := by positivity
    omega
  let C := q * (q * (z * z))
  have hh : (Set.range (diagFunc : DiagonalCoordinates ι K → _) ∪ Set.range antiFunc).ncard + C = 2 * q ^ 2 * C := by
    rw [h]
    unfold C
    ring
  change _ = (2 * q ^ 2 - 1) * q ^ (2 + 2 * n)
  rw [hPower]
  change _ = (2 * q ^ 2 - 1) * C
  rw [Nat.sub_mul, one_mul]
  omega



private def diagonalMonoid : Submonoid (Function.End (State ι K)) where
  carrier := diagonalMaps
  one_mem' := ⟨⟨1, 0, 0, 1, 0, fun _ => 1, fun _ => 0⟩, rfl, by
    funext x
    change evaluate _ x = x
    simp [evaluate]⟩
  mul_mem' := by
    rintro _ _ ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
    exact ⟨product p q, by simp [product, hp, hq], evaluate_product p q⟩

private noncomputable def diagonalCoordsEquiv : DiagonalCoordinates ι K ≃ diagonalMonoid (ι := ι) (K := K) :=
  Equiv.ofBijective (fun v => ⟨diagFunc v, ⟨diagParam v, rfl, rfl⟩⟩) <| by
    constructor
    · intro a b h
      exact diag_injective (congrArg Subtype.val h)
    · rintro ⟨_, p, hp, rfl⟩
      refine ⟨(p.firstScale, p.firstShift, p.secondScale, p.secondShift, p.tailScale, p.tailShift), ?_⟩
      apply Subtype.ext
      unfold diagFunc diagParam
      cases p with
      | mk a c b d e l m =>
        change c = 0 at hp
        subst c
        rfl

private def shearEquiv : State ι K ≃ State ι K where
  toFun := shear
  invFun x := (x.1 - x.2.1, x.2.1, x.2.2)
  left_inv x := by simp [shear]
  right_inv x := by simp [shear]

private def conjugation (e : State ι K ≃ State ι K) :
    Function.End (State ι K) ≃* Function.End (State ι K) where
  toFun f := fun x => e (f (e.symm x))
  invFun f := fun x => e.symm (f (e x))
  left_inv f := by funext x; simp
  right_inv f := by funext x; simp
  map_mul' f g := by funext x; change e (f (g (e.symm x))) = e (f (e.symm (e (g (e.symm x))))); simp

def shearConjugate : Submonoid (Function.End (State ι K)) :=
  diagonalMonoid.map (conjugation shearEquiv).toMonoidHom

theorem shearConjugate_has_cross_lane_map :
    ∃ f ∈ shearConjugate (ι := ι) (K := K), f ∉ diagonalMaps := by
  let d : Function.End (State ι K) := evaluate ⟨0,0,0,1,0,fun _ => 1,fun _ => 0⟩
  let f := conjugation shearEquiv d
  refine ⟨f, ⟨d, ⟨_,rfl,rfl⟩, rfl⟩, ?_⟩
  rintro ⟨p, hp, h⟩
  have hz := congrArg (fun g : Function.End (State ι K) => (g (0,0,fun _ => 0)).1) h
  have ho := congrArg (fun g : Function.End (State ι K) => (g (0,1,fun _ => 0)).1) h
  have hfzero : (f (0,0,fun _ => 0)).1 = 0 := by
    change (shear (d (0 - 0,0,fun _ => 0))).1 = 0
    simp [shear, d, evaluate]
  have hfone : (f (0,1,fun _ => 0)).1 = 1 := by
    change (shear (d (0 - 1,1,fun _ => 0))).1 = 1
    simp [shear, d, evaluate]
  rw [hfzero] at hz
  rw [hfone] at ho
  simp [evaluate, hp] at hz ho
  exact zero_ne_one (hz.symm.trans ho)

/-- Conjugation by a shear gives coupled maps without adding any parameters. -/
theorem card_shearConjugate [Fintype K] [Fintype ι] :
    Nat.card (shearConjugate (ι := ι) (K := K)) =
      Fintype.card K ^ (4 + 2 * Fintype.card ι) := by
  let e := conjugation (shearEquiv (ι := ι) (K := K))
  let base := diagonalMonoid (ι := ι) (K := K)
  have he : Nat.card (base.map e.toMonoidHom) = Nat.card (DiagonalCoordinates ι K) :=
    Nat.card_congr ((e.submonoidMap base).symm.toEquiv.trans diagonalCoordsEquiv.symm)
  change Nat.card (base.map e.toMonoidHom) = _
  rw [he]
  simp only [DiagonalCoordinates, Nat.card_prod, Nat.card_fun, Nat.card_eq_fintype_card,
    pow_add, pow_mul, pow_succ, pow_zero, one_mul]
  ring

end D5.S3.Quantum.Algebra.AffineWalsh.CoupledLaneGenerators
