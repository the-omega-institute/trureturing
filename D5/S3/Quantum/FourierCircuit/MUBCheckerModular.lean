/- GID: D5/S3/Quantum/FourierCircuit/MUBCheckerModular
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/MUBCheckerModular
   mirror-E: none(waiver:exact-checkerboard-residuals)
   anchors: []
   utility: none
   digest: Exact coprimality of the literal signed checkerboard residual pairs by balanced-radix modular Bézout certificates. -/
import D5.S3.Quantum.FourierCircuit.MUBCheckerNorm
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Data.Int.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Algebra.Field.ZMod
namespace D5.S3.Quantum.FourierCircuit.MUBCheckerModular

open Polynomial Matrix
namespace CheckerElimination
noncomputable section
private def rowPoly {R : Type*} [Semiring R] (n : ℕ) (a b : R[X]) (i : Fin (n+n)) : R[X] :=
  if i.val < n then X^i.val*a else X^(i.val-n)*b
def coeffMatrix {R : Type*} [Semiring R] (n : ℕ) (a b : R[X]) :
    Matrix (Fin (n+n)) (Fin (n+n)) R :=
  fun i j => (rowPoly n a b i).coeff j.val
lemma coeffMatrix_map {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (n : ℕ) (a b : R[X]) :
    coeffMatrix n (a.map f) (b.map f) = f.mapMatrix (coeffMatrix n a b) := by
  ext i j
  change (rowPoly n (a.map f) (b.map f) i).coeff j.val = f ((rowPoly n a b i).coeff j.val)
  simp only [rowPoly]
  split_ifs <;> simp [← Polynomial.coeff_map, Polynomial.map_mul]
private lemma rowDegree {K : Type*} [Field K]
    {n : ℕ} {a b : K[X]} (ha : a.natDegree≤n) (hb : b.natDegree≤n) (i : Fin (n+n)) :
    (rowPoly n a b i).natDegree < n+n := by
  unfold rowPoly
  split_ifs with hi
  · exact lt_of_le_of_lt Polynomial.natDegree_mul_le (by rw [natDegree_X_pow]; omega)
  · have h := i.isLt
    exact lt_of_le_of_lt Polynomial.natDegree_mul_le (by rw [natDegree_X_pow]; omega)
private lemma rowMulVec {K : Type*} [Field K]
    {n : ℕ} {a b : K[X]} (ha : a.natDegree≤n) (hb : b.natDegree≤n) (i : Fin (n+n)) (x : K) :
    (coeffMatrix n a b *ᵥ fun j => x^j.val) i = (rowPoly n a b i).eval x := by
  rw [eval_eq_sum_range' (rowDegree ha hb i)]
  exact Fin.sum_univ_eq_sum_range (fun k => (rowPoly n a b i).coeff k * x ^ k) (n+n)
theorem no_common_root_of_mod_det
    {K F : Type*} [Field K] [CharZero K] [Field F] (φ : ℤ →+* F)
    {n : ℕ} (hn : 0<n) (a b : ℤ[X])
    (ha : (a.map (Int.castRingHom K)).natDegree ≤ n)
    (hb : (b.map (Int.castRingHom K)).natDegree ≤ n)
    (hmod : (coeffMatrix n (a.map φ) (b.map φ)).det ≠ 0)
    (x : K) : ¬ ((a.map (Int.castRingHom K)).eval x=0 ∧
        (b.map (Int.castRingHom K)).eval x=0) := by
  intro ⟨hx,hy⟩
  have hz : (coeffMatrix n a b).det ≠ 0 := by
    intro H
    apply hmod
    rw [coeffMatrix_map, ← RingHom.map_det, H, map_zero]
  have hm : (coeffMatrix n (a.map (Int.castRingHom K)) (b.map (Int.castRingHom K))).det ≠ 0 := by
    rw [coeffMatrix_map, ← RingHom.map_det]
    intro hz0
    apply hz
    have hz1 : ((coeffMatrix n a b).det : K) = 0 := hz0
    exact_mod_cast hz1
  have hInject := Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hm))
  let e : Fin (n+n) → K := fun j => x^j.val
  have h0 : coeffMatrix n (a.map (Int.castRingHom K)) (b.map (Int.castRingHom K)) *ᵥ e = 0 := by
    funext i
    rw [rowMulVec ha hb]
    simp only [rowPoly]
    split_ifs <;> simp [hx,hy]
  have he : e=0 := hInject (h0.trans (Matrix.mulVec_zero _).symm)
  have := congrFun he ⟨0,by omega⟩
  simp [e] at this


private def fromVec {F : Type*} [Field F] {n : ℕ} (u : Fin n → F) : F[X] :=
  ∑ i, monomial i.val (u i)
private lemma fromVec_degree {F : Type*} [Field F] {n : ℕ} (hn : 0<n) (u : Fin n → F) :
    (fromVec u).natDegree < n := by
  apply lt_of_le_of_lt (b:=n-1)
  · apply natDegree_sum_le_of_forall_le
    intro i _
    exact (natDegree_monomial_le _).trans (by have := i.isLt; omega)
  · omega
private lemma fromVec_coeff {F : Type*} [Field F] {n : ℕ} (u : Fin n → F) (i : Fin n) :
    (fromVec u).coeff i.val = u i := by
  simp only [fromVec,finsetSum_coeff,coeff_monomial]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h
    exact ite_eq_right (fun he => h (Fin.ext he))
  · simp
private lemma vecMul_poly {F : Type*} [Field F] {n : ℕ} (a b : F[X]) (v : Fin (n+n) → F)
    (j : Fin (n+n)) :
    (v ᵥ* coeffMatrix n a b) j =
      ((fromVec (fun i : Fin n => v (i.castAdd n))) * a +
       (fromVec (fun i : Fin n => v (i.natAdd n))) * b).coeff j.val := by
  rw [Matrix.vecMul_apply]
  unfold dotProduct
  rw [Fin.sum_univ_add]
  simp only [coeff_add,fromVec,Finset.sum_mul,finsetSum_coeff]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    change v (i.castAdd n)* (rowPoly n a b (i.castAdd n)).coeff j.val = _
    rw [rowPoly,Fin.val_castAdd,ite_eq_left i.isLt,← C_mul_X_pow_eq_monomial,mul_assoc,coeff_C_mul]
  · apply Finset.sum_congr rfl
    intro i _
    change v (i.natAdd n)* (rowPoly n a b (i.natAdd n)).coeff j.val = _
    rw [rowPoly,Fin.val_natAdd,ite_eq_right (by omega),Nat.add_sub_cancel_left,
      ← C_mul_X_pow_eq_monomial,mul_assoc,coeff_C_mul]
theorem det_ne_zero_of_coprime
    {F : Type*} [Field F] {n : ℕ} (hn : 0<n) (a b : F[X])
    (ha : a.natDegree=n) (hb : b.natDegree=n) (hc : IsCoprime a b) :
    (coeffMatrix n a b).det ≠ 0 := by
  apply isUnit_iff_ne_zero.mp
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.vecMul_injective_iff_isUnit.mp
  intro x y h
  let v := x-y
  have h0 : v ᵥ* coeffMatrix n a b = 0 := by
    dsimp [v]
    change x ᵥ* coeffMatrix n a b = y ᵥ* coeffMatrix n a b at h
    rw [Matrix.sub_vecMul,h,sub_self]
  let p := fromVec (fun i : Fin n => v (i.castAdd n))
  let q := fromVec (fun i : Fin n => v (i.natAdd n))
  have hp : p.natDegree<n := fromVec_degree hn _
  have hq : q.natDegree<n := fromVec_degree hn _
  have hsum : p*a+q*b=0 := by
    ext j
    by_cases hj : j<n+n
    · simpa only [p,q,vecMul_poly,Pi.zero_apply,coeff_zero] using congrFun h0 ⟨j,hj⟩
    · rw [coeff_add,coeff_zero,coeff_eq_zero_of_natDegree_lt (p:=p*a),
        coeff_eq_zero_of_natDegree_lt (p:=q*b),add_zero]
      · exact lt_of_le_of_lt natDegree_mul_le (by omega)
      · exact lt_of_le_of_lt natDegree_mul_le (by omega)
  have hnq : q=0 := by
    by_contra! hnq
    have he : q*b=-(p*a) := eq_neg_of_add_eq_zero_right hsum
    have hd : a ∣ q*b := by rw [he,dvd_neg,mul_comm]; exact dvd_mul_right _ _
    have hcq := natDegree_le_of_dvd (hc.dvd_of_dvd_mul_right hd) hnq
    omega
  have hnp : p=0 := by
    have hsum' : p*a=0 := by simpa [hnq] using hsum
    rcases mul_eq_zero.mp hsum' with hl|hr
    · exact hl
    · simp [hr] at ha
      omega
  have hv : v=0 := by
    funext i
    induction i using Fin.addCases with
    | left j => simpa [p, fromVec_coeff] using congrArg (fun w : F[X] => w.coeff j.val) hnp
    | right j => simpa [q, fromVec_coeff] using congrArg (fun w : F[X] => w.coeff j.val) hnq
  exact sub_eq_zero.mp hv


def arrayPoly (a : Array ℤ) : ℤ[X] :=
  ∑ i ∈ Finset.range a.size, monomial i a[i]!
lemma arrayPoly_coeff (a : Array ℤ) (k : ℕ) : (arrayPoly a).coeff k = a[k]! := by
  simp only [arrayPoly, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hk
  · rfl
  · rw [getElem!_neg a k (fun hi => hk (Finset.mem_range.mpr hi))]
    rfl
lemma arrayPoly_degree (a : Array ℤ) : (arrayPoly a).natDegree ≤ a.size-1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [arrayPoly_coeff, getElem!_neg _ _ (by omega)]
  rfl

lemma modDegree (p n : ℕ) (a : Array ℤ) (ha : a.size=n+1)
    (h : a[n]! % (p:ℤ) ≠ 0) :
    ((arrayPoly a).map (Int.castRingHom (ZMod p))).natDegree=n := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · exact natDegree_map_le.trans ((arrayPoly_degree a).trans (by omega))
  · rw [coeff_map,arrayPoly_coeff]
    intro hz
    have hz' : (a[n]! : ZMod p) = (0:ℤ) := by simpa using hz
    exact h (by simpa [Int.ModEq] using (ZMod.intCast_eq_intCast_iff _ _ _).mp hz')

end
end CheckerElimination
open Polynomial
namespace PackedPolynomial
theorem eq_zero_of_eval_of_coeff_small (B : ℤ) (hB : B ≠ 0)
    (p : ℤ[X]) (hc : ∀ n, (p.coeff n).natAbs < B.natAbs)
    (he : p.eval B=0) : p=0 := by
  generalize hk : p.natDegree = k
  induction k using Nat.strong_induction_on generalizing p with
  | h k ih =>
    have hs := congrArg (Polynomial.eval B) (X_mul_divX_add p)
    simp only [eval_add,eval_mul,eval_X,eval_C,he] at hs
    have hd : B ∣ p.coeff 0 := by
      use -(p.divX.eval B)
      rw [mul_neg]
      omega
    have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (hc 0)
    by_cases h : k=0
    · have hp : p.natDegree≤0 := by omega
      rw [eq_C_of_natDegree_le_zero hp,hz,C_0]
    · have hq : p.divX.natDegree < k := by rw [natDegree_divX_eq_natDegree_tsub_one,hk]; omega
      rw [hz, add_zero] at hs
      have he' : p.divX.eval B=0 := (mul_eq_zero.mp hs).resolve_left hB
      have hz' := ih _ hq p.divX (fun n => by simpa only [coeff_divX] using hc (n+1)) he' rfl
      simpa only [hz,hz',C_0,mul_zero,zero_add] using (X_mul_divX_add p).symm

def Small (a : ℤ[X]) (c : ℤ) : Prop := ∀ i, |a.coeff i|≤c
lemma Small.add {a b : ℤ[X]} {A B : ℤ} (ha : Small a A) (hb : Small b B) :
    Small (a+b) (A+B) := by
  intro i; rw [coeff_add]; exact (abs_add_le _ _).trans (add_le_add (ha i) (hb i))
lemma Small.sub {a b : ℤ[X]} {A B : ℤ} (ha : Small a A) (hb : Small b B) :
    Small (a-b) (A+B) := by simpa [sub_eq_add_neg] using ha.add (b:= -b) (fun i => by simpa using hb i : Small (-b) B)
lemma Small.one : Small (1:ℤ[X]) 1 := by
  intro i; by_cases hi : i=0 <;> simp [Polynomial.coeff_one,hi]
lemma Small.C_mul {a : ℤ[X]} {A : ℤ} (ha : Small a A) (q : ℤ) :
    Small (C q*a) (|q| * A) := by
  intro i; rw [coeff_C_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (ha i) (abs_nonneg q)

lemma Small.mul {a b : ℤ[X]} {A B : ℤ} (ha : Small a A) (hb : Small b B)
    (d : ℕ) (hd : a.natDegree+b.natDegree≤d) :
    Small (a*b) ((d+1:ℤ)*A*B) := by
  intro k
  have hA := (abs_nonneg (a.coeff 0)).trans (ha 0)
  have hB := (abs_nonneg (b.coeff 0)).trans (hb 0)
  by_cases hk : k≤d
  · rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => a.coeff i * b.coeff j) k]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _ ∈ Finset.range (k+1), A*B := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul]
        exact mul_le_mul (ha i) (hb (k-i)) (abs_nonneg _) hA
      _ = (k+1:ℤ)*A*B := by simp [mul_assoc]
      _ ≤ (d+1:ℤ)*A*B := by gcongr
  · rw [coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt (hd.trans_lt (by omega))),abs_zero]
    positivity

theorem packed_identity_of_small_difference (B : ℤ) (hB : 0<B)
    (p q : ℤ[X]) (M : ℤ) (hc : Small (p-q) M) (hm : M<B)
    (he : p.eval B=q.eval B) : p=q := by
  apply sub_eq_zero.mp
  apply eq_zero_of_eval_of_coeff_small B (ne_of_gt hB)
  · intro n
    have hh : |(p-q).coeff n| < |B| := (hc n).trans_lt (by simpa [abs_of_pos hB] using hm)
    rw [← Int.natCast_natAbs,← Int.natCast_natAbs] at hh
    exact_mod_cast hh
  · simp [he]


open CheckerElimination

def intHorner (b : ℤ) (xs : List ℤ) : ℤ := xs.foldr (fun c q => c+b*q) 0
lemma intHorner_sum (b : ℤ) (xs : List ℤ) :
    intHorner b xs = ∑ i ∈ Finset.range xs.length, xs[i]! * b^i := by
  induction xs with
  | nil => simp [intHorner]
  | cons a as ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    change a+b*intHorner b as = _
    rw [ih, Finset.mul_sum]
    simp only [List.getElem!_cons_zero,pow_zero,mul_one]
    rw [add_comm a]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hh : i<as.length := Finset.mem_range.mp hi
    rw [getElem!_pos as i hh, getElem!_pos (a::as) (i+1) (by simpa using hh)]
    simp [pow_succ,mul_assoc,mul_comm]
lemma arrayEval_horner (a : Array ℤ) (b : ℤ) :
    (arrayPoly a).eval b=intHorner b a.toList := by
  rw [intHorner_sum]
  simp [arrayPoly,eval_finsetSum,eval_monomial]
  apply Finset.sum_congr rfl
  intro i hi
  have h : i<a.size := Finset.mem_range.mp hi
  rw [getElem!_pos a i h]
  simp [getElem?_pos a i h]

lemma arraySmall_of_all (a : Array ℤ) (M : ℤ) (hM : 0≤M)
    (h : a.toList.all (fun z => decide (|z|≤M)) = true) :
    Small (arrayPoly a) M := by
  intro k
  rw [arrayPoly_coeff]
  by_cases hk : k<a.size
  · rw [getElem!_pos a k hk]
    exact of_decide_eq_true (List.all_eq_true.mp h _ (Array.getElem_mem_toList hk))
  · rw [getElem!_neg a k hk]
    simpa using hM

def modArray (p : ℕ) (a : Array ℤ) : Array ℤ := a.map (fun x => x % (p:ℤ))
lemma arrayPoly_map_mod (p : ℕ) (a : Array ℤ) :
    (arrayPoly (modArray p a)).map (Int.castRingHom (ZMod p)) =
      (arrayPoly a).map (Int.castRingHom (ZMod p)) := by
  apply Polynomial.ext
  intro i
  simp only [coeff_map,arrayPoly_coeff]
  by_cases hi : i<a.size
  · rw [getElem!_pos a i hi, getElem!_pos (modArray p a) i (by simpa [modArray] using hi)]
    simp [modArray, ZMod.intCast_mod]
  · rw [getElem!_neg a i hi,getElem!_neg (modArray p a) i (by simpa [modArray] using hi)]


theorem coprime_of_packed_eval (p : ℕ) (a b u v q : Array ℤ) (d : ℕ) (A Q B : ℤ)
    (hB : 0<B) (hA : 0≤A) (hQ : 0≤Q)
    (hl : a.size-1+(u.size-1) ≤ d) (hr : b.size-1+(v.size-1) ≤ d)
    (has : (modArray p a).toList.all (fun z=>decide (|z|≤A))=true)
    (hbs : (modArray p b).toList.all (fun z=>decide (|z|≤A))=true)
    (hus : u.toList.all (fun z=>decide (|z|≤A))=true)
    (hvs : v.toList.all (fun z=>decide (|z|≤A))=true)
    (hqs : q.toList.all (fun z=>decide (|z|≤Q))=true)
    (hbound : 2*(d+1:ℤ)*A*A+1+p*Q<B)
    (he : intHorner B (modArray p a).toList*intHorner B u.toList+
      intHorner B (modArray p b).toList*intHorner B v.toList=1+p*intHorner B q.toList) :
    IsCoprime ((arrayPoly a).map (Int.castRingHom (ZMod p)))
              ((arrayPoly b).map (Int.castRingHom (ZMod p))) := by
  let a' := arrayPoly (modArray p a)
  let b' := arrayPoly (modArray p b)
  let u' := arrayPoly u
  let v' := arrayPoly v
  let q' := arrayPoly q
  have ha' : Small a' A := arraySmall_of_all _ _ hA has
  have hb' : Small b' A := arraySmall_of_all _ _ hA hbs
  have hu' : Small u' A := arraySmall_of_all _ _ hA hus
  have hv' : Small v' A := arraySmall_of_all _ _ hA hvs
  have hq' : Small q' Q := arraySmall_of_all _ _ hQ hqs
  have hd {a c : Array ℤ} (h : a.size-1+(c.size-1)≤d) :
      (arrayPoly a).natDegree+(arrayPoly c).natDegree≤d :=
    (add_le_add (arrayPoly_degree _) (arrayPoly_degree _)).trans h
  have hleft := ha'.mul hu' d (hd (by simpa [modArray] using hl))
  have hright := hb'.mul hv' d (hd (by simpa [modArray] using hr))
  have hq'' := hq'.C_mul (p:ℤ)
  have hbound' : ((d+1:ℤ)*A*A + (d+1:ℤ)*A*A) + (1+|(p:ℤ)| * Q) < B := by
    rw [abs_of_nonneg (by positivity : (0:ℤ)≤p)]
    linarith only [hbound]
  have H : a'*u'+b'*v'=1+C (p:ℤ)*q' := by
    apply packed_identity_of_small_difference B hB _ _ _ (hleft.add hright |>.sub (Small.one.add hq'')) hbound'
    simp [a',b',u',v',q',arrayEval_horner,he]
  have H' := congrArg (Polynomial.map (Int.castRingHom (ZMod p))) H
  simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_one,Polynomial.map_C] at H'
  have hzero : (Int.castRingHom (ZMod p)) (p:ℤ)=0 := by simp
  rw [hzero,C_0,zero_mul,add_zero] at H'
  dsimp only [a',b'] at H'
  rw [arrayPoly_map_mod,arrayPoly_map_mod,mul_comm _ (u'.map _),mul_comm _ (v'.map _)] at H'
  exact ⟨_,_,H'⟩

#print axioms coprime_of_packed_eval
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
def a13 : Array ℤ := #[
1241245548544, 47313359732736, 863511764795392, 10016267461197824, 82648957620060160, 516745487672410112, 2600769467013136384,
11889802420038926336, 62150247102176821248, 419229720522535206912, 3078916903023541223424, 20909958522952744960000, 124973677010086604570624, 656630123720964535484416,
3062856256233961001320448, 12808758776263109823692800, 48383796599411707213119488, 165886431295958803869597696, 517460268657443611904311296, 1468464605108118056119959552, 3779853921785543413283160064,
8762100796341425911451451392, 18029555438485049145653395456, 31947548613395399100050972672, 45182525662759497298002734080, 37592955347040497245719087104, -39416937061246834656160899072, -274763148684449372853105554944,
-789609815555771931658948753920, -1676988744422631210319446558336, -2852619728336410537746818380032, -3809024728489229198443782242016, -3349013601236176383054579393423, 489209754269248957543850158128, 9977972010826182184516418590764,
26402546863964128599632174215104, 47937376080527841929363308800066, 67405758062861174075138288404584, 71456738754826439676921588602064, 43072583421702179137243223161704, -31461612390173659812237768269505, -152271594510751445036453224750752,
-296557751997643823019333774233544, -416639193972166887224188659916632, -450791914553516507676662220693102, -347019955041392067456586519510896, -91930490717319953486473044531132, 269464146748278478951476694381224, 636936614769185337965040457024971,
886109092610604365092047936852696, 917690511634817742017063182106688, 702991107046337403371388225327168, 302221637436058584644199680804604, -156130181061068963507015071398096, -526877260989469463968216689363744, -706269076814386411997713824537072,
-668985167416832788349617865741526, -468137331307334406521041960257120, -202177734860087466837622771377840, 31487151796720306754213765256432, 172864224383252937272265190871820, 211575664757213584852208537419008, 175431501942989396586687107697960,
107016756847507254931656844838256, 42302094744850587802418887973259, -67644379919985096946050834432, -18129508340105860954325431100724, -19471366396774100325194338166304, -13534414150284243634190232157230, -6975034515213449498289774848472,
-2620093713085012814286011052816, -612001965763180827544552399224, -34165207260295883189605254177, -4271771974558988060281747008, -50539294590544803706307882664, -42847353778409435224688025432, -2856141033484436760365538270,
28853488402941620126299132464, 37891295348122072424193220596, 30777087395212677770038099656, 18808616596268121506103725937, 9045050511651343450618890296, 3358667846643256008946005480, 843730400471130661898473952,
35340740521303174833864112, -101669368423514160993167104, -65963918009323917911635712, -24146545180719968748995584, -4446993713533069240467200, 1097744205189884618090496, 1471257482201045525895168,
836646682051365856518144, 357294146112360976756736, 128499609181958394216448, 40868085267247175696384, 11815218077636852973568, 3154532764436241514496, 782298518655485870080,
179556181722432798720, 37721911878777569280, 7138313615824650240, 1194003875590307840, 172832880521641984, 21124961666072576, 2114334603870208,
166108262825984, 9596701769728, 362387865600, 6710886400]

def b13 : Array ℤ := #[
6710886400, 362387865600, 9596701769728, 166108262825984, 2114334603870208, 21124961666072576, 172832880521641984,
1194003875590307840, 7138313615824650240, 37721911878777569280, 179556181722432798720, 782298518655485870080, 3154532764436241514496, 11815218077636852973568,
40868085267247175696384, 128499609181958394216448, 357294146112360976756736, 836646682051365856518144, 1471257482201045525895168, 1097744205189884618090496, -4446993713533069240467200,
-24146545180719968748995584, -65963918009323917911635712, -101669368423514160993167104, 35340740521303174833864112, 843730400471130661898473952, 3358667846643256008946005480, 9045050511651343450618890296,
18808616596268121506103725937, 30777087395212677770038099656, 37891295348122072424193220596, 28853488402941620126299132464, -2856141033484436760365538270, -42847353778409435224688025432, -50539294590544803706307882664,
-4271771974558988060281747008, -34165207260295883189605254177, -612001965763180827544552399224, -2620093713085012814286011052816, -6975034515213449498289774848472, -13534414150284243634190232157230, -19471366396774100325194338166304,
-18129508340105860954325431100724, -67644379919985096946050834432, 42302094744850587802418887973259, 107016756847507254931656844838256, 175431501942989396586687107697960, 211575664757213584852208537419008, 172864224383252937272265190871820,
31487151796720306754213765256432, -202177734860087466837622771377840, -468137331307334406521041960257120, -668985167416832788349617865741526, -706269076814386411997713824537072, -526877260989469463968216689363744, -156130181061068963507015071398096,
302221637436058584644199680804604, 702991107046337403371388225327168, 917690511634817742017063182106688, 886109092610604365092047936852696, 636936614769185337965040457024971, 269464146748278478951476694381224, -91930490717319953486473044531132,
-347019955041392067456586519510896, -450791914553516507676662220693102, -416639193972166887224188659916632, -296557751997643823019333774233544, -152271594510751445036453224750752, -31461612390173659812237768269505, 43072583421702179137243223161704,
71456738754826439676921588602064, 67405758062861174075138288404584, 47937376080527841929363308800066, 26402546863964128599632174215104, 9977972010826182184516418590764, 489209754269248957543850158128, -3349013601236176383054579393423,
-3809024728489229198443782242016, -2852619728336410537746818380032, -1676988744422631210319446558336, -789609815555771931658948753920, -274763148684449372853105554944, -39416937061246834656160899072, 37592955347040497245719087104,
45182525662759497298002734080, 31947548613395399100050972672, 18029555438485049145653395456, 8762100796341425911451451392, 3779853921785543413283160064, 1468464605108118056119959552, 517460268657443611904311296,
165886431295958803869597696, 48383796599411707213119488, 12808758776263109823692800, 3062856256233961001320448, 656630123720964535484416, 124973677010086604570624, 20909958522952744960000,
3078916903023541223424, 419229720522535206912, 62150247102176821248, 11889802420038926336, 2600769467013136384, 516745487672410112, 82648957620060160,
10016267461197824, 863511764795392, 47313359732736, 1241245548544]

def u13 : Array ℤ := #[
6, -1, -1, -3, 0, -4, -3,
-5, 3, 0, -2, 4, 2, 2,
-2, -4, -1, -2, 2, -1, 3,
1, -5, 0, -3, 3, 1, -4,
2, -4, -5, 6, -2, 1, -4,
4, -1, 3, 6, 1, 6, -5,
2, -5, 4, 5, 4, 1, 2,
4, 0, 4, 3, -6, 2, -5,
6, 3, 5, -3, 6, -3, -3,
-6, 1, -1, -5, -1, -2, -2,
2, -2, 2, -5, -6, 1, -6,
2, -6, -6, -1, -5, -2, 2,
-5, -4, 6, 4, -5, -2, -2,
-3, 6, 0, -5, -5, -6, 5,
6, 3, 0, 3, 0, 5, 6,
1, -2, -6]

def v13 : Array ℤ := #[
6, 4, 6, 4, -2, -1, -5,
2, 1, -1, 1, -6, -1, -3,
6, -6, 4, 0, 3, -3, 5,
2, 4, 0, 4, -6, 3, 2,
-1, -3, -2, 3, -4, -5, -2,
2, 3, -3, -2, 5, 4, -1,
5, 3, -4, -5, -3, 0, -6,
-5, -5, -4, -4, -3, 3, -5,
-6, 5, 4, 2, 1, -1, 1,
6, -5, 3, -3, -5, -1, 0,
4, 4, 1, -6, 5, -1, -6,
0, -4, 2, 2, 4, 0, 0,
-3, -4, -2, -2, -1, -5, -5,
5, 5, 3, 0, 4, -3, 3,
6, 6, 0, 3, 4, 2, -3,
-3, 1, -5]

def q13 : Array ℤ := #[
5, 9, 15, 16, 9, 9, 0,
-2, 0, 0, 3, -3, -8, 2,
1, -4, 5, 4, 2, -5, 8,
-1, 8, 6, 17, -1, 10, 8,
-4, -1, -10, -9, -26, -12, -2,
-14, 13, 4, 13, 4, 8, 9,
-6, 18, 1, 4, 5, -8, 3,
9, -16, 3, -14, 14, -9, 5,
-7, -4, -14, 7, 12, 13, 19,
30, 14, 3, 5, 2, -17, -1,
-23, 3, 5, 11, 18, -1, -8,
-26, -29, -28, 5, -6, -9, -3,
-5, 2, -26, 0, -17, -34, -20,
-27, -9, -37, -2, -7, -43, -54,
-22, -18, -3, -1, -13, -19, -22,
-10, 12, 9, -20, -25, -22, -39,
-1, -34, -59, -42, -38, -20, -34,
-9, -40, -25, -26, -1, 6, -15,
9, -7, -2, -17, -7, -31, -54,
-16, -55, -10, -39, -20, -23, -14,
-4, -14, 20, -14, 2, 5, 6,
5, -10, -34, -34, -18, -25, 8,
-25, -35, -17, -33, -1, -13, -17,
-25, 3, 7, 16, 16, -12, -32,
-28, -23, -25, -17, -26, -18, -8,
-11, -12, -13, -16, -28, -13, -7,
-11, 0, 2, 12, 0, 4, -2,
-9, -5, 8, 10, -1, 7, -6,
0, 9, 15, 12, 8, 9, 11,
19, 19, 21, 14, 1, 5, 8,
-1, -1, -5, -8, -7, -5]
theorem actual_coprime13 : IsCoprime ((arrayPoly a13).map (Int.castRingHom (ZMod 13)))
                                     ((arrayPoly b13).map (Int.castRingHom (ZMod 13))) := by
  apply coprime_of_packed_eval 13 a13 b13 u13 v13 q13 215 12 59 1000000
  all_goals decide +kernel

private theorem lead13_a : a13[108]! % (13:ℤ) ≠ 0 := by decide +kernel
private theorem lead13_b : b13[108]! % (13:ℤ) ≠ 0 := by decide +kernel

theorem actual_no_common13 {K : Type*} [Field K] [CharZero K] (x : K) :
    ¬ (((arrayPoly a13).map (Int.castRingHom K)).eval x = 0 ∧
       ((arrayPoly b13).map (Int.castRingHom K)).eval x = 0) := by
  let _ : Fact (Nat.Prime 13) := ⟨by decide⟩
  apply no_common_root_of_mod_det (Int.castRingHom (ZMod 13)) (n:=108)
  · decide
  · exact natDegree_map_le.trans ((arrayPoly_degree a13).trans (by decide +kernel))
  · exact natDegree_map_le.trans ((arrayPoly_degree b13).trans (by decide +kernel))
  · exact det_ne_zero_of_coprime (by decide) _ _ (modDegree 13 108 a13 (by decide +kernel) lead13_a)
      (modDegree 13 108 b13 (by decide +kernel) lead13_b) actual_coprime13

#print axioms actual_no_common13

def a23 : Array ℤ := #[
1241245548544, 81776177315840, 2621733936824320, 54563616715702272, 829699299750182912, 9836439274310860800, 94736045972501037056,
762564128644387569664, 5237391749357173211136, 31178106910822790856704, 162847643699111360724992, 753511990727612911583232, 3112280636426346613964800, 11543026259217235723681792,
38612627133334924761759744, 116836267148546563094085632, 320200806552764417463156736, 794201578625809444539727872, 1776204831113012316299853824, 3551275921756808762347618304, 6233841382884006417375952896,
9222152467222772288559677440, 10215726982313532358422888448, 3930072061365757422222041088, -18823283144046803481443488768, -70273029639630992599246972928, -161045540971940915918835351552, -290088189329945151200534944256,
-429587135099567898481908149760, -509412104139659262571600980352, -410684320576030583745259851008, 18669123988119004303003745504, 915773494443083302620019986225, 2321969581453242597334026469752, 4087001728542362528376686183172,
5795102112053077123147449257472, 6760369092180773183645634297906, 6131094866091535126624781248056, 3112990645396298092549378316352, -2724270203395949643619552443288, -11138756515289108530503859074657, -21015154563402404892417624462312,
-30373496098785764099013551529696, -36646089582848739704524636940856, -37206913722009182811018127782270, -30053312211560523516935757445920, -14471187000029277738728837617932, 8511652444607627516410699461960, 36046036204595155459908962948427,
63825669159524112085010158684848, 86839111907201151916858972539144, 100339260151763825520646025580960, 100802261243425624077318853811820, 86666662057757766961112368359120, 58720694416930973370071269250496, 20095073426624074469323214819280,
-24120965932321835676005767999830, -67598527155234711648406423229136, -103762849574253985903529968825728, -126952407603292022491929418361232, -133547584755495849010091915601684, -122795596870842171951496991637600, -97059224635932072588363278407800,
-61339740570841459031442304940496, -22145208490457347587765797841141, 13995156974820047405934649657560, 41939214685785342386985279590868, 58863891921806162404319386499616, 64502974020447359524240716922146, 60718232881860782714349464083128,
50636607998379451922872721412768, 37677334235970999270276963305928, 24756603483726274249623129157887, 13834336241154726665556775878840, 5823100073100055640221044741888, 769351898159399798873758121736, -1830910973396413330298315314734,
-2710076417343826287488584475328, -2583502013110463260918809259548, -2011013405633556292909376361048, -1354532253458303211697563327567, -799915065450413250167028497152, -408121127692668750461244917888, -169109010209660251503830318848,
-43850980578644339980621088640, 9770510479413224305725199360, 24989497800997065538139034624, 23387950839929923277664612352, 16750086142503026828440318976, 10311563045872940192892813312, 5683431060783194854395412480,
2856953823465350141127098368, 1322127684238844983192879104, 566013964682990480425484288, 224672799713668959299698688, 82739879040909521071374336, 28254386187415099866480640, 8933715469604061597138944,
2609616941657975376838656, 702119215949858492907520, 173331152279228561489920, 39077085030574574272512, 7998781653938100764672, 1475934116770205401088, 243313977354325327872,
35432367552804683776, 4491429519709700096, 485961277366075392, 43673699219406848, 3132319648972800, 168190919311360, 6012954214400,
107374182400]

def b23 : Array ℤ := #[
107374182400, 6012954214400, 168190919311360, 3132319648972800, 43673699219406848, 485961277366075392, 4491429519709700096,
35432367552804683776, 243313977354325327872, 1475934116770205401088, 7998781653938100764672, 39077085030574574272512, 173331152279228561489920, 702119215949858492907520,
2609616941657975376838656, 8933715469604061597138944, 28254386187415099866480640, 82739879040909521071374336, 224672799713668959299698688, 566013964682990480425484288, 1322127684238844983192879104,
2856953823465350141127098368, 5683431060783194854395412480, 10311563045872940192892813312, 16750086142503026828440318976, 23387950839929923277664612352, 24989497800997065538139034624, 9770510479413224305725199360,
-43850980578644339980621088640, -169109010209660251503830318848, -408121127692668750461244917888, -799915065450413250167028497152, -1354532253458303211697563327567, -2011013405633556292909376361048, -2583502013110463260918809259548,
-2710076417343826287488584475328, -1830910973396413330298315314734, 769351898159399798873758121736, 5823100073100055640221044741888, 13834336241154726665556775878840, 24756603483726274249623129157887, 37677334235970999270276963305928,
50636607998379451922872721412768, 60718232881860782714349464083128, 64502974020447359524240716922146, 58863891921806162404319386499616, 41939214685785342386985279590868, 13995156974820047405934649657560, -22145208490457347587765797841141,
-61339740570841459031442304940496, -97059224635932072588363278407800, -122795596870842171951496991637600, -133547584755495849010091915601684, -126952407603292022491929418361232, -103762849574253985903529968825728, -67598527155234711648406423229136,
-24120965932321835676005767999830, 20095073426624074469323214819280, 58720694416930973370071269250496, 86666662057757766961112368359120, 100802261243425624077318853811820, 100339260151763825520646025580960, 86839111907201151916858972539144,
63825669159524112085010158684848, 36046036204595155459908962948427, 8511652444607627516410699461960, -14471187000029277738728837617932, -30053312211560523516935757445920, -37206913722009182811018127782270, -36646089582848739704524636940856,
-30373496098785764099013551529696, -21015154563402404892417624462312, -11138756515289108530503859074657, -2724270203395949643619552443288, 3112990645396298092549378316352, 6131094866091535126624781248056, 6760369092180773183645634297906,
5795102112053077123147449257472, 4087001728542362528376686183172, 2321969581453242597334026469752, 915773494443083302620019986225, 18669123988119004303003745504, -410684320576030583745259851008, -509412104139659262571600980352,
-429587135099567898481908149760, -290088189329945151200534944256, -161045540971940915918835351552, -70273029639630992599246972928, -18823283144046803481443488768, 3930072061365757422222041088, 10215726982313532358422888448,
9222152467222772288559677440, 6233841382884006417375952896, 3551275921756808762347618304, 1776204831113012316299853824, 794201578625809444539727872, 320200806552764417463156736, 116836267148546563094085632,
38612627133334924761759744, 11543026259217235723681792, 3112280636426346613964800, 753511990727612911583232, 162847643699111360724992, 31178106910822790856704, 5237391749357173211136,
762564128644387569664, 94736045972501037056, 9836439274310860800, 829699299750182912, 54563616715702272, 2621733936824320, 81776177315840,
1241245548544]

def u23 : Array ℤ := #[
6, -5, 11, -8, 3, 11, 5,
3, 9, 1, -9, -4, -2, 11,
3, 11, 0, 5, -2, -11, -2,
-5, 2, 6, 0, 5, 3, 8,
5, 9, 10, 0, -2, 4, 8,
-11, -2, 9, 5, 7, -11, -1,
-10, 0, -8, 8, -11, -3, -8,
10, 3, 9, 7, 0, -2, 4,
-6, 8, 9, 3, -5, -7, -4,
6, -8, -6, -6, 8, 11, 0,
-10, 0, 1, -6, -8, 6, -4,
-11, 11, -8, -6, 8, -7, 2,
-3, -11, 1, -1, 8, 9, -2,
-6, 1, -7, -6, 11, -7, -3,
1, 10, 7, 9, -10, -7, 0,
-8, 7, -7, -7, -6, -3, -7]

def v23 : Array ℤ := #[
8, -1, -1, 0, 6, 3, 9,
-3, 5, -7, 4, 9, 0, -3,
4, 3, 0, 11, 9, 9, -7,
11, -8, 2, 0, 4, 5, -2,
-1, -3, -2, 5, 1, -8, -3,
-9, 11, 4, 9, -1, -6, -2,
7, -4, 3, -2, 7, 10, 9,
-10, 8, 9, 10, 1, -8, -4,
11, 2, -8, 9, 0, 0, -3,
0, 5, 5, 3, -2, -8, -11,
-5, 10, -5, -6, 7, 2, -4,
-2, 9, 10, 6, 9, 0, -10,
7, -3, 1, 6, 3, 1, -2,
10, -3, 4, 3, 3, -3, -9,
5, -11, 9, -1, 10, -5, 11,
5, 10, -5, 8, -2, -3, -6]

def q23 : Array ℤ := #[
5, 5, 6, 10, 1, 28, 16,
17, 26, 37, 20, 17, 17, 14,
28, 34, 49, 32, 48, 35, 43,
37, 67, 45, 27, 39, 69, 59,
74, 78, 76, 83, 66, 73, 76,
79, 42, 58, 54, 64, 61, 89,
91, 65, 37, 43, 104, 72, 86,
52, 47, 90, 94, 115, 103, 127,
110, 87, 90, 96, 55, 112, 84,
108, 59, 32, 96, 126, 91, 111,
57, 63, 104, 70, 54, 70, 115,
66, 79, 89, 33, 82, 87, 105,
68, 83, 56, 124, 87, 140, 102,
72, 123, 77, 65, 112, 84, 89,
113, 105, 92, 116, 100, 77, 114,
81, 85, 56, 83, 111, 92, 66,
64, 112, 37, 111, 105, 60, 64,
78, 33, 53, 106, 33, 71, 35,
76, 33, 55, 71, 81, 48, 50,
67, 44, 38, 40, -2, 20, 43,
30, 10, 27, -2, 31, 60, 28,
18, -15, 5, 23, -21, -8, 35,
22, 8, -8, 10, 13, 89, 51,
-15, 27, 9, 2, 11, -11, -42,
-19, -16, 22, 15, -9, 18, 0,
-6, 45, -14, -12, -24, -20, -52,
11, 14, -25, 11, 9, 7, 15,
20, 34, 15, -14, -2, -14, -10,
48, -5, 10, -4, 24, -10, 26,
3, -21, -34, -9, -4, -4, -7,
-20, -4, -8, 5, -2, 0, -3,
5, -19, -14, -6, -8, -11, -5]
theorem actual_coprime23 : IsCoprime ((arrayPoly a23).map (Int.castRingHom (ZMod 23)))
                                     ((arrayPoly b23).map (Int.castRingHom (ZMod 23))) := by
  apply coprime_of_packed_eval 23 a23 b23 u23 v23 q23 223 22 140 1000000
  all_goals decide +kernel

private theorem lead23_a : a23[112]! % (23:ℤ) ≠ 0 := by decide +kernel
private theorem lead23_b : b23[112]! % (23:ℤ) ≠ 0 := by decide +kernel

theorem actual_no_common23 {K : Type*} [Field K] [CharZero K] (x : K) :
    ¬ (((arrayPoly a23).map (Int.castRingHom K)).eval x = 0 ∧
       ((arrayPoly b23).map (Int.castRingHom K)).eval x = 0) := by
  let _ : Fact (Nat.Prime 23) := ⟨by decide⟩
  apply no_common_root_of_mod_det (Int.castRingHom (ZMod 23)) (n:=112)
  · decide
  · exact natDegree_map_le.trans ((arrayPoly_degree a23).trans (by decide +kernel))
  · exact natDegree_map_le.trans ((arrayPoly_degree b23).trans (by decide +kernel))
  · exact det_ne_zero_of_coprime (by decide) _ _ (modDegree 23 112 a23 (by decide +kernel) lead23_a)
      (modDegree 23 112 b23 (by decide +kernel) lead23_b) actual_coprime23

#print axioms actual_no_common23



inductive Expr where
  | con (z : ℤ)
  | x
  | data (a : Array ℤ) (w : ℤ) (nonneg : 0≤w) (ok : a.toList.all (fun z=>decide (|z|≤w))=true)
  | add (a b : Expr)
  | sub (a b : Expr)
  | mul (a b : Expr)

def Expr.cost : Expr → (ℕ × ℤ)
  | .con z => (0,|z|)
  | .x => (1,1)
  | .data a w _ _ => (a.size-1,w)
  | .add a b | .sub a b => (max a.cost.1 b.cost.1,a.cost.2+b.cost.2)
  | .mul a b => (a.cost.1+b.cost.1,((a.cost.1+b.cost.1:ℕ)+1:ℤ)*a.cost.2*b.cost.2)

noncomputable def Expr.poly : Expr → ℤ[X]
  | .con z => C z
  | .x => X
  | .data a _ _ _ => arrayPoly a
  | .add a b => a.poly+b.poly
  | .sub a b => a.poly-b.poly
  | .mul a b => a.poly*b.poly

def Expr.eval (B : ℤ) : Expr → ℤ
  | .con z => z
  | .x => B
  | .data a _ _ _ => intHorner B a.toList
  | .add a b => a.eval B + b.eval B
  | .sub a b => a.eval B - b.eval B
  | .mul a b => a.eval B * b.eval B

theorem Expr.bounds (e : Expr) : e.poly.natDegree≤e.cost.1 ∧ Small e.poly e.cost.2 := by
  induction e with
  | con z =>
    refine ⟨by simp [Expr.poly,Expr.cost],?_⟩
    intro i
    change |(C z).coeff i|≤|z|
    rw [coeff_C]
    split <;> simp
  | x =>
    refine ⟨by simp [Expr.poly,Expr.cost],?_⟩
    intro i
    by_cases hi : 1=i <;> simp [Expr.poly,Expr.cost,coeff_X,hi]
  | data a w hn h =>
    exact ⟨arrayPoly_degree a,arraySmall_of_all a w hn h⟩
  | add a b ha hb =>
    exact ⟨(natDegree_add_le _ _).trans (max_le_max ha.1 hb.1),ha.2.add hb.2⟩
  | sub a b ha hb =>
    exact ⟨(natDegree_sub_le _ _).trans (max_le_max ha.1 hb.1),ha.2.sub hb.2⟩
  | mul a b ha hb =>
    exact ⟨natDegree_mul_le.trans (add_le_add ha.1 hb.1),ha.2.mul hb.2 _ (add_le_add ha.1 hb.1)⟩

theorem Expr.eval_sound (B : ℤ) (e : Expr) : e.poly.eval B = e.eval B := by
  induction e with
  | con z => simp [Expr.poly,Expr.eval]
  | x => simp [Expr.poly,Expr.eval]
  | data a w hn h => exact arrayEval_horner a B
  | add a b ha hb => simp [Expr.poly,Expr.eval,ha,hb]
  | sub a b ha hb => simp [Expr.poly,Expr.eval,ha,hb]
  | mul a b ha hb => simp [Expr.poly,Expr.eval,ha,hb]

theorem Expr.packed (a b : Expr) (B : ℤ) (hB : 0<B)
    (hw : a.cost.2+b.cost.2<B) (he : a.eval B=b.eval B) : a.poly=b.poly := by
  apply packed_identity_of_small_difference B hB _ _ _ (a.bounds.2.sub b.bounds.2) hw
  simpa only [Expr.eval_sound]

#print axioms Expr.packed

infixl:65 " +. " => Expr.add
infixl:65 " -. " => Expr.sub
infixl:70 " *. " => Expr.mul

def Expr.pow (a : Expr) : ℕ → Expr
  | 0 => .con 1
  | n+1 => a.pow n *. a

infixr:80 " ^. " => Expr.pow

private def con := Expr.con
private def chart (m : ℤ) (j : ℕ) : Expr :=
  let r := Expr.x
  let R := r^.2 +. r +. con 1
  let A (i : ℕ) := if i=0 then con 3 *. r^.2 else if i=1 then con 3 *. r^.2 *. (r+.con 1)^.2 else con 3 *. (r+.con 1)^.2
  let C (i : ℕ) := if i=0 then con (3*m) *. r *. (r+.con 1) else if i=1 then con (3*m) *. r^.2 *. (r+.con 1) else con (-3*m) *. r *. (r+.con 1)^.2
  let G (i : ℕ) := con 2 *. R^.2 +. C i
  let Hn (i : ℕ) := con 2 *. R *. (A i+.C i)
  let V (i : ℕ) := con 2 *. A i *. (G i)^.2 -. (Hn i)^.2
  let i := (j+1)%3
  let l := (j+2)%3
  let u := Hn i
  let v := Hn l
  let w := Hn j
  let vi := V i
  let y := V l
  let z := V j
  let H := G i *. G l -. G j *. (G i +. G l)
  let t := con 4 *. (G j)^.2 *. G i *. G l -. H^.2
  let a := v *. (w^.2 -. z)
  let b := u *. (w^.2 -. z)
  let c := con (-2) *. w *. u *. v
  let e := con 2 *. w
  let M := (u^.2 +. vi) *. (v^.2 +. y) *. (w^.2 +. z)^.2
  let K := (H^.2 +. t)^.2
  let d := K *. (a^.2 *. vi +. b^.2 *. y +. c^.2 *. z +. e^.2 *. vi *. y *. z) -. con 4 *. H^.2 *. t *. M
  let a' := con 2 *. K *. (a *. b +. c *. e *. z)
  let b' := con 2 *. K *. (a *. c +. b *. e *. y)
  let c' := con 2 *. K *. (b *. c +. a *. e *. vi)
  let L := d^.2 +. a'^.2 *. vi *. y -. b'^.2 *. vi *. z -. c'^.2 *. y *. z
  let J := con 2 *. (d *. a' -. b' *. c' *. z)
  L^.2 -. J^.2 *. vi *. y

private def quart (b c d : ℤ) : Expr :=
  con 2 *. Expr.x^.4 +. con b *. Expr.x^.3 +. con c *. Expr.x^.2 +. con d *. Expr.x +. con 2

private def posFactor (m : ℤ) (j : ℕ) : Expr :=
  let r := Expr.x
  let plus := m=1
  let q0 := if plus then quart 1 0 1 else quart 1 3 4
  let q1 := if plus then quart 4 9 7 else quart 4 3 1
  let q2 := if plus then quart 7 9 4 else quart 7 12 7
  let extra := if plus then (if j=0 then con 2 *. r +. con 1 else r +. con 2)^.4 else con 1
  extra *. r^.24 *. (r+.con 1)^.(if j=0 then 16 else 24) *. (r^.2+.r+.con 1)^.8 *.
    q0^.(if j=0 then 8 else if plus then 8 else 16) *. q1^.(if j=0 then 16 else 8) *.
    q2^.(if j=0 then 8 else if plus then 16 else 8)

private def residual (m : ℤ) (j : ℕ) : Expr :=
  if m=1 then
    if j=0 then .data a13 (10^40) (by norm_num) (by decide +kernel)
    else .data b13 (10^40) (by norm_num) (by decide +kernel)
  else
    if j=0 then .data a23 (10^40) (by norm_num) (by decide +kernel)
    else .data b23 (10^40) (by norm_num) (by decide +kernel)

private def factored (m : ℤ) (j : ℕ) := con 58498535041007616 *. posFactor m j *. residual m j

set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem factor13_slot0 : (chart 1 0).poly=(factored 1 0).poly := by
  apply Expr.packed _ _ (2^4096)
  all_goals decide +kernel
theorem factor13_slot1 : (chart 1 1).poly=(factored 1 1).poly := by
  apply Expr.packed _ _ (2^4096)
  all_goals decide +kernel
theorem factor23_slot0 : (chart (-1) 0).poly=(factored (-1) 0).poly := by
  apply Expr.packed _ _ (2^4096)
  all_goals decide +kernel
theorem factor23_slot1 : (chart (-1) 1).poly=(factored (-1) 1).poly := by
  apply Expr.packed _ _ (2^4096)
  all_goals decide +kernel

#print axioms factor13_slot0
#print axioms factor13_slot1
#print axioms factor23_slot0
#print axioms factor23_slot1


open D5.S3.Quantum.FourierCircuit.MUBCheckerNorm

private noncomputable def Expr.real (x : ℝ) (e : Expr) : ℝ :=
  e.poly.eval₂ (Int.castRingHom ℝ) x

@[simp] private theorem eval_con (x : ℝ) (z : ℤ) : (Expr.con z).real x=(z:ℝ) := by
  change eval₂ (Int.castRingHom ℝ) x (C z) = _
  rw [eval₂_C]
  rfl
@[simp] private theorem eval_var (x : ℝ) : Expr.x.real x=x := by simp [Expr.real,Expr.poly]
@[simp] private theorem eval_add (x : ℝ) (a b : Expr) : (a+.b).real x=a.real x+b.real x := by simp [Expr.real,Expr.poly,eval₂_add]
@[simp] private theorem eval_sub (x : ℝ) (a b : Expr) : (a-.b).real x=a.real x-b.real x := by simp [Expr.real,Expr.poly,eval₂_sub]
@[simp] private theorem eval_mul (x : ℝ) (a b : Expr) : (a*.b).real x=a.real x*b.real x := by simp [Expr.real,Expr.poly,eval₂_mul]
@[simp] private theorem eval_pow (x : ℝ) (a : Expr) (n : ℕ) : (a^.n).real x=(a.real x)^n := by
  induction n with
  | zero => simp [Expr.pow]
  | succ n h => simp [Expr.pow,h,pow_succ]
@[simp] private theorem eval_data (x : ℝ) (a : Array ℤ) (w : ℤ) (hn : 0≤w) h :
    (Expr.data a w hn h).real x = ((arrayPoly a).map (Int.castRingHom ℝ)).eval x := by
  simp [Expr.real,Expr.poly,Polynomial.eval_map]

private theorem chart13_slot0 (x : ℝ) :
    (chart 1 0).real x = chartHalfNorm 1 x 1 2 0 := by
  norm_num [chart,con,chartHalfNorm,denominator,massNumerator,shiftNumerator,gNum,hNum,qNum,halfNorm,pairNorm]

private theorem chart13_slot1 (x : ℝ) :
    (chart 1 1).real x = chartHalfNorm 1 x 2 0 1 := by
  norm_num [chart,con,chartHalfNorm,denominator,massNumerator,shiftNumerator,gNum,hNum,qNum,halfNorm,pairNorm]

private theorem chart23_slot0 (x : ℝ) :
    (chart (-1) 0).real x = chartHalfNorm (-1) x 1 2 0 := by
  norm_num [chart,con,chartHalfNorm,denominator,massNumerator,shiftNumerator,gNum,hNum,qNum,halfNorm,pairNorm]

private theorem chart23_slot1 (x : ℝ) :
    (chart (-1) 1).real x = chartHalfNorm (-1) x 2 0 1 := by
  norm_num [chart,con,chartHalfNorm,denominator,massNumerator,shiftNumerator,gNum,hNum,qNum,halfNorm,pairNorm]

private theorem pos_factor_13_0 (x : ℝ) (hx : 0<x) : 0<(posFactor 1 0).real x := by
  norm_num [posFactor,quart,con]
  positivity
private theorem pos_factor_13_1 (x : ℝ) (hx : 0<x) : 0<(posFactor 1 1).real x := by
  norm_num [posFactor,quart,con]
  positivity
private theorem pos_factor_23_0 (x : ℝ) (hx : 0<x) : 0<(posFactor (-1) 0).real x := by
  norm_num [posFactor,quart,con]
  positivity
private theorem pos_factor_23_1 (x : ℝ) (hx : 0<x) : 0<(posFactor (-1) 1).real x := by
  norm_num [posFactor,quart,con]
  positivity

/-- The two literal positive-majority checkerboard half norms cannot vanish together at a positive parameter. -/
theorem positive_chart_no_pair (r : ℝ) (hr : 0<r) :
    ¬ (chartHalfNorm 1 r 1 2 0=0 ∧ chartHalfNorm 1 r 2 0 1=0) := by
  rintro ⟨h0,h1⟩
  have e0 := congrArg (Polynomial.eval₂ (Int.castRingHom ℝ) r) factor13_slot0
  have e1 := congrArg (Polynomial.eval₂ (Int.castRingHom ℝ) r) factor13_slot1
  change (chart 1 0).real r = (factored 1 0).real r at e0
  change (chart 1 1).real r = (factored 1 1).real r at e1
  rw [chart13_slot0,h0] at e0
  rw [chart13_slot1,h1] at e1
  rw [factored,eval_mul,eval_mul,con,eval_con] at e0 e1
  have sole (a b : ℝ) (ha : 0<a) (h : 0=(58498535041007616:ℝ)*a*b) : b=0 :=
    (mul_eq_zero.mp h.symm).resolve_left (ne_of_gt (mul_pos (by norm_num) ha))
  have ee0 := sole _ _ (pos_factor_13_0 r hr) e0
  have ee1 := sole _ _ (pos_factor_13_1 r hr) e1
  exact actual_no_common13 r ⟨by simpa [residual] using ee0, by simpa [residual] using ee1⟩

/-- The two literal negative-majority checkerboard half norms cannot vanish together at a positive parameter. -/
theorem negative_chart_no_pair (r : ℝ) (hr : 0<r) :
    ¬ (chartHalfNorm (-1) r 1 2 0=0 ∧ chartHalfNorm (-1) r 2 0 1=0) := by
  rintro ⟨h0,h1⟩
  have e0 := congrArg (Polynomial.eval₂ (Int.castRingHom ℝ) r) factor23_slot0
  have e1 := congrArg (Polynomial.eval₂ (Int.castRingHom ℝ) r) factor23_slot1
  change (chart (-1) 0).real r = (factored (-1) 0).real r at e0
  change (chart (-1) 1).real r = (factored (-1) 1).real r at e1
  rw [chart23_slot0,h0] at e0
  rw [chart23_slot1,h1] at e1
  rw [factored,eval_mul,eval_mul,con,eval_con] at e0 e1
  have sole (a b : ℝ) (ha : 0<a) (h : 0=(58498535041007616:ℝ)*a*b) : b=0 :=
    (mul_eq_zero.mp h.symm).resolve_left (ne_of_gt (mul_pos (by norm_num) ha))
  have ee0 := sole _ _ (pos_factor_23_0 r hr) e0
  have ee1 := sole _ _ (pos_factor_23_1 r hr) e1
  exact actual_no_common23 r ⟨by simpa [residual] using ee0, by simpa [residual] using ee1⟩

#print axioms positive_chart_no_pair
#print axioms negative_chart_no_pair



/-- Contradiction from the actual signed phase at both cyclic slots of one reciprocal profile. -/
theorem reciprocal_checkerboard_impossible (m r : ℝ) (hm : m=1 ∨ m= -1) (hr : 0<r)
    (a c g h q X : Fin 3 → ℝ) (H₀ T₀ H₁ T₁ : ℝ)
    (ha : ∀ s, 2*(denominator r)^2*a s=massNumerator r s)
    (hc : ∀ s, 2*(denominator r)^2*c s=shiftNumerator m r s)
    (hg : ∀ s, 2*g s=1+c s) (hh : ∀ s, 2*h s=a s+c s)
    (hq : ∀ s, q s=a s*(g s)^2-(h s)^2) (hx : ∀ s, (X s)^2=q s)
    (hH₀ : 2*H₀=g 1*g 2-g 0*(g 1+g 2))
    (hT₀ : T₀^2=(g 0)^2*g 1*g 2-H₀^2)
    (hH₁ : 2*H₁=g 2*g 0-g 1*(g 2+g 0))
    (hT₁ : T₁^2=(g 1)^2*g 2*g 0-H₁^2)
    (hφ₀ : ((mkC (h 1) (X 1))*(mkC (h 2) (X 2))*
        (star (mkC (h 0) (X 0)))^2*(star (mkC H₀ T₀))^2).im=0)
    (hφ₁ : ((mkC (h 2) (X 2))*(mkC (h 0) (X 0))*
        (star (mkC (h 1) (X 1)))^2*(star (mkC H₁ T₁))^2).im=0) : False := by
  have e0 := chart_phase_forces_polynomial m r 1 2 0 a c g h q X H₀ T₀ ha hc hg hh hq hx hH₀ hT₀ hφ₀
  have e1 := chart_phase_forces_polynomial m r 2 0 1 a c g h q X H₁ T₁ ha hc hg hh hq hx hH₁ hT₁ hφ₁
  rcases hm with rfl | rfl
  · exact positive_chart_no_pair r hr ⟨e0,e1⟩
  · exact negative_chart_no_pair r hr ⟨e0,e1⟩

#print axioms reciprocal_checkerboard_impossible

end PackedPolynomial

end D5.S3.Quantum.FourierCircuit.MUBCheckerModular
