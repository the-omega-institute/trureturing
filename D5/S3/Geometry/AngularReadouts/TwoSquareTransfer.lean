/- GID: D5/S3/Geometry/AngularReadouts/TwoSquareTransfer
   generality: I
   mirror-B: D5/B/S3/Geometry/AngularReadouts/TwoSquareTransfer
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Geometry/AngularReadouts/TwoSquareTransfer.raw_factor_and_minor; instance=D5/S3/Geometry/AngularReadouts/TwoSquareTransfer.weights_accepted
   digest: A rational four-block certificate yields the exact two-square angular transfer and a nonzero native-address minor. -/
import D5.S3.Geometry.UnitQuaternions.OctantLaunchLabelCollision
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fintype.Pi

/-!
# Angular transfer across two squares

Each of two neighboring sites carries the diagonal contraction of four edges
around a private square. Three spine edges join the external addresses through
those sites. Six normalized quadratic coordinates express the physical kernel;
a constant-block test on the resulting coefficient matrix recovers its
bilinear expression at every pair of native addresses.

[Exact two-square transfer](https://github.com/the-omega-institute/trureturing-requests/issues/1760)
-/

set_option autoImplicit false

namespace D5.S3.Geometry.AngularReadouts.TwoSquareTransfer
open D5.S3.Geometry.UnitQuaternions
open OctantEdgeSumFrame

/-- An index in the frozen depth-three face list. -/
abbrev Address := Fin 64
private def site (i : Address) : Vertex :=
  OctantLaunchLabelCollision.pivots[i.val]'(by change i.val < 64; exact i.isLt)

/-- Angular readout of the three-coordinate vertex sum. -/
def angle (i : Address) : ℚ :=
  let p := site i
  ((p.x+p.y+p.z : Nat) : ℚ)^2/(p.sqNorm : ℚ)-1

/-- The value on a single physical edge at two raw addresses. -/
def coupling (w : ℚ) : Matrix Address Address ℚ := fun i j =>
  let p := site i
  let r := site j
  1 + (w-1)*((p.dot r : ℚ)^2/((p.sqNorm : ℚ)*(r.sqNorm : ℚ)))

/-- Four edge parameters in cyclic order on the left unit square. -/
def left : Fin 4 → ℚ := ![
  -2,
  -5,
  -9381878400469534848810985248295259016938972372924259233101785081325691570862588418926001402213920139628845818188999903254426154760466325047 /
    8564907919739098866234996508636663361241311378259060962145759250582836762916539507370034349713483895829380178641960330716512900365070656953,
  -39475011836988805290422198394940649546776515045383233996782212056981842468103564369990183971219566879055727924979531167439663880437818078137360387203677 /
    112711810389899562305519748924742752538718947118422947010056353643999242099846851502123523036936944446932810252556079537699647319418909480932165504881943]

/-- Four edge parameters in cyclic order on the right unit square. -/
def right : Fin 4 → ℚ := ![
  -2,
  -5,
  -1410644621976836691572752293665742691882828249487178807446295360914490804433934749837134460426159785343465211671999265504270653239335348281879 /
    1480375734769312790550683681502202825971737048086491510505582242816309986120581994059942683395054312441382024662854906003890910789542192892121,
  -329766556807178304276068460677632895013595131842613379924042868709032621951291867795402054586993126580685672135561587144683741907408792056313148365131763 /
    1139808259851899285033771980439762757541329953900296627204696630183833262067587795944400822867302657431197769523317791408492547688454877339367852256598417]


private def wrap {m n : Nat} (A : Matrix (Fin m) (Fin n) ℚ) :
    Matrix (Fin m) (Fin n) ℚ :=
  let rows := Vector.ofFn fun i => Vector.ofFn fun j => A i j
  fun i j => (rows[i.val])[j.val]
private theorem wrap_eq {m n : Nat} (A : Matrix (Fin m) (Fin n) ℚ) : wrap A = A := by
  ext i j
  simp [wrap]
private def tabMul {m n k : Nat} (A : Matrix (Fin m) (Fin n) ℚ)
    (B : Matrix (Fin n) (Fin k) ℚ) := wrap (A*B)
private def cycleWeight (w : Fin 4 → ℚ) (i : Address) : ℚ :=
  (coupling (w 0)*coupling (w 1)*coupling (w 2)*coupling (w 3)) i i

/-- Sum over the eight internal addresses, with both exterior addresses held fixed. -/
def transfer (l r : Fin 4 → ℚ) : Matrix Address Address ℚ :=
  coupling 3 * Matrix.diagonal (cycleWeight l) * coupling 3 *
    Matrix.diagonal (cycleWeight r) * coupling 3

private def coord : Matrix Address (Fin 6) ℚ := fun i =>
  let p := site i
  let x : ℚ := p.x
  let y : ℚ := p.y
  let z : ℚ := p.z
  fun j => (![x*x,y*y,z*z,y*z,z*x,x*y] : Fin 6 → ℚ) j / (p.sqNorm : ℚ)
private def e (w : ℚ) : Matrix (Fin 6) (Fin 6) ℚ := fun i j =>
  (if i.val<3 ∧ j.val<3 then 1 else 0) +
  (if i=j then (w-1)*(if i.val<3 then 1 else 2) else 0)

private theorem norm_pos (i : Address) : (site i).sqNorm ≠ 0 := by
  exact (by decide +kernel : ∀ j : Address, (site j).sqNorm ≠ 0) i

private theorem coupling_eq (w : ℚ) : coupling w = coord * e w * coord.transpose := by
  ext i j
  have hi : ((site i).sqNorm : ℚ) ≠ 0 := by exact_mod_cast norm_pos i
  have hj : ((site j).sqNorm : ℚ) ≠ 0 := by exact_mod_cast norm_pos j
  have scale : 1 = ((site i).sqNorm : ℚ) * ((site i).sqNorm : ℚ)⁻¹ *
      (((site j).sqNorm : ℚ) * ((site j).sqNorm : ℚ)⁻¹) := by simp [hi, hj]
  simp [coupling, Matrix.mul_apply, Fin.sum_univ_succ, coord, e, Matrix.transpose_apply,
    Vertex.sqNorm, Vertex.dot, div_eq_mul_inv, mul_inv_rev] at ⊢
  simp only [Vertex.sqNorm, Vertex.dot, Nat.cast_add, Nat.cast_mul] at scale
  conv_lhs => lhs; rw [scale]
  ring

private def pinch (A : Matrix (Fin 6) (Fin 6) ℚ) (i : Address) : ℚ :=
  (coord*A*coord.transpose) i i
private def compressedCycle (w : Fin 4 → ℚ) :=
  let g := coord.transpose * coord
  e (w 0)*g*e (w 1)*g*e (w 2)*g*e (w 3)
private theorem cycle_eq (w : Fin 4 → ℚ) : cycleWeight w = pinch (compressedCycle w) := by
  funext i
  simp only [cycleWeight, coupling_eq, compressedCycle, pinch, Matrix.mul_assoc]
private def weightedGram (w : Fin 4 → ℚ) :=
  coord.transpose * Matrix.diagonal (pinch (compressedCycle w)) * coord
private def core (l r : Fin 4 → ℚ) := e 3 * weightedGram l * e 3 * weightedGram r * e 3
private theorem transfer_eq (l r : Fin 4 → ℚ) : transfer l r = coord * core l r * coord.transpose := by
  simp only [transfer, core, weightedGram, coupling_eq, cycle_eq, Matrix.mul_assoc]

private def tabWeighted (c : Matrix Address (Fin 6) ℚ)
    (P : Matrix (Fin 6) (Fin 6) ℚ) :=
  let rows := tabMul c P
  let weights := Vector.ofFn fun i : Address => ∑ k, rows i k * c i k
  tabMul c.transpose (wrap fun i j => weights[i.val] * c i j)
private theorem tabWeighted_eq (c : Matrix Address (Fin 6) ℚ)
    (P : Matrix (Fin 6) (Fin 6) ℚ) :
    tabWeighted c P = c.transpose * Matrix.diagonal (fun i => (c*P*c.transpose) i i) * c := by
  unfold tabWeighted
  simp only [tabMul, wrap_eq, Vector.getElem_ofFn]
  rw [Matrix.mul_assoc c.transpose]
  apply congrArg (c.transpose * ·)
  ext i j
  rw [Matrix.diagonal_mul]
  simp only [wrap, Vector.getElem_ofFn, Matrix.mul_apply, Matrix.transpose_apply]
private def fastWeight (w : Fin 4 → ℚ) : Matrix (Fin 6) (Fin 6) ℚ :=
  let c := wrap coord
  let g := tabMul c.transpose c
  let P := tabMul (tabMul (tabMul (tabMul (tabMul (tabMul (e (w 0)) g)
    (e (w 1))) g) (e (w 2))) g) (e (w 3))
  tabWeighted c P
private theorem fastWeight_eq (w : Fin 4 → ℚ) : fastWeight w = weightedGram w := by
  simp only [fastWeight, tabWeighted_eq, tabMul, wrap_eq, weightedGram, compressedCycle]
  rfl
private def fastCore (l r : Fin 4 → ℚ) :=
  tabMul (tabMul (tabMul (tabMul (e 3) (fastWeight l)) (e 3)) (fastWeight r)) (e 3)
private theorem fastCore_eq (l r : Fin 4 → ℚ) : fastCore l r = core l r := by
  simp only [fastCore, tabMul, wrap_eq, fastWeight_eq, core]

private def block (A : Matrix (Fin 6) (Fin 6) ℚ) (i j : Fin 6) :=
  A (if i.val < 3 then 0 else 3) (if j.val < 3 then 0 else 3)
private def certificate (A : Matrix (Fin 6) (Fin 6) ℚ) :=
  (∀ i j, A i j = block A i j) ∧ A 0 0 * A 3 3 ≠ A 0 3 * A 3 0
private def blockTest (A : Matrix (Fin 6) (Fin 6) ℚ) :=
  (List.finRange 6).all (fun i => (List.finRange 6).all fun j => A i j == block A i j) &&
  (A 0 0 * A 3 3 != A 0 3 * A 3 0)
private theorem blockTest_sound (A : Matrix (Fin 6) (Fin 6) ℚ)
    (h : blockTest A = true) : certificate A := by
  simpa [blockTest, certificate, List.all_eq_true] using h
/-- Check the six-coordinate transfer for the two given cyclic edge words. -/
def accepts (l r : Fin 4 → ℚ) : Bool := blockTest (fastCore l r)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 65536 in
theorem weights_accepted : accepts left right = true := by decide +kernel

private def mask : Matrix (Fin 6) (Fin 2) ℚ := fun i j =>
  if j = (if i.val < 3 then 0 else 1) then 1 else 0
private def cut (A : Matrix (Fin 6) (Fin 6) ℚ) : Matrix (Fin 2) (Fin 2) ℚ :=
  fun i j => A (if i=0 then 0 else 3) (if j=0 then 0 else 3)
private theorem fromBlocks {A : Matrix (Fin 6) (Fin 6) ℚ} (h : certificate A) :
    A = mask * cut A * mask.transpose := by
  ext i j
  rw [h.1 i j]
  by_cases hi : i.val < 3 <;> by_cases hj : j.val < 3 <;>
    simp [mask, cut, block, Matrix.mul_apply, Matrix.transpose_apply, hi, hj]

private def basis : Matrix Address (Fin 2) ℚ := fun i => ![1,angle i/2]
private theorem coord_mask : coord * mask = basis := by
  let ok (i : Address) := (List.finRange 2).all fun j => (coord * mask) i j == basis i j
  have hh : (List.finRange 64).all ok = true := by decide +kernel
  ext i j
  simpa [ok, List.all_eq_true] using
    (List.all_eq_true.mp (List.all_eq_true.mp hh i (by simp)) j (by simp))

/-- Coefficients of the two physical terminal readouts, computed by the same
six-coordinate compression as the finite block check. -/
def coefficients (l r : Fin 4 → ℚ) : Matrix (Fin 2) (Fin 2) ℚ :=
  let A := cut (fastCore l r)
  fun i => (![![A 0 0, A 0 1/2], ![A 1 0/2, A 1 1/4]] : Fin 2 → Fin 2 → ℚ) i

theorem coefficients_spec (l r : Fin 4 → ℚ) (hcheck : accepts l r = true) :
    let B := coefficients l r
    B 0 0 * B 1 1 ≠ B 0 1 * B 1 0 ∧ ∀ i j, transfer l r i j =
      B 0 0 + B 0 1*angle j + B 1 0*angle i + B 1 1*angle i*angle j := by
  have h : certificate (core l r) := fastCore_eq l r ▸ blockTest_sound _ hcheck
  let A := cut (core l r)
  have ht : transfer l r = basis * A * basis.transpose := by
    calc
      transfer l r = coord * core l r * coord.transpose := transfer_eq l r
      _ = coord * (mask * A * mask.transpose) * coord.transpose := by
        exact congrArg (fun C => coord*C*coord.transpose) (fromBlocks h)
      _ = basis * A * basis.transpose := by
        rw [← coord_mask, Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]
  simp only [coefficients,fastCore_eq]
  constructor
  · intro heq
    apply h.2
    change A 0 0 * A 1 1 = A 0 1 * A 1 0
    change A 0 0 * (A 1 1/4) = A 0 1/2*(A 1 0/2) at heq
    linarith
  · intro i j
    change transfer l r i j = A 0 0 + (A 0 1/2)*angle j + (A 1 0/2)*angle i + (A 1 1/4)*angle i*angle j
    rw [ht]
    simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ, basis]
    ring

/-- A successful check gives a nonsingular bilinear representation of the raw conditional sum. -/
theorem check_sound (l r : Fin 4 → ℚ) (hcheck : accepts l r = true) :
    ∃ a b c d : ℚ, a*d ≠ b*c ∧ ∀ i j,
     transfer l r i j = a+b*angle j+c*angle i+d*angle i*angle j := by
  let B := coefficients l r
  exact ⟨B 0 0,B 0 1,B 1 0,B 1 1,coefficients_spec l r hcheck⟩

/-- The conditional sum on the eleven edges is bilinear in the two angular
readouts, with an invertible coefficient matrix and a nonzero physical minor. -/
theorem raw_factor_and_minor :
    (∃ a b c d : ℚ, a*d ≠ b*c ∧ ∀ i j,
      transfer left right i j = a+b*angle j+c*angle i+d*angle i*angle j) ∧
    transfer left right 63 63 * transfer left right 60 60 ≠ transfer left right 63 60 * transfer left right 60 63 := by
  have h := check_sound left right weights_accepted
  refine ⟨h, ?_⟩
  obtain ⟨a,b,c,d,hab,entries⟩ := h
  have hdiff : angle 63 ≠ angle 60 := by decide +kernel
  have prod_ne := mul_ne_zero (sub_ne_zero.mpr hab) (pow_ne_zero 2 (sub_ne_zero.mpr hdiff))
  apply sub_ne_zero.mp
  rw [entries,entries,entries,entries]
  convert prod_ne using 1; ring

end D5.S3.Geometry.AngularReadouts.TwoSquareTransfer
