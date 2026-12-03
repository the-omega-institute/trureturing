/- GID: D5/S3/Geometry/UnitQuaternions/TwoFrameIntertwiner
   generality: G
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/TwoFrameIntertwiner
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: An intertwiner characterizes persistent conjugate ambiguity; native axis return words obey an all-length spectral count. -/
import D5.S3.Geometry.UnitQuaternions.HurwitzAxisCovariance

/-! The assertions concern arbitrary word lengths and variable real axes.
The proof identifies the actual signed coordinate action and diagonalizes
the resulting three-state recurrence. The second theorem turns the two
fiber relations into an intertwining equation for arbitrary transformations.
The sign arithmetic specifies coordinates and does not enumerate gate words. -/

noncomputable section
open scoped Quaternion
namespace D5.S3.Geometry.UnitQuaternions.TwoFrameIntertwiner
open HurwitzEndpointMoment HurwitzAxisCovariance

section Group
variable {G Y : Type} [Group G]
def mirror (j x : G) := j*x*j⁻¹
def move (a b x : G) := a*x*b⁻¹
def transported (j a : G) := a⁻¹*j*a*j
def agree (observe : G → Y) (a b x y : G) :=
  observe y=observe x ∧ observe (move a b y) = observe (move a b x)

private theorem mirror_test (j a b x : G) (hj : j⁻¹=j) :
    move a b (mirror j x)=mirror j (move a b x) ↔ transported j a*x=x*transported j b := by
  have free : move a b (mirror j x)=mirror j (move a b x) ↔
      a⁻¹*j⁻¹*a*j*x=x*(b⁻¹*j⁻¹*b*j) := by
    constructor
    · intro h
      have e := congrArg (fun z => a⁻¹*j⁻¹*z*b*j) h
      simp only [move,mirror] at e
      change a⁻¹*j⁻¹*a*j*x=x*(b⁻¹*j⁻¹*b*j)
      calc _ = a⁻¹*j⁻¹*(a*(j*x*j⁻¹)*b⁻¹)*b*j := by group
           _ = a⁻¹*j⁻¹*(j*(a*x*b⁻¹)*j⁻¹)*b*j := e
           _ = _ := by group
    · intro h
      unfold move mirror at *
      have e := congrArg (fun z => j*a*z*j⁻¹*b⁻¹) h
      calc _ = j*a*(a⁻¹*j⁻¹*a*j*x)*j⁻¹*b⁻¹ := by group
           _ = j*a*(x*(b⁻¹*j⁻¹*b*j))*j⁻¹*b⁻¹ := e
           _ = _ := by group
  simpa only [transported,hj] using free

/-- For any readout whose first fiber is precisely the conjugate pair, the second
reading leaves a distinct partner exactly on the transported intertwining locus.
A single returned half-turn forces two-frame injectivity when its partner moves. -/
private theorem two_frame (j a b : G) (hj : j⁻¹=j) (observe : G → Y)
    (fiber : ∀ x y, observe y=observe x ↔ y=x ∨ y=mirror j x) :
    (∀ x y, agree observe a b x y ↔ y=x ∨
      y=mirror j x ∧ transported j a*x=x*transported j b) ∧
    ((transported j a=1 ∧ transported j b≠1 ∨ transported j a≠1 ∧ transported j b=1) →
      ∀ x y, agree observe a b x y → y=x) := by
  have core (x y : G) : agree observe a b x y ↔ y=x ∨
      y=mirror j x ∧ transported j a*x=x*transported j b := by
    rw [agree,fiber,fiber]
    constructor
    · rintro ⟨rfl|rfl,h⟩
      · exact Or.inl rfl
      · rcases h with he|he
        · left; unfold move at he; exact mul_left_cancel (mul_right_cancel he)
        · exact Or.inr ⟨rfl,(mirror_test _ _ _ _ hj).mp he⟩
    · rintro (rfl|⟨rfl,h⟩)
      · exact ⟨Or.inl rfl,Or.inl rfl⟩
      · exact ⟨Or.inr rfl,Or.inr ((mirror_test _ _ _ _ hj).mpr h)⟩
  refine ⟨core,?_⟩
  rintro h x y yes
  rcases (core _ _).mp yes with eq|⟨_,he⟩
  · exact eq
  · rcases h with ⟨ha,hb⟩|⟨ha,hb⟩
    · rw [ha,one_mul] at he
      exact (hb (mul_left_cancel (show x * transported j b = x*1 by simpa using he.symm))).elim
    · rw [hb,mul_one] at he
      exact (ha (mul_right_cancel (show transported j a*x=1*x by simpa using he))).elim
end Group

/-- An address shifts the three unoriented coordinate axes by one of the two
nonidentity cyclic shifts. Its other two signs do not affect that permutation. -/
def step (a : Address) : Fin 3 := if a.1 == (a.2.1 == a.2.2) then 1 else 2
def offset {n : ℕ} (w : Fin n → Address) : Fin 3 := ∑ i, step (w i)
def side (n : ℕ) (j : Fin 3) : ℤ :=
  ∑ w : Fin n → Address, if offset w=j then 1 else 0

private theorem rotate_square (a : Address) (v : Axis) (i : Fin 3) :
    (rotate a v i)^2 = (v (i-step a))^2 := by
  obtain ⟨p,q,r⟩ := a
  cases p <;> cases q <;> cases r <;> fin_cases i <;>
    norm_num [rotate,unit,sign,step,Fin.reduceSub] <;> ring_nf <;> rfl

private theorem signed_sum (f : Fin 3 → ℤ) :
    (∑ a : Address, f (step a))=4*(f 1+f 2) := by
  simp [Fintype.sum_prod_type,step]; ring

private theorem transfer (n : ℕ) (j : Fin 3) :
    side (n+1) j = 4*(side n (j-1)+side n (j-2)) := by
  let e := Fin.consEquiv (fun _ : Fin (n+1) => Address)
  have shift (a : Address) (w : Fin n → Address) :
      offset (Fin.cons a w) = step a + offset w := by simp [offset,Fin.sum_univ_succ]
  unfold side
  rw [← Equiv.sum_comp e]
  rw [Fintype.sum_prod_type]
  have row (a : Address) : (∑ w : Fin n → Address, (if offset (e (a,w))=j then (1:ℤ) else 0)) =
      ∑ w : Fin n → Address, if offset w=j-step a then (1:ℤ) else 0 := by
    apply Finset.sum_congr rfl; intro w _
    change (if offset (Fin.cons a w)=j then _ else _) = _
    simp only [shift,add_comm (step a),← eq_sub_iff_add_eq]
  simp_rw [row]
  exact signed_sum (fun k => ∑ w : Fin n → Address, if offset w=j-k then (1:ℤ) else 0)

private theorem spectral (n : ℕ) (j : Fin 3) :
    3*side n j = 8^n + (if j=0 then 2 else -1)*(-4)^n := by
  induction n generalizing j with
  | zero => fin_cases j <;> norm_num [side,offset,Finset.sum_const_zero]
  | succ n ih =>
    rw [transfer,pow_succ,pow_succ]
    have h1 := ih (j-1); have h2 := ih (j-2)
    fin_cases j <;> norm_num [Fin.reduceSub] at * <;> linarith only [h1,h2]

/-- Apply the actual conjugations in chronological order to the axis vector. -/
def runAxis : (n : ℕ) → (Fin n → Address) → Axis → Axis
  | 0, _, v => v
  | n+1, w, v => runAxis n (fun i => w i.succ) (rotate (w 0) v)

private theorem run_square (n : ℕ) (w : Fin n → Address) (v : Axis) (i : Fin 3) :
    (runAxis n w v i)^2 = (v (i-offset w))^2 := by
  induction n generalizing i v with
  | zero => simp only [runAxis,offset,Finset.univ_eq_empty,Finset.sum_empty,sub_zero]
  | succ n ih =>
    rw [runAxis,ih,rotate_square]
    have e : offset w=step (w 0)+offset (fun i => w i.succ) := by
      simp [offset,Fin.sum_univ_succ]
    rw [e]; congr 2; abel

/-- Positive or negative return of the actual i axis, tested by its squared
first coordinate. The output is a signed coordinate vector. -/
def returned {n : ℕ} (w : Fin n → Address) : Prop :=
  (runAxis n w (fun j => if j=0 then 1 else 0) 0)^2=1

private theorem actual_return {n : ℕ} (w : Fin n → Address) :
    returned w ↔ offset w=0 := by
  rw [returned,run_square]
  by_cases h : offset w=0
  · simp [h]
  · simp [h]

private def coefficient (a : Address) (i : Fin 3) : ℝ := rotate a (fun _ => 1) i

private theorem signed_rotate (a : Address) (v : Axis) (i : Fin 3) :
    rotate a v i = coefficient a i * v (i-step a) := by
  obtain ⟨p,q,r⟩ := a
  cases p <;> cases q <;> cases r <;> fin_cases i <;>
    norm_num [coefficient,rotate,unit,sign,step,Fin.reduceSub] <;> ring_nf <;> rfl

private theorem unit_coefficient (a : Address) (i : Fin 3) : coefficient a i^2=1 := by
  simpa [coefficient] using rotate_square a (fun _ => 1) i

/-- The actual native conjugation acting as a permutation of the real axis space. -/
private def nativePerm (a : Address) : Equiv.Perm Axis where
  toFun := rotate a
  invFun v i := coefficient a (i+step a)*v (i+step a)
  left_inv := by
    intro v; funext i
    change coefficient a (i+step a)*rotate a v (i+step a)=v i
    rw [signed_rotate,add_sub_cancel_right,← mul_assoc,← sq,unit_coefficient,one_mul]
  right_inv := by
    intro v; funext i
    rw [signed_rotate]
    change coefficient a i*(coefficient a (i-step a+step a)*v (i-step a+step a))=v i
    rw [sub_add_cancel,← mul_assoc,← sq,unit_coefficient,one_mul]

def wordPerm : (n : ℕ) → (Fin n → Address) → Equiv.Perm Axis
  | 0, _ => 1
  | n+1, w => wordPerm n (fun i => w i.succ) * nativePerm (w 0)

private theorem monomial (n : ℕ) (w : Fin n → Address) (i : Fin 3) :
    ∃ c : ℝ, c^2=1 ∧ ∀ v : Axis, wordPerm n w v i=c*v (i-offset w) := by
  induction n generalizing i with
  | zero =>
    refine ⟨1,by norm_num,?_⟩
    intro v; simp [wordPerm,offset]
  | succ n ih =>
    let tail := fun i : Fin n => w i.succ
    obtain ⟨c,hc,h⟩ := ih tail i
    let k := i-offset tail
    refine ⟨c*coefficient (w 0) k,by rw [mul_pow,hc,unit_coefficient,one_mul],?_⟩
    intro v
    change wordPerm n tail (rotate (w 0) v) i=_
    rw [h,signed_rotate,mul_assoc]
    have e : offset w=step (w 0)+offset tail := by simp [offset,tail,Fin.sum_univ_succ]
    rw [e]; congr 3; abel

private def signAxis (i : Fin 3) : ℝ := if i=0 then 1 else -1
/-- The half-turn about the first coordinate axis. -/
def halfTurn : Equiv.Perm Axis where
  toFun v i := signAxis i*v i
  invFun v i := signAxis i*v i
  left_inv := by intro v; funext i; by_cases h : i=0 <;> simp [signAxis,h]
  right_inv := by intro v; funext i; by_cases h : i=0 <;> simp [signAxis,h]

private theorem native_stationary (n : ℕ) (w : Fin n → Address) :
    transported halfTurn (wordPerm n w)=1 ↔ returned w := by
  rw [actual_return]
  let a := wordPerm n w
  have jj : halfTurn⁻¹=halfTurn := rfl
  have eqcomm : transported halfTurn a=1 ↔ halfTurn*a=a*halfTurn := by
    unfold transported
    constructor
    · intro h
      have e := congrArg (fun z => a*z*halfTurn⁻¹) h
      calc _ = a*(a⁻¹*halfTurn*a*halfTurn)*halfTurn⁻¹ := by group
           _ = a*1*halfTurn⁻¹ := e
           _ = _ := by rw [jj]; simp
    · intro h
      calc _ = a⁻¹*(halfTurn*a)*halfTurn := by group
           _ = a⁻¹*(a*halfTurn)*halfTurn := by rw [h]
           _ = halfTurn*halfTurn := by group
           _ = 1 := by exact mul_inv_cancel _
  rw [eqcomm]
  constructor
  · intro h
    by_contra nz
    obtain ⟨c,hc,he⟩ := monomial n w 0
    have witness := congrArg (fun F : Equiv.Perm Axis => F (fun _ => 1) 0) h
    change signAxis 0 * a (fun _ => 1) 0 = a (halfTurn (fun _ => 1)) 0 at witness
    change signAxis 0 * wordPerm n w (fun _ => 1) 0 = wordPerm n w (halfTurn (fun _ => 1)) 0 at witness
    rw [he,he] at witness
    change signAxis 0*(c*1)=c*(signAxis (0-offset w)*1) at witness
    simp [signAxis,nz] at witness
    nlinarith
  · intro h
    ext v i
    obtain ⟨c,_,he⟩ := monomial n w i
    change signAxis i*(wordPerm n w v i)=wordPerm n w (halfTurn v) i
    rw [he,he,h,sub_zero]
    change signAxis i*(c*v i)=c*(signAxis i*v i)
    ring

/-- The two word registers are independent. The bit labels say whether the
left and right native words return the reference axis. -/
def bilateralCount (n : ℕ) (p q : Bool) : ℤ :=
  ∑ z : (Fin n → Address) × (Fin n → Address),
    if (decide (offset z.1=0) == p) && (decide (offset z.2=0) == q) then 1 else 0

private def firstCount (n : ℕ) (p : Bool) : ℤ := ∑ w : Fin n → Address,
  if decide (offset w=0) == p then 1 else 0

private theorem hands (n : ℕ) (p q : Bool) :
    bilateralCount n p q = firstCount n p * firstCount n q := by
  unfold bilateralCount firstCount
  rw [Fintype.sum_prod_type,Finset.sum_mul]
  apply Finset.sum_congr rfl; intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro y _
  split_ifs <;> simp_all

private theorem inverse_counts (n : ℕ) : firstCount n true=side n 0 ∧
    firstCount n false=(8:ℤ)^n-side n 0 := by
  have tot : firstCount n true+firstCount n false=(8:ℤ)^n := by
    unfold firstCount; rw [← Finset.sum_add_distrib]
    have split (w : Fin n → Address) :
        (if decide (offset w=0)==true then (1:ℤ) else 0) +
        (if decide (offset w=0)==false then 1 else 0)=1 := by
      by_cases h : offset w=0 <;> simp [h]
    simp only [split,Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_prod,
      Fintype.card_bool,Fintype.card_fin,Address,nsmul_eq_mul,mul_one]
    push_cast; norm_num
  have eq : firstCount n true=side n 0 := by simp [firstCount,side]
  exact ⟨eq,by rw [←eq]; omega⟩

/-- The exact signed-axis action, one-sided return count, and bilateral
counts for every length. In the last formula the bits prescribe both
return statuses, including the two complementary mixed cases. -/
theorem native_word_counts (n : ℕ) :
    (∀ (w : Fin n → Address) (v : Axis) (i : Fin 3),
      (runAxis n w v i)^2=(v (i-offset w))^2) ∧
    (∀ w : Fin n → Address, returned w ↔ offset w=0) ∧
    3*side n 0=(8:ℤ)^n+2*(-4)^n ∧
    (∀ p q : Bool, bilateralCount n p q=
      (if p then side n 0 else (8:ℤ)^n-side n 0)*
      (if q then side n 0 else (8:ℤ)^n-side n 0)) := by
  refine ⟨run_square n,actual_return,by simpa using spectral n 0,?_⟩
  intro p q
  rw [hands]
  cases p <;> cases q <;> simp [(inverse_counts n).1,(inverse_counts n).2]

/-- The two candidates in the given single-frame rotation fiber. At a fixed
point the pair is a singleton. -/
def rotationFiber (x : Equiv.Perm Axis) : Set (Equiv.Perm Axis) :=
  {x,mirror halfTurn x}

private theorem fiber_same (x y : Equiv.Perm Axis) :
    rotationFiber y=rotationFiber x ↔ y=x ∨ y=mirror halfTurn x := by
  constructor
  · intro e
    have mem : y ∈ rotationFiber y := by simp [rotationFiber]
    rw [e] at mem; simpa [rotationFiber] using mem
  · rintro (rfl|rfl)
    · rfl
    · have inv : mirror halfTurn (mirror halfTurn x)=x := by
        have jj : halfTurn*halfTurn=1 := mul_inv_cancel _
        unfold mirror
        change halfTurn*(halfTurn*x*halfTurn)*halfTurn=x
        calc _ = (halfTurn*halfTurn)*x*(halfTurn*halfTurn) := by group
             _ = _ := by rw [jj]; simp
      simp only [rotationFiber,inv,Set.pair_comm]

/-- A distinct member of the original half-turn fiber remains indistinguishable
after a native bilateral word precisely on the transported intertwining locus.
Both returns preserve every old fiber; exactly one makes the two frames injective. -/
theorem native_ambiguity {n : ℕ} (left right : Fin n → Address) :
    (∀ x y : Equiv.Perm Axis, agree rotationFiber (wordPerm n left) (wordPerm n right) x y ↔
      y=x ∨ y=mirror halfTurn x ∧ transported halfTurn (wordPerm n left)*x=x*transported halfTurn (wordPerm n right)) ∧
    (returned left ∧ returned right → ∀ x : Equiv.Perm Axis,
      agree rotationFiber (wordPerm n left) (wordPerm n right) x (mirror halfTurn x)) ∧
    ((returned left ∧ ¬returned right ∨ ¬returned left ∧ returned right) →
      ∀ x y : Equiv.Perm Axis, agree rotationFiber (wordPerm n left) (wordPerm n right) x y → y=x) := by
  have rule := two_frame halfTurn (wordPerm n left) (wordPerm n right) rfl rotationFiber fiber_same
  refine ⟨rule.1,?_,?_⟩
  · rintro ⟨hl,hr⟩ x
    apply (rule.1 x _).mpr
    exact Or.inr ⟨rfl,by rw [(native_stationary _ _).mpr hl,(native_stationary _ _).mpr hr,one_mul,mul_one]⟩
  · simp only [←native_stationary]
    exact rule.2

end D5.S3.Geometry.UnitQuaternions.TwoFrameIntertwiner
