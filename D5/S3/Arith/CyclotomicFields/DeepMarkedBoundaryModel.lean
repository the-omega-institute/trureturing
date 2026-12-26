/- GID: D5/S3/Arith/CyclotomicFields/DeepMarkedBoundaryModel
   generality: I
   mirror-B: D5/B/S3/Arith/CyclotomicFields/DeepMarkedBoundaryModel
   mirror-E: none(waiver:finite-abstract-marked-boundary-model)
   anchors: []
   utility: none
   digest: A literal cyclic marked relative module exhibits rank growth at the deep first boundary. -/
import D5.S3.Arith.CyclotomicFields.OrdinaryGoldenGenus
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Tactic.NormNum

open scoped BigOperators
namespace D5.S3.Arith.CyclotomicFields.DeepMarkedBoundaryModel
open OrdinaryGoldenGenus

/-- The concrete abstract upper and lower additive class models.
These are not class groups of an asserted number field. -/
abbrev Upper := ZMod 27 × ZMod 9 × ZMod 3 × ZMod 3 × ZMod 3
abbrev Lower := ZMod 9 × ZMod 3

private def down279 : ZMod 27 →+ ZMod 9 :=
  (ZMod.castHom (by decide +kernel : 9 ∣ 27) (ZMod 9)).toAddMonoidHom
private def down93 : ZMod 9 →+ ZMod 3 :=
  (ZMod.castHom (by decide +kernel : 3 ∣ 9) (ZMod 3)).toAddMonoidHom
private def up927 : ZMod 9 →+ ZMod 27 where
  toFun a := 3*(a.val : ZMod 27)
  map_zero' := by decide +kernel
  map_add' := by decide +kernel
private def up39 : ZMod 3 →+ ZMod 9 where
  toFun a := 3*(a.val : ZMod 9)
  map_zero' := by decide +kernel
  map_add' := by decide +kernel

private def bcoord : Upper →+ ZMod 27 := AddMonoidHom.fst _ _
private def ecoord : Upper →+ ZMod 9 :=
  (AddMonoidHom.fst _ _).comp (AddMonoidHom.snd _ _)
private def zcoord : Upper →+ ZMod 3 :=
  (AddMonoidHom.fst _ _).comp ((AddMonoidHom.snd _ _).comp (AddMonoidHom.snd _ _))
private def jcoord : Upper →+ ZMod 3 :=
  (AddMonoidHom.fst _ _).comp
    ((AddMonoidHom.snd _ _).comp ((AddMonoidHom.snd _ _).comp (AddMonoidHom.snd _ _)))
private def kcoord : Upper →+ ZMod 3 :=
  (AddMonoidHom.snd _ _).comp
    ((AddMonoidHom.snd _ _).comp ((AddMonoidHom.snd _ _).comp (AddMonoidHom.snd _ _)))

/-- Actual Cayley coordinate matrix of the upper model. In coordinates
(b,e,z,j,k), y sends the vector to (-3e,b+3z-3k,e,z,j), with
reductions in the indicated additive cyclic factors. -/
def upperY : AddMonoid.End Upper :=
  (-(up927.comp ecoord)).prod
    (((down279.comp bcoord)+(up39.comp zcoord)-(up39.comp kcoord)).prod
      ((down93.comp ecoord).prod (zcoord.prod jcoord)))

def upperTau : AddMonoid.End Upper :=
  bcoord.prod ((-ecoord).prod (zcoord.prod ((-jcoord).prod kcoord)))

def upperGenus : Upper →+ ZMod 9 :=
  down279.comp bcoord+up39.comp zcoord

def lowerNorm : Upper →+ Lower :=
  (down279.comp bcoord).prod (down93.comp ecoord)

def lowerY : AddMonoid.End Lower :=
  (-(up39.comp (AddMonoidHom.snd _ _))).prod
    (down93.comp (AddMonoidHom.fst _ _))

/-- Literal coordinate matrix of the finite geometric inverse of
1-y, not division of torsion coordinates. The Cayley identity below
verifies the rotation (1+y)/(1-y). -/
def upperSigma : AddMonoid.End Upper :=
  let down273 := down93.comp down279
  let up327 := up927.comp up39
  (13 • bcoord+4 • (up927.comp ecoord)+2 • (up327.comp jcoord)+2 • (up327.comp kcoord)).prod
    ((5 • (down279.comp bcoord)+4 • ecoord+up39.comp jcoord+up39.comp kcoord).prod
      ((2 • (down273.comp bcoord)+2 • (down93.comp ecoord)+zcoord).prod
        ((2 • (down273.comp bcoord)+2 • (down93.comp ecoord)+2 • zcoord+jcoord).prod
          (2 • (down273.comp bcoord)+2 • (down93.comp ecoord)+2 • zcoord+2 • jcoord+kcoord))))

def lowerSigma : AddMonoid.End Lower :=
  (4 • (AddMonoidHom.fst _ _)+up39.comp (AddMonoidHom.snd _ _)).prod
    (2 • (down93.comp (AddMonoidHom.fst _ _))+AddMonoidHom.snd _ _)

def upperB : Upper := (1,0,0,0,0)
def lowerB : Lower := (1,0)
def upperMark : Upper := 3 • upperB+power upperY 4 upperB

private def liftLower (a : Lower) : Upper := (a.1.val,a.2.val,0,0,0)

private def liftGenusKernel (a : Upper) : Upper :=
  (a.2.1.val,-((a.1.val/3 : ℕ) : ZMod 9),a.2.2.2.1,
    a.2.2.2.2,a.2.2.2.1)

private def relativeTrace (a : Upper) : Upper :=
  a+power upperSigma 3 a+power upperSigma 6 a

private def upperBasis : Fin 5 → Upper := fun i =>
  if i=0 then (1,0,0,0,0) else if i=1 then (0,1,0,0,0) else
  if i=2 then (0,0,1,0,0) else if i=3 then (0,0,0,1,0) else (0,0,0,0,1)

private theorem upperBasis_decompose (a : Upper) :
    a=a.1.val • upperBasis 0+a.2.1.val • upperBasis 1+
      a.2.2.1.val • upperBasis 2+a.2.2.2.1.val • upperBasis 3+
      a.2.2.2.2.val • upperBasis 4 := by
  rcases a with ⟨b,e,z,j,k⟩
  norm_num [upperBasis,nsmul_eq_mul,ZMod.natCast_zmod_val]

private theorem upperHom_eq {A : Type*} [AddCommGroup A]
    (f g : Upper →+ A) (h : ∀ i : Fin 5,f (upperBasis i)=g (upperBasis i)) :
    f=g := by
  ext a
  conv_lhs => rw [upperBasis_decompose a]
  conv_rhs => rw [upperBasis_decompose a]
  simp only [map_add,map_nsmul,h]

private theorem ordinary_power_end {A : Type*} [AddCommGroup A]
    (Y : AddMonoid.End A) (n : ℕ) (a : A) : (Y^n) a=power Y n a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ']
    change Y ((Y^n) a)=Y (power Y n a)
    rw [ih]

private def traceEnd {A : Type*} [AddCommGroup A] (S : AddMonoid.End A) :
    ℕ → AddMonoid.End A
  | 0 => 0
  | n+1 => traceEnd S n+S^n
private theorem traceEnd_apply {A : Type*} [AddCommGroup A]
    (S : AddMonoid.End A) (n : ℕ) (a : A) : traceEnd S n a=trace S n a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change traceEnd S n a+(S^n) a=trace S n a+power S n a
    rw [ih,ordinary_power_end]

private def sigma3 : AddMonoid.End Upper :=
  let down273 := down93.comp down279
  let up327 := up927.comp up39
  (19 • bcoord+3 • (up927.comp ecoord)+2 • (up327.comp jcoord)).prod
    ((6 • (down279.comp bcoord)+ecoord+up39.comp zcoord).prod
      (zcoord.prod ((2 • (down273.comp bcoord)+jcoord).prod
        (2 • (down93.comp ecoord)+kcoord))))

private def norm3 : AddMonoid.End Upper :=
  let down273 := down93.comp down279
  let up327 := up927.comp up39
  (18 • bcoord+6 • (up927.comp ecoord)+2 • (up327.comp zcoord)+
    2 • (up327.comp jcoord)+up327.comp kcoord).prod
    ((3 • (down279.comp bcoord)+3 • ecoord+up39.comp zcoord+2 • (up39.comp jcoord)).prod
      ((down273).comp bcoord |>.prod
        ((2 • (down273.comp bcoord)+down93.comp ecoord).prod
          (2 • (down93.comp ecoord)+zcoord))))

private theorem sigma3_eq : upperSigma^3=sigma3 := by
  apply upperHom_eq
  decide +kernel

private theorem norm3_eq : traceEnd upperSigma 3=norm3 := by
  apply upperHom_eq
  decide +kernel

private theorem traceEnd_add {A : Type*} [AddCommGroup A]
    (S : AddMonoid.End A) (m n : ℕ) :
    traceEnd S (m+n)=traceEnd S m+traceEnd S n*S^m := by
  induction n with
  | zero => simp [traceEnd]
  | succ n ih =>
    change traceEnd S (m+n)+S^(m+n)=traceEnd S m+(traceEnd S n+S^n)*S^m
    rw [ih,add_mul,←pow_add,Nat.add_comm m n,add_assoc]

private theorem sigma6_eq : upperSigma^6=sigma3^2 := by
  change upperSigma^(3*2)=sigma3^2
  rw [pow_mul,sigma3_eq]

private theorem sigma9_eq : upperSigma^9=sigma3^3 := by
  change upperSigma^(3*3)=sigma3^3
  rw [pow_mul,sigma3_eq]

private theorem trace9_eq : traceEnd upperSigma 9=norm3+norm3*sigma3+norm3*sigma3^2 := by
  have h6 : traceEnd upperSigma 6=norm3+norm3*sigma3 := by
    change traceEnd upperSigma (3+3)=_
    rw [traceEnd_add,norm3_eq,sigma3_eq]
  change traceEnd upperSigma (6+3)=_
  rw [traceEnd_add,h6,norm3_eq,sigma6_eq]

private theorem protected_norm3 (a : Upper) : trace upperSigma 3 a=norm3 a := by
  rw [←traceEnd_apply,norm3_eq]

private theorem protected_sigma3 (a : Upper) : power upperSigma 3 a=sigma3 a := by
  rw [←ordinary_power_end,sigma3_eq]

private theorem protected_sigma6 (a : Upper) : power upperSigma 6 a=(sigma3^2) a := by
  rw [←ordinary_power_end,sigma6_eq]


private def y3 : AddMonoid.End Upper :=
  let up327 := up927.comp up39
  (up327.comp jcoord).prod
    ((2 • (up39.comp zcoord)).prod
      ((0 : Upper →+ ZMod 3).prod
        (((down93.comp down279).comp bcoord).prod (down93.comp ecoord))))

private def y4 : AddMonoid.End Upper :=
  ((up927.comp up39).comp zcoord).prod
    ((6 • ecoord).prod ((0 : Upper →+ ZMod 3).prod
      ((0 : Upper →+ ZMod 3).prod ((down93.comp down279).comp bcoord))))

private theorem y3_eq : upperY^3=y3 := by
  apply upperHom_eq
  decide +kernel
private theorem y4_eq : upperY^4=y4 := by
  calc
    upperY^4=upperY*upperY^3 := pow_succ' _ _
    _=upperY*y3 := by rw [y3_eq]
    _=y4 := by apply upperHom_eq; decide +kernel

private theorem upper_nilpotent : upperY^7=0 := by
  calc
    upperY^7=upperY^3*upperY^4 := pow_add upperY 3 4
    _=y3*y4 := by rw [y3_eq,y4_eq]
    _=0 := by apply upperHom_eq; decide +kernel

private theorem upper_rotation_order : upperSigma^9=1 := by
  rw [sigma9_eq]
  apply upperHom_eq
  decide +kernel

private theorem upper_trace_zero : traceEnd upperSigma 9=0 := by
  rw [trace9_eq]
  apply upperHom_eq
  decide +kernel

private theorem upper_reflection_sandwich :
    upperSigma*(upperTau*upperSigma)=upperTau := by
  apply upperHom_eq
  decide +kernel

private theorem power_succ_right {A : Type*} [AddCommGroup A]
    (S : A →+ A) (n : ℕ) (a : A) :
    power S (n+1) a=power S n (S a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change S (power S (n+1) a)=S (power S n (S a))
    rw [ih]

private theorem upper_power_order (a : Upper) : power upperSigma 9 a=a := by
  have h := congrArg (fun f : AddMonoid.End Upper=>f a) upper_rotation_order
  simpa [ordinary_power_end] using h

private theorem upper_reflection_power (a : Upper) :
    upperTau (upperSigma a)=power upperSigma 8 (upperTau a) := by
  have h := congrArg (fun f : AddMonoid.End Upper=>f a) upper_reflection_sandwich
  change upperSigma (upperTau (upperSigma a))=upperTau a at h
  calc
    _=power upperSigma 9 (upperTau (upperSigma a)) := (upper_power_order _).symm
    _=power upperSigma 8 (upperSigma (upperTau (upperSigma a))) :=
      power_succ_right upperSigma 8 _
    _=_ := by rw [h]

private theorem upper_cayley :
    upperSigma + -(1 : AddMonoid.End Upper)=upperSigma*upperY+upperY := by
  apply upperHom_eq
  decide +kernel
private theorem upper_anti :
    upperTau*upperY= -(upperY*upperTau) := by
  apply upperHom_eq
  decide +kernel
private theorem upper_tau_square :
    upperTau*upperTau=1 := by
  apply upperHom_eq
  decide +kernel
private theorem upper_genus_rotation :
    upperGenus.comp upperSigma=upperGenus := by
  apply upperHom_eq
  decide +kernel
private theorem upper_genus_reflection :
    upperGenus.comp upperTau=upperGenus := by
  apply upperHom_eq
  decide +kernel
private theorem lower_rotation_commutes :
    lowerNorm.comp upperSigma=lowerSigma.comp lowerNorm := by
  apply upperHom_eq
  decide +kernel
private theorem norm3_lower_zero :
    lowerNorm.comp norm3=0 := by
  apply upperHom_eq
  decide +kernel
private theorem norm3_elementary :
    (3 • norm3 : AddMonoid.End Upper)=0 := by
  apply upperHom_eq
  decide +kernel

private def normPreBasis : Fin 5 → Upper := fun i =>
  if i=0 then (0,0,0,0,1) else if i=1 then (0,0,0,2,2) else
  if i=2 then (1,1,1,0,0) else if i=3 then (0,1,1,2,1) else (0,0,1,1,2)

private theorem normPreBasis_spec :
    ∀ i : Fin 5, norm3 (normPreBasis i)=
      if i=0 then 9 • upperBasis 0 else if i=1 then 3 • upperBasis 1 else upperBasis i := by
  decide +kernel

private theorem norm_kernel_constructive (a : Upper) :
    lowerNorm a=0 ↔ ∃ b : Upper,trace upperSigma 3 b=a := by
  constructor
  · intro h
    have hB : (a.1.val : ZMod 9)=0 := by
      have h' := congrArg Prod.fst h
      change ZMod.castHom (by decide : 9 ∣ 27) (ZMod 9) a.1=0 at h'
      simpa only [ZMod.castHom_apply,ZMod.cast_eq_val] using h'
    have hE : (a.2.1.val : ZMod 3)=0 := by
      have h' := congrArg Prod.snd h
      change ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3) a.2.1=0 at h'
      simpa only [ZMod.castHom_apply,ZMod.cast_eq_val] using h'
    have hBdiv := (ZMod.natCast_eq_zero_iff _ _).mp hB
    have hEdiv := (ZMod.natCast_eq_zero_iff _ _).mp hE
    have hdec : a=(a.1.val/9) • (9 • upperBasis 0)+
        (a.2.1.val/3) • (3 • upperBasis 1)+a.2.2.1.val • upperBasis 2+
        a.2.2.2.1.val • upperBasis 3+a.2.2.2.2.val • upperBasis 4 := by
      rw [←mul_nsmul,←mul_nsmul,Nat.mul_div_cancel' hBdiv,Nat.mul_div_cancel' hEdiv]
      exact upperBasis_decompose a
    refine ⟨(a.1.val/9) • normPreBasis 0+(a.2.1.val/3) • normPreBasis 1+
      a.2.2.1.val • normPreBasis 2+a.2.2.2.1.val • normPreBasis 3+
      a.2.2.2.2.val • normPreBasis 4,?_⟩
    rw [protected_norm3]
    simp only [map_add,map_nsmul,normPreBasis_spec]
    simpa using hdec.symm
  · rintro ⟨b,rfl⟩
    rw [protected_norm3]
    exact congrArg (fun f : Upper →+ Lower=>f b) norm3_lower_zero

/-- Exact torsion-coordinate carriers, of cardinalities 3^5 and 3^2.
Their literal embeddings exhibit the additive rank contrast. -/
abbrev UpperTorsion := ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3
abbrev LowerTorsion := ZMod 3 × ZMod 3

private def up327 : ZMod 3 →+ ZMod 27 := up927.comp up39

def upperTorsionMap (v : UpperTorsion) : Upper :=
  (up327 v.1,up39 v.2.1,v.2.2.1,v.2.2.2.1,v.2.2.2.2)
def lowerTorsionMap (v : LowerTorsion) : Lower := (up39 v.1,v.2)

private theorem torsion27 : ∀ a : ZMod 27,3 • a=0 ↔ ∃ v : ZMod 3,up327 v=a := by
  decide +kernel
private theorem torsion9 : ∀ a : ZMod 9,3 • a=0 ↔ ∃ v : ZMod 3,up39 v=a := by
  decide +kernel
private theorem torsion3 : ∀ a : ZMod 3,3 • a=0 := by decide +kernel
private theorem up327_inj : Function.Injective up327 := by decide +kernel
private theorem up39_inj : Function.Injective up39 := by decide +kernel

private theorem upper_torsion_exact :
    Function.Injective upperTorsionMap ∧
    ∀ a : Upper,3 • a=0 ↔ ∃ v : UpperTorsion,upperTorsionMap v=a := by
  constructor
  · rintro ⟨a,b,c,d,e⟩ ⟨a',b',c',d',e'⟩ h
    have ha : up327 a=up327 a' := congrArg Prod.fst h
    have hb : up39 b=up39 b' := congrArg (fun x : Upper=>x.2.1) h
    have hc : c=c' := congrArg (fun x : Upper=>x.2.2.1) h
    have hd : d=d' := congrArg (fun x : Upper=>x.2.2.2.1) h
    have he : e=e' := congrArg (fun x : Upper=>x.2.2.2.2) h
    rw [up327_inj ha,up39_inj hb,hc,hd,he]
  · rintro ⟨a,b,c,d,e⟩
    constructor
    · intro h
      have ha : 3 • a=0 := congrArg Prod.fst h
      have hb : 3 • b=0 := congrArg (fun x : Upper=>x.2.1) h
      obtain ⟨u,hu⟩ := (torsion27 a).mp ha
      obtain ⟨v,hv⟩ := (torsion9 b).mp hb
      exact ⟨(u,v,c,d,e),by simp [upperTorsionMap,hu,hv]⟩
    · rintro ⟨⟨u,v,w,x,y⟩,h⟩
      rw [←h]
      have hu := (torsion27 (up327 u)).mpr ⟨u,rfl⟩
      have hv := (torsion9 (up39 v)).mpr ⟨v,rfl⟩
      change (3 • up327 u,3 • up39 v,3 • w,3 • x,3 • y)=(0,0,0,0,0)
      rw [hu,hv,torsion3,torsion3,torsion3]

private theorem lower_torsion_exact :
    Function.Injective lowerTorsionMap ∧
    ∀ a : Lower,3 • a=0 ↔ ∃ v : LowerTorsion,lowerTorsionMap v=a := by
  constructor
  · rintro ⟨a,b⟩ ⟨c,d⟩ h
    exact Prod.ext (up39_inj (congrArg Prod.fst h)) (congrArg (fun x : Lower=>x.2) h)
  · rintro ⟨a,b⟩
    constructor
    · intro h
      obtain ⟨u,hu⟩ := (torsion9 a).mp (congrArg Prod.fst h)
      exact ⟨(u,b),by simp [lowerTorsionMap,hu]⟩
    · rintro ⟨⟨u,v⟩,h⟩
      rw [←h]
      change (3 • up39 u,3 • v)=(0,0)
      rw [(torsion9 (up39 u)).mpr ⟨u,rfl⟩,torsion3]

private theorem genus_y_zero : upperGenus.comp upperY=0 := by
  apply upperHom_eq
  decide +kernel

private theorem genus_kernel_constructive (a : Upper) :
    upperGenus a=0 ↔ ∃ b : Upper,upperY b=a := by
  constructor
  · intro h
    rcases a with ⟨b,e,z,j,k⟩
    have hsmall : ∀ (v : ZMod 27) (w : ZMod 3),
        down279 v+up39 w=0 →
        -up927 (-((v.val/3 : ℕ) : ZMod 9))=v ∧
          down93 (-((v.val/3 : ℕ) : ZMod 9))=w := by decide +kernel
    have he : ∀ v : ZMod 9,down279 (v.val : ZMod 27)=v := by decide +kernel
    change down279 b+up39 z=0 at h
    obtain ⟨hb,hz⟩ := hsmall b z h
    refine ⟨liftGenusKernel (b,e,z,j,k),?_⟩
    change (-up927 (-((b.val/3 : ℕ) : ZMod 9)),
      down279 (e.val : ZMod 27)+up39 j-up39 j,
      down93 (-((b.val/3 : ℕ) : ZMod 9)),j,k)=(b,e,z,j,k)
    rw [hb,hz,he,add_sub_cancel_right]
  · rintro ⟨b,rfl⟩
    exact congrArg (fun f : Upper →+ ZMod 9=>f b) genus_y_zero

private def relativeH : AddMonoid.End Upper :=
  1+sigma3+sigma3^2

private theorem relativeH_apply (a : Upper) : relativeH a=relativeTrace a := by
  change a+sigma3 a+(sigma3^2) a=_
  rw [relativeTrace,protected_sigma3,protected_sigma6]

private theorem relativeH_kills_kernel : relativeH*norm3=0 := by
  apply upperHom_eq
  decide +kernel

private theorem relativeH_lower : lowerNorm.comp relativeH=3 • lowerNorm := by
  apply upperHom_eq
  decide +kernel

private theorem extension_factor (a : Upper) :
    lowerNorm (relativeTrace a)=3 • lowerNorm a ∧
      relativeTrace (liftLower (lowerNorm a))=relativeTrace a := by
  have hl : ∀ a : Lower,lowerNorm (liftLower a)=a := by decide +kernel
  constructor
  · rw [←relativeH_apply]
    exact congrArg (fun f : Upper →+ Lower=>f a) relativeH_lower
  · let b := liftLower (lowerNorm a)
    have hk : lowerNorm (a-b)=0 := by rw [map_sub,show lowerNorm b=lowerNorm a from hl _,sub_self]
    obtain ⟨c,hc⟩ := (norm_kernel_constructive _).mp hk
    rw [protected_norm3] at hc
    have hh : relativeH (a-b)=0 := by
      rw [←hc]
      exact congrArg (fun f : AddMonoid.End Upper=>f c) relativeH_kills_kernel
    rw [map_sub] at hh
    exact (relativeH_apply b).symm.trans ((sub_eq_zero.mp hh).symm.trans (relativeH_apply a))

private theorem upper_orbit_generator (a : Upper) :
    a=(a.1.val+3*a.2.2.1.val) • upperB+
      a.2.1.val • power upperY 1 upperB+
      a.2.2.1.val • power upperY 2 upperB+
      a.2.2.2.1.val • power upperY 3 upperB+
      a.2.2.2.2.val • power upperY 4 upperB := by
  have h0 : upperBasis 0=upperB := by decide +kernel
  have h1 : upperBasis 1=power upperY 1 upperB := by decide +kernel
  have h2 : upperBasis 2=3 • upperB+power upperY 2 upperB := by decide +kernel
  have h3 : upperBasis 3=power upperY 3 upperB := by decide +kernel
  have h4 : upperBasis 4=power upperY 4 upperB := by decide +kernel
  calc
    a=_ := upperBasis_decompose a
    _=_ := by
      rw [h0,h1,h2,h3,h4]
      simp only [nsmul_add,←mul_nsmul,add_nsmul]
      abel

private theorem fixed_mark_constructive (a : Upper) (h : upperY a=0) :
    a=(a.1.val/3) • upperMark := by
  rcases a with ⟨b,e,z,j,k⟩
  have he : e=0 := by
    have hh : -up927 e=0 := congrArg Prod.fst h
    have hinj : Function.Injective up927 := by decide +kernel
    apply hinj
    simpa using hh
  have hz : z=0 := congrArg (fun a : Upper=>a.2.2.2.1) h
  have hj : j=0 := congrArg (fun a : Upper=>a.2.2.2.2) h
  have hb : down279 b-up39 k=0 := by
    have hh : down279 b+up39 z-up39 k=0 := congrArg (fun a : Upper=>a.2.1) h
    simpa [hz] using hh
  have ht : ∀ (v : ZMod 27) (w : ZMod 3),down279 v-up39 w=0 →
      ((v,0,0,0,w) : Upper)=(v.val/3) • upperMark := by decide +kernel
  simpa [he,hz,hj] using ht b k hb

private theorem lower_kernel_torsion (a : Upper) : lowerNorm a=0 ↔ 3 • a=0 := by
  have h27 : ∀ v : ZMod 27,down279 v=0 ↔ 3 • v=0 := by decide +kernel
  have h9 : ∀ v : ZMod 9,down93 v=0 ↔ 3 • v=0 := by decide +kernel
  rcases a with ⟨b,e,z,j,k⟩
  constructor
  · intro h
    have hb : down279 b=0 := congrArg Prod.fst h
    have he : down93 e=0 := congrArg Prod.snd h
    change (3 • b,3 • e,3 • z,3 • j,3 • k)=(0,0,0,0,0)
    rw [(h27 b).mp hb,(h9 e).mp he,torsion3,torsion3,torsion3]
  · intro h
    have hb : 3 • b=0 := congrArg Prod.fst h
    have he : 3 • e=0 := congrArg (fun a : Upper=>a.2.1) h
    change (down279 b,down93 e)=(0,0)
    rw [(h27 b).mpr hb,(h9 e).mpr he]

private theorem upper_genus_surj : Function.Surjective upperGenus := by
  have h : ∀ a : ZMod 9,upperGenus (a.val,0,0,0,0)=a := by decide +kernel
  intro a
  exact ⟨(a.val,0,0,0,0),h a⟩

set_option maxHeartbeats 1000000 in
/-- The actual abstract two-level countermodel: exact norm-kernel
transport, ordinary power and trace, Cayley reflection, primitive
generator chains and torsion-coordinate rank mismatch. No whole
carrier search is used and no number-field realization is asserted. -/
theorem actual_deep_boundary_countermodel :
    (∀ a : Upper,power upperY 7 a=0 ∧ power upperSigma 9 a=a ∧ trace upperSigma 9 a=0) ∧
    (∀ a : Upper,upperTau (upperTau a)=a ∧
      upperTau (upperSigma a)=power upperSigma 8 (upperTau a) ∧
      upperSigma a-a=upperSigma (upperY a)+upperY a ∧
      upperTau (upperY a)= -upperY (upperTau a)) ∧
    (∀ a : Upper,upperGenus (upperSigma a)=upperGenus a ∧
      upperGenus (upperTau a)=upperGenus a ∧
      lowerNorm (upperSigma a)=lowerSigma (lowerNorm a)) ∧
    (∀ a : Upper,upperGenus a=0 ↔ ∃ b : Upper,upperY b=a) ∧
    Function.Surjective upperGenus ∧ Function.Surjective lowerNorm ∧
    (∀ a : Upper,lowerNorm a=0 ↔ ∃ b : Upper,trace upperSigma 3 b=a) ∧
    (∀ a : Upper,lowerNorm a=0 ↔ 3 • a=0) ∧
    (∀ a : Upper,3 • trace upperSigma 3 a=0) ∧
    (∀ a : Upper,lowerNorm (relativeTrace a)=3 • lowerNorm a ∧
      relativeTrace (liftLower (lowerNorm a))=relativeTrace a) ∧
    (∀ a : Lower,power lowerSigma 3 a=a ∧ trace lowerSigma 3 a=0) ∧
    (power lowerY 3 lowerB=0 ∧ power lowerY 2 lowerB≠0 ∧
      trace lowerSigma 3 lowerB=0 ∧
      power upperY 5 (trace upperSigma 3 upperB)=0 ∧
      power upperY 4 (trace upperSigma 3 upperB)≠0) ∧
    (∀ a : Upper,a=(a.1.val+3*a.2.2.1.val) • upperB+
      a.2.1.val • power upperY 1 upperB+
      a.2.2.1.val • power upperY 2 upperB+
      a.2.2.2.1.val • power upperY 3 upperB+
      a.2.2.2.2.val • power upperY 4 upperB) ∧
    (upperY upperMark=0 ∧ upperTau upperMark=upperMark ∧ upperGenus upperMark=3 ∧
      9 • upperMark=0 ∧ 3 • upperMark≠0 ∧
      lowerNorm upperMark≠0 ∧ 3 • lowerNorm upperMark=0) ∧
    (∀ a : Upper,upperY a=0 → a=(a.1.val/3) • upperMark) ∧
    (Function.Injective upperTorsionMap ∧
      ∀ a : Upper,3 • a=0 ↔ ∃ v : UpperTorsion,upperTorsionMap v=a) ∧
    (Function.Injective lowerTorsionMap ∧
      ∀ a : Lower,3 • a=0 ↔ ∃ v : LowerTorsion,lowerTorsionMap v=a) ∧
    Fintype.card Upper=6561 ∧ Fintype.card Lower=27 ∧
    Fintype.card UpperTorsion=243 ∧ Fintype.card LowerTorsion=9 := by
  refine ⟨?_,?_,?_,genus_kernel_constructive,upper_genus_surj,?_,norm_kernel_constructive,
    lower_kernel_torsion,?_,extension_factor,?_,?_,upper_orbit_generator,?_,fixed_mark_constructive,
    upper_torsion_exact,lower_torsion_exact,?_,?_,?_,?_⟩
  · intro a
    have hY := congrArg (fun f : AddMonoid.End Upper=>f a) upper_nilpotent
    have hS := congrArg (fun f : AddMonoid.End Upper=>f a) upper_rotation_order
    have hT := congrArg (fun f : AddMonoid.End Upper=>f a) upper_trace_zero
    exact ⟨by simpa [ordinary_power_end] using hY,
      by simpa [ordinary_power_end] using hS,by simpa [traceEnd_apply] using hT⟩
  · intro a
    have hτ := congrArg (fun f : AddMonoid.End Upper=>f a) upper_tau_square
    have hC := congrArg (fun f : AddMonoid.End Upper=>f a) upper_cayley
    have hY := congrArg (fun f : AddMonoid.End Upper=>f a) upper_anti
    change upperTau (upperTau a)=a at hτ
    change upperSigma a+ -a=upperSigma (upperY a)+upperY a at hC
    exact ⟨hτ,upper_reflection_power a,by simpa only [sub_eq_add_neg] using hC,hY⟩
  · intro a
    exact ⟨congrArg (fun f : Upper →+ ZMod 9=>f a) upper_genus_rotation,
      congrArg (fun f : Upper →+ ZMod 9=>f a) upper_genus_reflection,
      congrArg (fun f : Upper →+ Lower=>f a) lower_rotation_commutes⟩
  · have h : ∀ a : Lower,lowerNorm (liftLower a)=a := by decide +kernel
    intro a
    exact ⟨liftLower a,h a⟩
  · intro a
    rw [protected_norm3]
    exact congrArg (fun f : AddMonoid.End Upper=>f a) norm3_elementary
  · decide +kernel
  · simp_rw [protected_norm3]
    decide +kernel
  · decide +kernel
  · simp [Upper,Fintype.card_prod,ZMod.card]
  · simp [Lower,Fintype.card_prod,ZMod.card]
  · simp [UpperTorsion,Fintype.card_prod,ZMod.card]
  · simp [LowerTorsion,Fintype.card_prod,ZMod.card]

#print axioms actual_deep_boundary_countermodel
end D5.S3.Arith.CyclotomicFields.DeepMarkedBoundaryModel
