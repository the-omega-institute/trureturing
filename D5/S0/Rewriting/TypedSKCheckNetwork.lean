/- GID: D5/S0/Rewriting/TypedSKCheckNetwork
   generality: I
   mirror-B: none(waiver:finite-state-control)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The annotated SK checker has an exact single-tape control quotient of 4008 states. -/

import D5.S0.Rewriting.TypedSKCheckMachine
import D5.S0.Rewriting.TypedSKCheckNetworkData

set_option autoImplicit false

namespace D5.S0.Rewriting.TypedSKCheckNetwork

open Complexity (Machine Symbol Tape Instruction)
open D5.S0.Computability
open TypedSKCheckMachine (checker)

private def original : Machine := Complexity.StackCompile.compile checker

private structure QuotientTable (m : Machine) where
  live : Fin (m.states + 1) → Prop
  image : Fin (m.states + 1) → Fin 4008
  representative : Fin 4008 → Fin (m.states + 1)
  startLive : live m.start
  startZero : image m.start = 0
  closed : ∀ q, live q → ∀ a w d next, m.code q a = .step w d next → live next
  agrees : ∀ q, live q → ∀ a,
    (m.code (representative (image q)) a).mapState image = (m.code q a).mapState image

private def quotientMachine (m : Machine) (cert : QuotientTable m) : Machine where
  states := 4007
  start := cert.image m.start
  code q a := (m.code (cert.representative q) a).mapState cert.image

private theorem preserve (m : Machine) (cert : QuotientTable m)
    (fuel : Nat) (q : Fin (m.states + 1)) (t : Tape) (hq : cert.live q) :
    Complexity.run (quotientMachine m cert) fuel ⟨cert.image q, t⟩ =
      Complexity.run m fuel ⟨q, t⟩ := by
  induction fuel generalizing q t with
  | zero => rfl
  | succ n ih =>
    simp only [Complexity.run, quotientMachine, cert.agrees q hq]
    cases hs : m.code q t.read with
    | halt b => rfl
    | step w d next =>
      exact ih next ((t.write w).move d) (cert.closed q hq t.read w d next hs)

private def classNumber (q : Fin (original.states + 1)) : Nat :=
  Nat.shiftRight (Data.classPage (q.val / 128)) (12 * (q.val % 128)) % 4096

private abbrev live (q : Fin (original.states + 1)) : Prop := classNumber q < 4008

private def image (q : Fin (original.states + 1)) : Fin 4008 :=
  if h : live q then ⟨classNumber q, h⟩ else 0

private def representative (c : Fin 4008) : Fin (original.states + 1) :=
  let x := Nat.shiftRight (Data.repPage (c.val / 128)) (16 * (c.val % 128)) % 65536
  ⟨x % (original.states + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩

private def successorOK : Instruction (original.states + 1) → Bool
  | .halt _ => true
  | .step _ _ q => decide (live q)

/-- Check the actual controller's instruction, including the decision at a
halt and all three fields at a move. A representative agrees with itself. -/
private def edgeOK (q : Fin (original.states + 1)) (a : Symbol) : Bool :=
  let i := original.code q a
  successorOK i &&
    (if q = representative (image q) then true
     else decide ((original.code (representative (image q)) a).mapState image = i.mapState image))

private def rowOK (n : Nat) : Bool :=
  if h : n < original.states + 1 then
    let q : Fin (original.states + 1) := ⟨n, h⟩
    if live q then
      edgeOK q .blank && edgeOK q (.bit false) && edgeOK q (.bit true) && edgeOK q .sep
    else true
  else false

private def Checked (lo width : Nat) : Prop := ∀ i, i < width → rowOK (lo + i) = true

private theorem block (lo width : Nat)
    (h : (List.range width).all (fun i => rowOK (lo + i)) = true) : Checked lo width :=
  fun i hi => List.all_eq_true.mp h i (List.mem_range.mpr hi)

private theorem join (lo left right : Nat)
    (h₁ : Checked lo left) (h₂ : Checked (lo + left) right) :
    Checked lo (left + right) := by
  intro i hi
  by_cases h : i < left
  · exact h₁ i h
  · have eq : lo + i = lo + left + (i - left) := by omega
    rw [eq]
    exact h₂ (i - left) (by omega)

-- Divide the kernel checks into bounded intervals. Their union is the
private theorem allRows : Checked 0 18605 :=
  (join 0 9280 9325
    (join 0 4608 4672
      (join 0 2304 2304
        (join 0 1152 1152
          (join 0 576 576
            (join 0 256 320
              (join 0 128 128
                (join 0 64 64
                  (block 0 64 (by decide +kernel))
                  (block 64 64 (by decide +kernel)))
                (join 128 64 64
                  (block 128 64 (by decide +kernel))
                  (block 192 64 (by decide +kernel))))
              (join 256 128 192
                (join 256 64 64
                  (block 256 64 (by decide +kernel))
                  (block 320 64 (by decide +kernel)))
                (join 384 64 128
                  (block 384 64 (by decide +kernel))
                  (join 448 64 64
                    (block 448 64 (by decide +kernel))
                    (block 512 64 (by decide +kernel))))))
            (join 576 256 320
              (join 576 128 128
                (join 576 64 64
                  (block 576 64 (by decide +kernel))
                  (block 640 64 (by decide +kernel)))
                (join 704 64 64
                  (block 704 64 (by decide +kernel))
                  (block 768 64 (by decide +kernel))))
              (join 832 128 192
                (join 832 64 64
                  (block 832 64 (by decide +kernel))
                  (block 896 64 (by decide +kernel)))
                (join 960 64 128
                  (block 960 64 (by decide +kernel))
                  (join 1024 64 64
                    (block 1024 64 (by decide +kernel))
                    (block 1088 64 (by decide +kernel)))))))
          (join 1152 576 576
            (join 1152 256 320
              (join 1152 128 128
                (join 1152 64 64
                  (block 1152 64 (by decide +kernel))
                  (block 1216 64 (by decide +kernel)))
                (join 1280 64 64
                  (block 1280 64 (by decide +kernel))
                  (block 1344 64 (by decide +kernel))))
              (join 1408 128 192
                (join 1408 64 64
                  (block 1408 64 (by decide +kernel))
                  (block 1472 64 (by decide +kernel)))
                (join 1536 64 128
                  (block 1536 64 (by decide +kernel))
                  (join 1600 64 64
                    (block 1600 64 (by decide +kernel))
                    (block 1664 64 (by decide +kernel))))))
            (join 1728 256 320
              (join 1728 128 128
                (join 1728 64 64
                  (block 1728 64 (by decide +kernel))
                  (block 1792 64 (by decide +kernel)))
                (join 1856 64 64
                  (block 1856 64 (by decide +kernel))
                  (block 1920 64 (by decide +kernel))))
              (join 1984 128 192
                (join 1984 64 64
                  (block 1984 64 (by decide +kernel))
                  (block 2048 64 (by decide +kernel)))
                (join 2112 64 128
                  (block 2112 64 (by decide +kernel))
                  (join 2176 64 64
                    (block 2176 64 (by decide +kernel))
                    (block 2240 64 (by decide +kernel))))))))
        (join 2304 1152 1152
          (join 2304 576 576
            (join 2304 256 320
              (join 2304 128 128
                (join 2304 64 64
                  (block 2304 64 (by decide +kernel))
                  (block 2368 64 (by decide +kernel)))
                (join 2432 64 64
                  (block 2432 64 (by decide +kernel))
                  (block 2496 64 (by decide +kernel))))
              (join 2560 128 192
                (join 2560 64 64
                  (block 2560 64 (by decide +kernel))
                  (block 2624 64 (by decide +kernel)))
                (join 2688 64 128
                  (block 2688 64 (by decide +kernel))
                  (join 2752 64 64
                    (block 2752 64 (by decide +kernel))
                    (block 2816 64 (by decide +kernel))))))
            (join 2880 256 320
              (join 2880 128 128
                (join 2880 64 64
                  (block 2880 64 (by decide +kernel))
                  (block 2944 64 (by decide +kernel)))
                (join 3008 64 64
                  (block 3008 64 (by decide +kernel))
                  (block 3072 64 (by decide +kernel))))
              (join 3136 128 192
                (join 3136 64 64
                  (block 3136 64 (by decide +kernel))
                  (block 3200 64 (by decide +kernel)))
                (join 3264 64 128
                  (block 3264 64 (by decide +kernel))
                  (join 3328 64 64
                    (block 3328 64 (by decide +kernel))
                    (block 3392 64 (by decide +kernel)))))))
          (join 3456 576 576
            (join 3456 256 320
              (join 3456 128 128
                (join 3456 64 64
                  (block 3456 64 (by decide +kernel))
                  (block 3520 64 (by decide +kernel)))
                (join 3584 64 64
                  (block 3584 64 (by decide +kernel))
                  (block 3648 64 (by decide +kernel))))
              (join 3712 128 192
                (join 3712 64 64
                  (block 3712 64 (by decide +kernel))
                  (block 3776 64 (by decide +kernel)))
                (join 3840 64 128
                  (block 3840 64 (by decide +kernel))
                  (join 3904 64 64
                    (block 3904 64 (by decide +kernel))
                    (block 3968 64 (by decide +kernel))))))
            (join 4032 256 320
              (join 4032 128 128
                (join 4032 64 64
                  (block 4032 64 (by decide +kernel))
                  (block 4096 64 (by decide +kernel)))
                (join 4160 64 64
                  (block 4160 64 (by decide +kernel))
                  (block 4224 64 (by decide +kernel))))
              (join 4288 128 192
                (join 4288 64 64
                  (block 4288 64 (by decide +kernel))
                  (block 4352 64 (by decide +kernel)))
                (join 4416 64 128
                  (block 4416 64 (by decide +kernel))
                  (join 4480 64 64
                    (block 4480 64 (by decide +kernel))
                    (block 4544 64 (by decide +kernel)))))))))
      (join 4608 2304 2368
        (join 4608 1152 1152
          (join 4608 576 576
            (join 4608 256 320
              (join 4608 128 128
                (join 4608 64 64
                  (block 4608 64 (by decide +kernel))
                  (block 4672 64 (by decide +kernel)))
                (join 4736 64 64
                  (block 4736 64 (by decide +kernel))
                  (block 4800 64 (by decide +kernel))))
              (join 4864 128 192
                (join 4864 64 64
                  (block 4864 64 (by decide +kernel))
                  (block 4928 64 (by decide +kernel)))
                (join 4992 64 128
                  (block 4992 64 (by decide +kernel))
                  (join 5056 64 64
                    (block 5056 64 (by decide +kernel))
                    (block 5120 64 (by decide +kernel))))))
            (join 5184 256 320
              (join 5184 128 128
                (join 5184 64 64
                  (block 5184 64 (by decide +kernel))
                  (block 5248 64 (by decide +kernel)))
                (join 5312 64 64
                  (block 5312 64 (by decide +kernel))
                  (block 5376 64 (by decide +kernel))))
              (join 5440 128 192
                (join 5440 64 64
                  (block 5440 64 (by decide +kernel))
                  (block 5504 64 (by decide +kernel)))
                (join 5568 64 128
                  (block 5568 64 (by decide +kernel))
                  (join 5632 64 64
                    (block 5632 64 (by decide +kernel))
                    (block 5696 64 (by decide +kernel)))))))
          (join 5760 576 576
            (join 5760 256 320
              (join 5760 128 128
                (join 5760 64 64
                  (block 5760 64 (by decide +kernel))
                  (block 5824 64 (by decide +kernel)))
                (join 5888 64 64
                  (block 5888 64 (by decide +kernel))
                  (block 5952 64 (by decide +kernel))))
              (join 6016 128 192
                (join 6016 64 64
                  (block 6016 64 (by decide +kernel))
                  (block 6080 64 (by decide +kernel)))
                (join 6144 64 128
                  (block 6144 64 (by decide +kernel))
                  (join 6208 64 64
                    (block 6208 64 (by decide +kernel))
                    (block 6272 64 (by decide +kernel))))))
            (join 6336 256 320
              (join 6336 128 128
                (join 6336 64 64
                  (block 6336 64 (by decide +kernel))
                  (block 6400 64 (by decide +kernel)))
                (join 6464 64 64
                  (block 6464 64 (by decide +kernel))
                  (block 6528 64 (by decide +kernel))))
              (join 6592 128 192
                (join 6592 64 64
                  (block 6592 64 (by decide +kernel))
                  (block 6656 64 (by decide +kernel)))
                (join 6720 64 128
                  (block 6720 64 (by decide +kernel))
                  (join 6784 64 64
                    (block 6784 64 (by decide +kernel))
                    (block 6848 64 (by decide +kernel))))))))
        (join 6912 1152 1216
          (join 6912 576 576
            (join 6912 256 320
              (join 6912 128 128
                (join 6912 64 64
                  (block 6912 64 (by decide +kernel))
                  (block 6976 64 (by decide +kernel)))
                (join 7040 64 64
                  (block 7040 64 (by decide +kernel))
                  (block 7104 64 (by decide +kernel))))
              (join 7168 128 192
                (join 7168 64 64
                  (block 7168 64 (by decide +kernel))
                  (block 7232 64 (by decide +kernel)))
                (join 7296 64 128
                  (block 7296 64 (by decide +kernel))
                  (join 7360 64 64
                    (block 7360 64 (by decide +kernel))
                    (block 7424 64 (by decide +kernel))))))
            (join 7488 256 320
              (join 7488 128 128
                (join 7488 64 64
                  (block 7488 64 (by decide +kernel))
                  (block 7552 64 (by decide +kernel)))
                (join 7616 64 64
                  (block 7616 64 (by decide +kernel))
                  (block 7680 64 (by decide +kernel))))
              (join 7744 128 192
                (join 7744 64 64
                  (block 7744 64 (by decide +kernel))
                  (block 7808 64 (by decide +kernel)))
                (join 7872 64 128
                  (block 7872 64 (by decide +kernel))
                  (join 7936 64 64
                    (block 7936 64 (by decide +kernel))
                    (block 8000 64 (by decide +kernel)))))))
          (join 8064 576 640
            (join 8064 256 320
              (join 8064 128 128
                (join 8064 64 64
                  (block 8064 64 (by decide +kernel))
                  (block 8128 64 (by decide +kernel)))
                (join 8192 64 64
                  (block 8192 64 (by decide +kernel))
                  (block 8256 64 (by decide +kernel))))
              (join 8320 128 192
                (join 8320 64 64
                  (block 8320 64 (by decide +kernel))
                  (block 8384 64 (by decide +kernel)))
                (join 8448 64 128
                  (block 8448 64 (by decide +kernel))
                  (join 8512 64 64
                    (block 8512 64 (by decide +kernel))
                    (block 8576 64 (by decide +kernel))))))
            (join 8640 320 320
              (join 8640 128 192
                (join 8640 64 64
                  (block 8640 64 (by decide +kernel))
                  (block 8704 64 (by decide +kernel)))
                (join 8768 64 128
                  (block 8768 64 (by decide +kernel))
                  (join 8832 64 64
                    (block 8832 64 (by decide +kernel))
                    (block 8896 64 (by decide +kernel)))))
              (join 8960 128 192
                (join 8960 64 64
                  (block 8960 64 (by decide +kernel))
                  (block 9024 64 (by decide +kernel)))
                (join 9088 64 128
                  (block 9088 64 (by decide +kernel))
                  (join 9152 64 64
                    (block 9152 64 (by decide +kernel))
                    (block 9216 64 (by decide +kernel))))))))))
    (join 9280 4672 4653
      (join 9280 2304 2368
        (join 9280 1152 1152
          (join 9280 576 576
            (join 9280 256 320
              (join 9280 128 128
                (join 9280 64 64
                  (block 9280 64 (by decide +kernel))
                  (block 9344 64 (by decide +kernel)))
                (join 9408 64 64
                  (block 9408 64 (by decide +kernel))
                  (block 9472 64 (by decide +kernel))))
              (join 9536 128 192
                (join 9536 64 64
                  (block 9536 64 (by decide +kernel))
                  (block 9600 64 (by decide +kernel)))
                (join 9664 64 128
                  (block 9664 64 (by decide +kernel))
                  (join 9728 64 64
                    (block 9728 64 (by decide +kernel))
                    (block 9792 64 (by decide +kernel))))))
            (join 9856 256 320
              (join 9856 128 128
                (join 9856 64 64
                  (block 9856 64 (by decide +kernel))
                  (block 9920 64 (by decide +kernel)))
                (join 9984 64 64
                  (block 9984 64 (by decide +kernel))
                  (block 10048 64 (by decide +kernel))))
              (join 10112 128 192
                (join 10112 64 64
                  (block 10112 64 (by decide +kernel))
                  (block 10176 64 (by decide +kernel)))
                (join 10240 64 128
                  (block 10240 64 (by decide +kernel))
                  (join 10304 64 64
                    (block 10304 64 (by decide +kernel))
                    (block 10368 64 (by decide +kernel)))))))
          (join 10432 576 576
            (join 10432 256 320
              (join 10432 128 128
                (join 10432 64 64
                  (block 10432 64 (by decide +kernel))
                  (block 10496 64 (by decide +kernel)))
                (join 10560 64 64
                  (block 10560 64 (by decide +kernel))
                  (block 10624 64 (by decide +kernel))))
              (join 10688 128 192
                (join 10688 64 64
                  (block 10688 64 (by decide +kernel))
                  (block 10752 64 (by decide +kernel)))
                (join 10816 64 128
                  (block 10816 64 (by decide +kernel))
                  (join 10880 64 64
                    (block 10880 64 (by decide +kernel))
                    (block 10944 64 (by decide +kernel))))))
            (join 11008 256 320
              (join 11008 128 128
                (join 11008 64 64
                  (block 11008 64 (by decide +kernel))
                  (block 11072 64 (by decide +kernel)))
                (join 11136 64 64
                  (block 11136 64 (by decide +kernel))
                  (block 11200 64 (by decide +kernel))))
              (join 11264 128 192
                (join 11264 64 64
                  (block 11264 64 (by decide +kernel))
                  (block 11328 64 (by decide +kernel)))
                (join 11392 64 128
                  (block 11392 64 (by decide +kernel))
                  (join 11456 64 64
                    (block 11456 64 (by decide +kernel))
                    (block 11520 64 (by decide +kernel))))))))
        (join 11584 1152 1216
          (join 11584 576 576
            (join 11584 256 320
              (join 11584 128 128
                (join 11584 64 64
                  (block 11584 64 (by decide +kernel))
                  (block 11648 64 (by decide +kernel)))
                (join 11712 64 64
                  (block 11712 64 (by decide +kernel))
                  (block 11776 64 (by decide +kernel))))
              (join 11840 128 192
                (join 11840 64 64
                  (block 11840 64 (by decide +kernel))
                  (block 11904 64 (by decide +kernel)))
                (join 11968 64 128
                  (block 11968 64 (by decide +kernel))
                  (join 12032 64 64
                    (block 12032 64 (by decide +kernel))
                    (block 12096 64 (by decide +kernel))))))
            (join 12160 256 320
              (join 12160 128 128
                (join 12160 64 64
                  (block 12160 64 (by decide +kernel))
                  (block 12224 64 (by decide +kernel)))
                (join 12288 64 64
                  (block 12288 64 (by decide +kernel))
                  (block 12352 64 (by decide +kernel))))
              (join 12416 128 192
                (join 12416 64 64
                  (block 12416 64 (by decide +kernel))
                  (block 12480 64 (by decide +kernel)))
                (join 12544 64 128
                  (block 12544 64 (by decide +kernel))
                  (join 12608 64 64
                    (block 12608 64 (by decide +kernel))
                    (block 12672 64 (by decide +kernel)))))))
          (join 12736 576 640
            (join 12736 256 320
              (join 12736 128 128
                (join 12736 64 64
                  (block 12736 64 (by decide +kernel))
                  (block 12800 64 (by decide +kernel)))
                (join 12864 64 64
                  (block 12864 64 (by decide +kernel))
                  (block 12928 64 (by decide +kernel))))
              (join 12992 128 192
                (join 12992 64 64
                  (block 12992 64 (by decide +kernel))
                  (block 13056 64 (by decide +kernel)))
                (join 13120 64 128
                  (block 13120 64 (by decide +kernel))
                  (join 13184 64 64
                    (block 13184 64 (by decide +kernel))
                    (block 13248 64 (by decide +kernel))))))
            (join 13312 320 320
              (join 13312 128 192
                (join 13312 64 64
                  (block 13312 64 (by decide +kernel))
                  (block 13376 64 (by decide +kernel)))
                (join 13440 64 128
                  (block 13440 64 (by decide +kernel))
                  (join 13504 64 64
                    (block 13504 64 (by decide +kernel))
                    (block 13568 64 (by decide +kernel)))))
              (join 13632 128 192
                (join 13632 64 64
                  (block 13632 64 (by decide +kernel))
                  (block 13696 64 (by decide +kernel)))
                (join 13760 64 128
                  (block 13760 64 (by decide +kernel))
                  (join 13824 64 64
                    (block 13824 64 (by decide +kernel))
                    (block 13888 64 (by decide +kernel)))))))))
      (join 13952 2304 2349
        (join 13952 1152 1152
          (join 13952 576 576
            (join 13952 256 320
              (join 13952 128 128
                (join 13952 64 64
                  (block 13952 64 (by decide +kernel))
                  (block 14016 64 (by decide +kernel)))
                (join 14080 64 64
                  (block 14080 64 (by decide +kernel))
                  (block 14144 64 (by decide +kernel))))
              (join 14208 128 192
                (join 14208 64 64
                  (block 14208 64 (by decide +kernel))
                  (block 14272 64 (by decide +kernel)))
                (join 14336 64 128
                  (block 14336 64 (by decide +kernel))
                  (join 14400 64 64
                    (block 14400 64 (by decide +kernel))
                    (block 14464 64 (by decide +kernel))))))
            (join 14528 256 320
              (join 14528 128 128
                (join 14528 64 64
                  (block 14528 64 (by decide +kernel))
                  (block 14592 64 (by decide +kernel)))
                (join 14656 64 64
                  (block 14656 64 (by decide +kernel))
                  (block 14720 64 (by decide +kernel))))
              (join 14784 128 192
                (join 14784 64 64
                  (block 14784 64 (by decide +kernel))
                  (block 14848 64 (by decide +kernel)))
                (join 14912 64 128
                  (block 14912 64 (by decide +kernel))
                  (join 14976 64 64
                    (block 14976 64 (by decide +kernel))
                    (block 15040 64 (by decide +kernel)))))))
          (join 15104 576 576
            (join 15104 256 320
              (join 15104 128 128
                (join 15104 64 64
                  (block 15104 64 (by decide +kernel))
                  (block 15168 64 (by decide +kernel)))
                (join 15232 64 64
                  (block 15232 64 (by decide +kernel))
                  (block 15296 64 (by decide +kernel))))
              (join 15360 128 192
                (join 15360 64 64
                  (block 15360 64 (by decide +kernel))
                  (block 15424 64 (by decide +kernel)))
                (join 15488 64 128
                  (block 15488 64 (by decide +kernel))
                  (join 15552 64 64
                    (block 15552 64 (by decide +kernel))
                    (block 15616 64 (by decide +kernel))))))
            (join 15680 256 320
              (join 15680 128 128
                (join 15680 64 64
                  (block 15680 64 (by decide +kernel))
                  (block 15744 64 (by decide +kernel)))
                (join 15808 64 64
                  (block 15808 64 (by decide +kernel))
                  (block 15872 64 (by decide +kernel))))
              (join 15936 128 192
                (join 15936 64 64
                  (block 15936 64 (by decide +kernel))
                  (block 16000 64 (by decide +kernel)))
                (join 16064 64 128
                  (block 16064 64 (by decide +kernel))
                  (join 16128 64 64
                    (block 16128 64 (by decide +kernel))
                    (block 16192 64 (by decide +kernel))))))))
        (join 16256 1152 1197
          (join 16256 576 576
            (join 16256 256 320
              (join 16256 128 128
                (join 16256 64 64
                  (block 16256 64 (by decide +kernel))
                  (block 16320 64 (by decide +kernel)))
                (join 16384 64 64
                  (block 16384 64 (by decide +kernel))
                  (block 16448 64 (by decide +kernel))))
              (join 16512 128 192
                (join 16512 64 64
                  (block 16512 64 (by decide +kernel))
                  (block 16576 64 (by decide +kernel)))
                (join 16640 64 128
                  (block 16640 64 (by decide +kernel))
                  (join 16704 64 64
                    (block 16704 64 (by decide +kernel))
                    (block 16768 64 (by decide +kernel))))))
            (join 16832 256 320
              (join 16832 128 128
                (join 16832 64 64
                  (block 16832 64 (by decide +kernel))
                  (block 16896 64 (by decide +kernel)))
                (join 16960 64 64
                  (block 16960 64 (by decide +kernel))
                  (block 17024 64 (by decide +kernel))))
              (join 17088 128 192
                (join 17088 64 64
                  (block 17088 64 (by decide +kernel))
                  (block 17152 64 (by decide +kernel)))
                (join 17216 64 128
                  (block 17216 64 (by decide +kernel))
                  (join 17280 64 64
                    (block 17280 64 (by decide +kernel))
                    (block 17344 64 (by decide +kernel)))))))
          (join 17408 576 621
            (join 17408 256 320
              (join 17408 128 128
                (join 17408 64 64
                  (block 17408 64 (by decide +kernel))
                  (block 17472 64 (by decide +kernel)))
                (join 17536 64 64
                  (block 17536 64 (by decide +kernel))
                  (block 17600 64 (by decide +kernel))))
              (join 17664 128 192
                (join 17664 64 64
                  (block 17664 64 (by decide +kernel))
                  (block 17728 64 (by decide +kernel)))
                (join 17792 64 128
                  (block 17792 64 (by decide +kernel))
                  (join 17856 64 64
                    (block 17856 64 (by decide +kernel))
                    (block 17920 64 (by decide +kernel))))))
            (join 17984 320 301
              (join 17984 128 192
                (join 17984 64 64
                  (block 17984 64 (by decide +kernel))
                  (block 18048 64 (by decide +kernel)))
                (join 18112 64 128
                  (block 18112 64 (by decide +kernel))
                  (join 18176 64 64
                    (block 18176 64 (by decide +kernel))
                    (block 18240 64 (by decide +kernel)))))
              (join 18304 128 173
                (join 18304 64 64
                  (block 18304 64 (by decide +kernel))
                  (block 18368 64 (by decide +kernel)))
                (join 18432 64 109
                  (block 18432 64 (by decide +kernel))
                  (join 18496 64 45
                    (block 18496 64 (by decide +kernel))
                    (block 18560 45 (by decide +kernel)))))))))))

private theorem checkedEdge (q : Fin (original.states + 1)) (hq : live q) (a : Symbol) :
    edgeOK q a = true := by
  have hi : q.val < 18605 := q.isLt
  have row := allRows q.val hi
  simp only [Nat.zero_add, rowOK, dite_eq_left q.isLt, Fin.eta, if_pos hq,
    Bool.and_eq_true] at row
  cases a with
  | blank => exact row.1.1.1
  | bit b =>
    cases b
    · exact row.1.1.2
    · exact row.1.2
  | sep => exact row.2

/-- The input data are checked against the original instruction table before
they are used as a proof-carrying control quotient. -/
private def certificate : QuotientTable original where
  live := live
  image := image
  representative := representative
  startLive := by decide +kernel
  startZero := by decide +kernel
  closed := by
    intro q hq a w d next hs
    have h := checkedEdge q hq a
    simp only [edgeOK, Bool.and_eq_true, hs, successorOK, decide_eq_true_eq] at h
    exact h.1
  agrees := by
    intro q hq a
    by_cases eq : q = representative (image q)
    · rw [← eq]
    · have h := checkedEdge q hq a
      simp only [edgeOK, Bool.and_eq_true, if_neg eq, decide_eq_true_eq] at h
      exact h.2

private def compact : Machine := quotientMachine original certificate

private theorem compact_fits : compact.states + 1 ≤ 4096 := by
  change 4008 ≤ 4096
  decide +kernel

def network : WordNetwork.Program 4008 := WordNetwork.compile compact compact_fits

theorem compact_start : network.start = 0 := by decide +kernel

/-- The actual bit loader and all fuel budgets give the same complete
halt, or the same exhaustion, as the uncompressed ordinary compiler. -/
theorem network_run (fuel : Nat) (input : List Bool) :
    WordNetwork.run network fuel (WordNetwork.initial network input) =
      (Complexity.runInput (Complexity.StackCompile.compile checker) fuel input).map
        (fun (b, t) => Sum.inr (b, WordNetwork.encodeTape t)) := by
  let encodeResult : Option (Bool × Tape) → Option (WordNetwork.Fault ⊕ (Bool × WordNetwork.Tape)) :=
    fun result => result.map (fun (b, t) => Sum.inr (b, WordNetwork.encodeTape t))
  have initial : WordNetwork.initial network input =
      WordNetwork.encodeConfig compact compact_fits (Complexity.initial compact input) :=
    WordNetwork.initial_encode compact compact_fits input
  have compactRun : Complexity.run compact fuel (Complexity.initial compact input) =
      Complexity.runInput original fuel input :=
    preserve original certificate fuel original.start (Tape.ofInput input) certificate.startLive
  change WordNetwork.run network fuel (WordNetwork.initial network input) =
    encodeResult (Complexity.runInput original fuel input)
  calc
    _ = WordNetwork.run network fuel
        (WordNetwork.encodeConfig compact compact_fits (Complexity.initial compact input)) :=
      congrArg (WordNetwork.run network fuel) initial
    _ = encodeResult (Complexity.run compact fuel (Complexity.initial compact input)) :=
      WordNetwork.run_encode compact compact_fits fuel (Complexity.initial compact input)
    _ = _ := congrArg encodeResult compactRun

/-- Any finite actual stack execution has the same observation on the
fitting word network, with the original single-tape budget and output. -/
theorem stack_to_network (input : List Bool) (steps : Nat)
    (result : Bool × Complexity.StackMachine.Registers checker.stacks)
    (run : Complexity.StackMachine.runInput checker steps input = some result) :
    ∃ fuel tape, fuel ≤ Complexity.StackCompile.budget checker input.length steps ∧
      WordNetwork.run network fuel (WordNetwork.initial network input) =
        some (.inr (result.1, WordNetwork.encodeTape tape)) ∧
      tape.output = result.2 0 ∧ tape.size ≤ input.length + 2 * fuel := by
  obtain ⟨fuel, tape, budget, physical, observed⟩ :=
    Complexity.StackCompile.simulate checker steps input result run
  have space := Complexity.run_size_le (Complexity.StackCompile.compile checker)
    fuel (Complexity.initial _ input) (result.1, tape) physical
  refine ⟨fuel, tape, budget, ?_, observed, ?_⟩
  · simpa only [physical, Option.map_some] using network_run fuel input
  · simpa only [Complexity.initial, Tape.size_ofInput] using space

/-- A missing token or an extra packet is observed as the malformed
result. No inference result can hide a later grammar error. -/
theorem network_malformed (input : List Bool) (invalid : TypedSKCodec.decodeInput input = none) :
    ∃ fuel tape,
      fuel ≤ Complexity.StackCompile.budget checker input.length (22 * input.length + 18) ∧
      WordNetwork.run network fuel (WordNetwork.initial network input) =
        some (.inr (false, WordNetwork.encodeTape tape)) ∧
      tape.output = TypedSKCodec.encodeResult .malformed ∧
      tape.size ≤ input.length + 2 * fuel := by
  obtain ⟨steps, registers, size, source, payload⟩ :=
    TypedSKCheckMachine.checker_malformed input invalid
  obtain ⟨fuel, tape, budget, observation, output, space⟩ :=
    stack_to_network input steps (false, registers) source
  exact ⟨fuel, tape, le_trans budget (Complexity.StackCompile.budget_mono checker _ size),
    observation, output.trans payload, space⟩

/-- Every raw input has a finite execution with the original annotated
checker result. The finite-control network exposes the same code on its
actual terminal tape, including both forms of rejection. -/
theorem checker_network_total (input : List Bool) :
    let result := TypedSKCodec.checkInput input
    let decision := match result with
      | .accepted _ => true
      | .malformed => false
      | .rejected => false
    ∃ steps fuel tape registers,
      Complexity.StackMachine.runInput checker steps input = some (decision, registers) ∧
      fuel ≤ Complexity.StackCompile.budget checker input.length
        (TypedSKCheckMachine.stackBudget input.length) ∧
      WordNetwork.run network fuel (WordNetwork.initial network input) =
        some (.inr (decision, WordNetwork.encodeTape tape)) ∧
      tape.output = TypedSKCodec.encodeResult result ∧
      tape.size ≤ input.length + 2 * fuel := by
  obtain ⟨steps, registers, bound, source, payload⟩ := TypedSKCheckMachine.checker_total input
  obtain ⟨fuel, tape, budget, observation, output, size⟩ := stack_to_network input steps _ source
  have lengthBudget := Complexity.StackCompile.budget_mono checker input.length bound
  exact ⟨steps, fuel, tape, registers, source, le_trans budget lengthBudget,
    observation, output.trans payload, size⟩

/-- All successful observations, at any budget, carry the same codec
decision and result. Fuel exhaustion is a separate observation. -/
theorem checker_network_observation (input : List Bool) (fuel : Nat) (b : Bool) (t : Tape)
    (run : WordNetwork.run network fuel (WordNetwork.initial network input) =
      some (.inr (b, WordNetwork.encodeTape t))) :
    b = (match TypedSKCodec.checkInput input with
      | .accepted _ => true
      | .malformed => false
      | .rejected => false) ∧
    t.output = TypedSKCodec.encodeResult (TypedSKCodec.checkInput input) := by
  obtain ⟨_, enough, actual, _, _, _, done, payload, _⟩ := checker_network_total input
  have first := network_run fuel input
  have second := network_run enough input
  rw [run] at first
  rw [done] at second
  cases firstRun : Complexity.runInput (Complexity.StackCompile.compile checker) fuel input with
  | none => simp [firstRun] at first
  | some firstResult =>
    cases secondRun : Complexity.runInput (Complexity.StackCompile.compile checker) enough input with
    | none => simp [secondRun] at second
    | some secondResult =>
      have same := Complexity.run_deterministic (Complexity.StackCompile.compile checker)
        (Complexity.initial _ input) firstRun secondRun
      rw [firstRun, same, ← secondRun] at first
      rw [← second] at first
      have observed := Sum.inr.inj (Option.some.inj first)
      have tape : WordNetwork.encodeTape t = WordNetwork.encodeTape actual := congrArg Prod.snd observed
      have decoded := congrArg WordNetwork.decodeTape tape
      have equal : t = actual := by simpa only [WordNetwork.decode_encode_tape, Option.some.injEq]
        using decoded
      exact ⟨congrArg Prod.fst observed, (congrArg Tape.output equal).trans payload⟩

end D5.S0.Rewriting.TypedSKCheckNetwork
