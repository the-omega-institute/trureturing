/- GID: D5/S3/Quantum/Entanglement/HolographicCone/InfiniteTreeRefutation/Ray207/CertificateData
   generality: I
   mirror-B: D5/B/S3/Quantum/Entanglement/HolographicCone/InfiniteTreeRefutation/Ray207/CertificateData
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: none
   digest: Candidate signatures for ray 207 -/

/- Derived from the preserved ER111 proof by this project.
   ER207 data: He, Hubeny and Rota, JHEP 06 (2025) 055. -/

module

import all D5.S3.Quantum.Entanglement.HolographicCone.TreeRefutation.GraphModel
import all Mathlib.Data.Nat.Notation

/-! Candidate signatures for ray 207 -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.privateModule false
set_option maxRecDepth 10000
set_option linter.style.longLine.maxLineLength 700
open scoped BigOperators
open D5.S3.Quantum.Entanglement.HolographicCone.TreeTopologyConjectureRefutation

namespace D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeTopologyRefutation.Ray207

/-! Exact signatures and certificate datatypes. -/

private inductive DpllTree where
  | done (index : Fin 413)
  | fail (code : ℕ)
  | branch (x : Fin 128) (falseBranch trueBranch : DpllTree)
  | units (steps : List (ℕ × Fin 128 × Bool)) (next : DpllTree)

private inductive CertificateTable (α : Type) where
  | entry (value : α)
  | branch (even odd : CertificateTable α)

private def CertificateTable.get {α : Type} : CertificateTable α → ℕ → α
  | .entry a, _ => a
  | .branch l r, i => if i % 2 = 0 then l.get (i / 2) else r.get (i / 2)

set_option maxHeartbeats 8000000 in
-- Elaborate the full finite lookup table for the signature checker.
private def signatureTable : CertificateTable ℕ :=
(.branch (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.entry 0xa8a8a8a8a8a88880a8a0a880a8a08880) (.entry
0xffff0000eca80000faa80000e0a00000)) (.branch (.entry 0xf0f0a0a0f0f0a080f0a0a080e0a08080) (.entry 0xffffffe0ee00e000fcc8ec0000000000)))
(.branch (.branch (.entry 0xe8e8e8e8e8a8e880e8e0a880e8a08880) (.entry 0xffffeca8ee00e000fec8ec0000000000)) (.entry
0xff00ff00ea00a800fe00ec00c8008800))) (.branch (.branch (.branch (.entry 0xcc88cc88cc88c880cc80cc80c8808880) (.entry
0xffffe0e0eea8e000f0e00000e0a00000)) (.entry 0xfaf8a0a0faf8a080fac8a080c0808080)) (.branch (.branch (.entry
0xee88ec88ee88a080ee88ec80c0808080) (.entry 0xffffffa8ee00e000eec8ec0000000000)) (.entry 0xffc8ffc8ea00a800fec8ec00c8008800)))) (.branch
(.branch (.branch (.branch (.entry 0xaaa8a8a8aaa88800aaa0a800a8a08800) (.entry 0xffff0000fef00000eae80000e0a00000)) (.branch (.entry
0xf0f0e0e0f0f0e000f0a00000e0a00000) (.entry 0xffffffe8ee00e000fec8ec0000000000))) (.branch (.branch (.entry
0xeae8e8e8eaa0e880eae8a880e8a08880) (.entry 0xffffffa000000000eec8ec0000000000)) (.entry 0xff00ff00ee00e800fc00ec00c8008800))) (.branch
(.branch (.branch (.entry 0xccc8ccc8cc888880ccc8cc8088808880) (.entry 0xffffe0e0fef0e000eae80000e0a00000)) (.entry
0xfaf8e0e0faf8e000faa80000e0a00000)) (.branch (.branch (.entry 0xeec8ecc8ee00e000eec8ec0000000000) (.entry
0xffffffa8fef8e0000000000000000000)) (.entry 0xffc8ffc8ee00e800fcc8cc00c8008800))))) (.branch (.branch (.branch (.branch (.branch (.entry
0xaaa8a8a8aaa08880aaa08880a8a08880) (.entry 0xffff0000fcf80000eaa80000e0a00000)) (.branch (.entry 0xf0f0e0c0f0f0e080f0e0a080a0a08080)
(.entry 0xffffffe800000000fec8ec0000000000))) (.branch (.branch (.entry 0xeae8e0e0eaa8e080eae8a080e0a08080) (.entry
0xffffff88f8f8e000fac8000000000000)) (.entry 0xff00ff00ee00a800fc00ec00c8008800))) (.branch (.branch (.branch (.entry
0xccc8ccc0cc88c880ccc8cc8088808880) (.entry 0xffffe0e0fcf8e000eaa80000e0a00000)) (.entry 0xfaf8e0c0faf8e080fae8a080a0a08080)) (.branch
(.branch (.entry 0xeec8ecc0ee88a880eec0ec80c8808880) (.entry 0xffffffa8faf8e0000000000000000000)) (.entry
0xffc8ffc8ee00a800fcc8ec00c8008800)))) (.branch (.branch (.branch (.branch (.entry 0xaaa8a8a8aaa8a880aaa08880a8a08880) (.entry
0xffff0000fef80000fac8000000000000)) (.branch (.entry 0xfaf80000faf80000faa80000e0a00000) (.entry 0xffffffe8fcf8e000fac8000000000000)))
(.branch (.branch (.entry 0xeae8e8e8eaa8e800eae8a800e8a08800) (.entry 0xffffffa800000000eec8ec0000000000)) (.entry
0xffc8ffc8cc008800fec8ec00c8008800))) (.branch (.branch (.branch (.entry 0xe0e0e0e0e0a0c080e0e0a080e0a08080) (.entry
0xffffe0e0fef8e000faa80000e0a00000)) (.entry 0xfaf8e0e0faf8e080fae8a080e0a08080)) (.branch (.branch (.entry
0xeec8ecc8ee88e080eec0ec80c0808080) (.entry 0xffffffc8fef8e0000000000000000000)) (.entry 0xfff8ffa8fef8e0000000000000000000)))))) (.branch
(.branch (.branch (.branch (.branch (.branch (.entry 0xaa88a888aa88a880aa80a88088808880) (.entry 0xffff0000fcf00000eaa80000e0a00000))
(.branch (.entry 0xf0f0e0c0f0f0c080f0e0a080a0a08080) (.entry 0xffffffe800000000fac8000000000000))) (.branch (.branch (.entry
0xeac8e8c8ea88e880eac0a880c8808880) (.entry 0xffffece8ee00e000fcc8ec0000000000)) (.entry 0xff00ff00ea00e800fe00ec00c8008800))) (.branch
(.branch (.branch (.entry 0xccc8ccc0cc888880ccc8cc8088808880) (.entry 0xffffe0e0fcf0e000eae80000e0a00000)) (.entry
0xfaf8e0c0faf8c080fae8a080a0a08080)) (.branch (.branch (.entry 0xee88ec88ee88e080ee88ec80c0808080) (.entry
0xffffffa8ee00e000fe00ec0000000000)) (.entry 0xffc8ffc8ea00e800fec8ec00c8008800)))) (.branch (.branch (.branch (.branch (.entry
0xaaa8a8a8aaa88880aaa88880a8a08880) (.entry 0xffff0000fef80000eae80000e0a00000)) (.branch (.entry 0xf0f0e0e0f0f0e080f0a0a080e0a08080)
(.entry 0xffffffe8faf8e000fac8000000000000))) (.branch (.branch (.entry 0xeae8e8e8eaa8c880eae0a880e8a08880) (.entry
0xffffffa0ee00e000eec8ec0000000000)) (.entry 0xffc8ffc800000000fec8ec0000000000))) (.branch (.branch (.branch (.entry
0xccc8ccc8cc88c880ccc0cc8088808880) (.entry 0xffffe0e0fef8e000eaa80000e0a00000)) (.entry 0xfaf8e0e0faf8e080faa8a080a0a08080)) (.branch
(.branch (.entry 0xeec8ecc8ee88a880eec0ec8088808880) (.entry 0xffffffc8faf8e0000000000000000000)) (.entry
0xfff8ffa8fcf80000fac8000000000000))))) (.branch (.branch (.branch (.branch (.branch (.entry 0xaaa8a8a8aaa0a880aaa08880a8a08880) (.entry
0xffff0000fcf80000faa80000e0a00000)) (.branch (.entry 0xf0f0e0e0f0f0c080f0a0a080e0a08080) (.entry 0xffffffe8ee00e000fac8000000000000)))
(.branch (.branch (.entry 0xeae8e8e8eaa0c880eae8a880e8a08880) (.entry 0xffffff88fcf8e000fac8000000000000)) (.entry
0xff00ff00ee00e000fe00ec0000000000))) (.branch (.branch (.branch (.entry 0xccc8ccc8cc888080ccc0cc80c0808080) (.entry
0xffffe0e0fcf8e000faa80000e0a00000)) (.entry 0xfaf8e0e0faf8c080faa8a080e0a08080)) (.branch (.branch (.entry
0xeec8ecc0ee88e880eec0ec80c8808880) (.entry 0xffffffa8fcf8e0000000000000000000)) (.entry 0xffc8ffc8ee00e000fcc8ec0000000000)))) (.branch
(.branch (.branch (.branch (.entry 0xc8c8c8c8c888c880c8c08880c8808880) (.entry 0xffffe0e0eca8e000faa80000e0a00000)) (.branch (.entry
0xfaf8a0a0faf88080fac8a080c0808080) (.entry 0xffffffe8fef8e000fac8000000000000))) (.branch (.branch (.entry
0xeae8e8e8eaa8e880eae8a880e8a08880) (.entry 0xffffffa800000000fe00ec0000000000)) (.entry 0xffc8ffc8cc00c800fec8ec00c8008800))) (.branch
(.branch (.branch (.entry 0xe8e8e8e8e8a8c880e8e0a880e8a08880) (.entry 0xffffeca800000000fec8ec0000000000)) (.entry
0xff00ff00cc00c800fe00ec00c8008800)) (.branch (.branch (.entry 0xeec8ecc8ee88e880eec8ec8088808880) (.entry
0xffffffe000000000fcc8ec0000000000)) (.entry 0xfff8ffe8fcf8e000fac8000000000000))))))) (.branch (.branch (.branch (.branch (.branch (.branch
(.branch (.entry 0xa8a8a8a8a8a8a880a8a0a880a8a08880) (.entry 0xffff0000eea80000faa80000e0a00000)) (.branch (.entry
0xf0f0e0c0f0f0c080f0a0a080a0a08080) (.entry 0xffffffe800000000ecc8ec0000000000))) (.branch (.branch (.entry
0xeac8e0c0ea88e080eac8a080c0808080) (.entry 0xffffece800000000fec8ec0000000000)) (.entry 0xff00ff00ea00e800fc00ec00c8008800))) (.branch
(.branch (.branch (.entry 0xccc8ccc0cc888880ccc0cc8088808880) (.entry 0xffffe0e0eea8e000fae80000e0a00000)) (.entry
0xfaf8e0c0faf8c080faa8a080a0a08080)) (.branch (.branch (.entry 0xee88ec88ee88a880ee88ec80c8808880) (.entry
0xffffffa8ee00e000fc00ec0000000000)) (.entry 0xffc8ffc8ea00e800fcc8ec00c8008800)))) (.branch (.branch (.branch (.branch (.entry
0xaaa8a8a8aaa88880aaa08880a8a08880) (.entry 0xffff0000fef00000fae80000e0a00000)) (.branch (.entry 0xf0f0e0e0f0f0e080f080a080c0808080)
(.entry 0xffffffe8f8f8e000fac8000000000000))) (.branch (.branch (.entry 0xeae8e8e8eaa8c800eae8a800e8a08800) (.entry
0xffffffa000000000fec8ec0000000000)) (.entry 0xff00ff00ee00e800fe00ec00c8008800))) (.branch (.branch (.branch (.entry
0xccc8ccc8cc88c080ccc0cc80c0808080) (.entry 0xffffe0e0fef0e000fae80000e0a00000)) (.entry 0xfaf8e0e0faf8e000fae80000e0a00000)) (.branch
(.branch (.entry 0xeec8ecc8ee88a080eec0ec80c0808080) (.entry 0xffffffc8f8f8e0000000000000000000)) (.entry
0xffc8ffc8ee00e800fec8cc00c8008800))))) (.branch (.branch (.branch (.branch (.branch (.entry 0xaaa8a8a8aaa08880aaa88880a8a08880) (.entry
0xffff0000fcf80000f0a00000e0a00000)) (.branch (.entry 0xf0f0e0e0f0f0c080f080a080c0808080) (.entry 0xffffffe8ee00e000ecc8ec0000000000)))
(.branch (.branch (.entry 0xeae8e8e8eaa0c880eae0a880e8a08880) (.entry 0xffffff88faf8e000fac8000000000000)) (.entry
0xff00ff00ee00a800fe00ec00c8008800))) (.branch (.branch (.branch (.entry 0xccc8ccc8cc008800ccc8cc00c8008800) (.entry
0xffffe0e0fcf8e000f0a00000e0a00000)) (.entry 0xfaf8e0e0faf8c080fa88a080c0808080)) (.branch (.branch (.entry
0xeec8ecc0ee88a880eec8ec80c8808880) (.entry 0xffffffa8fcf800000000000000000000)) (.entry 0xffc8ffc8ee00a800fec8ec00c8008800)))) (.branch
(.branch (.branch (.branch (.entry 0xaaa8a8a8aaa8a880aaa88880a8a08880) (.entry 0xffffe0e0eca8e000f0a00000e0a00000)) (.branch (.entry
0xfaf8a0a0faf88080fa88a080c0808080) (.entry 0xffffffe8fef80000fac8000000000000))) (.branch (.branch (.entry
0xeae8e8e8eaa8e880eae0a880e8a08880) (.entry 0xffffffa800000000fc00ec0000000000)) (.entry 0xffc8ffc8cc00c800fac8a800c8008800))) (.branch
(.branch (.branch (.entry 0xe8e8e8e8e8a8c800e8e0a800e8a08800) (.entry 0xffffe0e0fef8e000fae80000e0a00000)) (.entry
0xff00ff00cc008800fe00ec00c8008800)) (.branch (.branch (.entry 0xeec8ecc8ee88e880eec0ec8088808880) (.entry
0xffffffe000000000ecc8ec0000000000)) (.entry 0xfff8ffe8fcf80000fac8000000000000)))))) (.branch (.branch (.branch (.branch (.branch (.branch
(.entry 0xaaa8a0a0aaa88080aaa8a080a0a08080) (.entry 0xffff0000fcf00000faa80000e0a00000)) (.branch (.entry
0xf0f0e0c0f0f0e080f0a0a080a0a08080) (.entry 0xffffffe800000000fcc8ec0000000000))) (.branch (.branch (.entry
0xeae8e0e0eaa8c080eae8a080e0a08080) (.entry 0xffffece8ee00e000fec8ec0000000000)) (.entry 0xff00ff00ee00a800fa00a800c8008800))) (.branch
(.branch (.branch (.entry 0xccc8ccc0cc88c880ccc0cc8088808880) (.entry 0xffffe0e0fcf0e000fae80000e0a00000)) (.entry
0xfaf8e0c0faf8e080faa8a080a0a08080)) (.branch (.branch (.entry 0xee88ec88ee88e880ee88ec80c8808880) (.entry
0xffffffa8f8f8e0000000000000000000)) (.entry 0xffc8ffc8ee00a800fac8a800c8008800)))) (.branch (.branch (.branch (.branch (.entry
0xaaa8a8a8aaa8a800aaa0a800a8a08800) (.entry 0xffff0000fef80000f0e00000e0a00000)) (.branch (.entry 0xf0f0e0e0f0f0e080f0e0a080a0a08080)
(.entry 0xffffffe8fcf80000fac8000000000000))) (.branch (.branch (.entry 0xeae8e8e8eaa8c880eae8a880e8a08880) (.entry
0xffffffa0ee00e000fec8ec0000000000)) (.entry 0xffc8ffc8cc008800fac8a800c8008800))) (.branch (.branch (.branch (.entry
0xccc8ccc8cc88c880ccc8cc8088808880) (.entry 0xffffe0e0fef8e000f0a00000e0a00000)) (.entry 0xfaf8e0e0faf8e080fac8a080c0808080)) (.branch
(.branch (.entry 0xeec8ecc8ee88a880eec8ec8088808880) (.entry 0xffffffc8fcf8e0000000000000000000)) (.entry
0xfff8ffa8fcf8e000fac8000000000000))))) (.branch (.branch (.branch (.branch (.branch (.entry 0xaaa8a8a8aaa0a880aaa88880a8a08880) (.entry
0xffff0000fcf80000fae80000e0a00000)) (.branch (.entry 0xf0f0e0e0f0f0c080f0e0a080a0a08080) (.entry 0xffffffe8ee00e000fcc8ec0000000000)))
(.branch (.branch (.entry 0xeae8e8e8eaa0e880eae0a880e8a08880) (.entry 0xffffff88fef8e000fac8000000000000)) (.entry
0xff00ff00ee00e800fa00a800c8008800))) (.branch (.branch (.branch (.entry 0xccc8ccc8cc888880ccc0cc8088808880) (.entry
0xffffe0e0fcf8e000fae80000e0a00000)) (.entry 0xfaf8e0e0faf8c080fae8a080a0a08080)) (.branch (.branch (.entry
0xeec8ecc0ee88e880eec8ec80c8808880) (.entry 0xffffffa8fef800000000000000000000)) (.entry 0xffc8ffc8ee00e800f8c8a800c8008800)))) (.branch
(.branch (.branch (.branch (.entry 0xcc88cc88cc888880cc80cc80c8808880) (.entry 0xffffe0e0ee00e000fac8000000000000)) (.entry
0xfaf8a0a0faf8a080fa88a080c0808080)) (.branch (.branch (.entry 0xee00ec00ee00e800ee00ec00c8008800) (.entry
0xffffffa8ee00e0000000000000000000)) (.entry 0xffc8ffc8ea00a800fcc8ec00c8008800))) (.branch (.branch (.branch (.entry
0xe8e8e8e8e8a8e800e8e0a800e8a08800) (.entry 0xffffeca8ee00e000fcc8ec0000000000)) (.entry 0xff00ff00ea00a800fc00ec00c8008800)) (.branch
(.branch (.entry 0xf0f0a0a0f0f08080f0a0a080e0a08080) (.entry 0xffffffe0ee00e000ecc8ec0000000000)) (.entry
0xfff8ffe8fef8e0000000000000000000)))))))) (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.entry
0xa8a8a8a8a8a88880a8a8a880a8a08880) (.entry 0xffff0000eca80000fae80000e0a00000)) (.branch (.entry 0xf0f0a0a0f0f0a080f0e0a080e0a08080)
(.entry 0xffffffe0ee00e000fec8ec0000000000))) (.branch (.branch (.entry 0xe8e8e8e8e8a8e880e8e8a880e8a08880) (.entry
0xffffece800000000fcc8ec0000000000)) (.entry 0xff00ff00ea00e800fc00cc00c8008800))) (.branch (.branch (.branch (.entry
0xcc88cc88cc88c880cc88cc80c8808880) (.entry 0xffffe0e0eea8e000faa80000e0a00000)) (.entry 0xfaf8a0a0faf8a080fae8a080e0a08080)) (.branch
(.branch (.entry 0xee88ec88ee88a880ee80ec80c8808880) (.entry 0xffffffa8ee00e000fac8000000000000)) (.entry
0xffc8ffc8ea00e800fcc8cc00c8008800)))) (.branch (.branch (.branch (.branch (.entry 0xaaa8a8a8aaa88800aaa8a800a8a08800) (.entry
0xffff0000fef00000faa80000e0a00000)) (.branch (.entry 0xf0f0e0e0f0f0e000f0e00000e0a00000) (.entry 0xffffffe8f8f8e0000000000000000000)))
(.branch (.branch (.entry 0xeae8e8e8eaa8c800eae0a800e8a08800) (.entry 0xffffffa000000000fcc8ec0000000000)) (.entry
0xff00ff00ee00e800fe00cc00c8008800))) (.branch (.branch (.branch (.entry 0xccc8ccc8cc888880ccc8cc80c8808880) (.entry
0xffffe0e0fef0e000faa80000e0a00000)) (.entry 0xfaf8e0e0faf8e000fac8000000000000)) (.branch (.branch (.entry
0xeec8ecc8ee00e800eec8ec00c8008800) (.entry 0xffffffa8fef8e000fac8000000000000)) (.entry 0xffc8ffc8ee00e800fcc8ec00c8008800))))) (.branch
(.branch (.branch (.branch (.branch (.entry 0xaaa8a8a8aaa08880aaa0a880a8a08880) (.entry 0xffff0000fcf80000eae80000e0a00000)) (.branch
(.entry 0xf0f0e0c0f0f0e080f0e0a080e0a08080) (.entry 0xffffffe8ee00e0000000000000000000))) (.branch (.branch (.entry
0xeae8e8e8eaa0c880eae08880e8a08880) (.entry 0xffffff88faf8e0000000000000000000)) (.entry 0xff00ff00ee00a800fe00cc00c8008800))) (.branch
(.branch (.branch (.entry 0xccc8ccc0cc88c880ccc8cc80c8808880) (.entry 0xffffe0e0fcf8e000eae80000e0a00000)) (.entry
0xfaf8e0c0faf8e080fae8a080e0a08080)) (.branch (.branch (.entry 0xeec8ecc0ee88a880eec8ec8088808880) (.entry
0xffffffa8faf8e000fac8000000000000)) (.entry 0xffc8ffc8ee00a800fec8cc00c8008800)))) (.branch (.branch (.branch (.branch (.entry
0xaaa8a8a8aaa8a880aaa0a880a8a08880) (.entry 0xffff0000fef80000fae80000e0a00000)) (.branch (.entry 0xfaf80000faf80000fae80000e0a00000)
(.entry 0xffffffe8fef800000000000000000000))) (.branch (.branch (.entry 0xeae8e8e8eaa8e880eae08880e8a08880) (.entry
0xffffffa800000000fac8000000000000)) (.entry 0xffc8ffc8cc00c800f8c8a800c8008800))) (.branch (.branch (.branch (.entry
0xe0e0e0e0e0a0e080e0e0a080e0a08080) (.entry 0xffffe0e0fef8e000fac8000000000000)) (.entry 0xff00ff00cc008800fc00ec00c8008800)) (.branch
(.branch (.entry 0xeec8ecc8ee88e080eec8ec80c0808080) (.entry 0xffffffc8fef8e000fac8000000000000)) (.entry
0xfff8ffa8fef8e000fac8000000000000)))))) (.branch (.branch (.branch (.branch (.branch (.branch (.entry 0xaa88a888aa88a880aa88a88088808880)
(.entry 0xffff0000fcf00000eae80000e0a00000)) (.branch (.entry 0xf0f0e0c0f0f0c080f0e0a080e0a08080) (.entry
0xffffffe800000000fc00ec0000000000))) (.branch (.branch (.entry 0xeac8e8c8ea88e880eac8a880c8808880) (.entry
0xffffece8ee00e000fe00ec0000000000)) (.entry 0xff00ff00ee00a800f800a800c8008800))) (.branch (.branch (.branch (.entry
0xccc8ccc0cc888880ccc8cc80c8808880) (.entry 0xffffe0e0fcf0e000faa80000e0a00000)) (.entry 0xfaf8e0c0faf8c080fae8a080e0a08080)) (.branch
(.branch (.entry 0xee88ec88ee88e880ee80ec80c8808880) (.entry 0xffffffa8ee00e000fec8ec0000000000)) (.entry
0xffc8ffc8ee00a800f8c8a800c8008800)))) (.branch (.branch (.branch (.branch (.entry 0xaaa8a8a8aaa88880aaa8a880a8a08880) (.entry
0xffff0000fef80000f0a00000e0a00000)) (.branch (.entry 0xf0f0e0e0f0f0e080f0c0a080c0808080) (.entry 0xffffffe8fcf800000000000000000000)))
(.branch (.branch (.entry 0xeae8e8e8eaa8c880eae88880e8a08880) (.entry 0xffffffa0ee00e000fcc8ec0000000000)) (.entry
0xffc8ffc8cc008800f8c8a800c8008800))) (.branch (.branch (.branch (.entry 0xccc8ccc8cc88c880ccc0cc80c8808880) (.entry
0xffffe0e0fef8e000eae80000e0a00000)) (.entry 0xfaf8e0e0faf8e080faa8a080e0a08080)) (.branch (.branch (.entry
0xeec8ecc8ee88a880eec0ec80c8808880) (.entry 0xffffffc8faf8e000fac8000000000000)) (.entry 0xfff8ffa8fcf8e0000000000000000000))))) (.branch
(.branch (.branch (.branch (.branch (.entry 0xaaa8a8a8aaa0a880aaa0a880a8a08880) (.entry 0xffff0000fcf80000fac8000000000000)) (.branch
(.entry 0xf0f0e0e0f0f0c080f0c0a080c0808080) (.entry 0xffffffe8ee00e000fc00ec0000000000))) (.branch (.branch (.entry
0xeae8e8e8eaa0e880eae08880e8a08880) (.entry 0xffffff88fef8e0000000000000000000)) (.entry 0xff00ff00ee00e800f800a800c8008800))) (.branch
(.branch (.branch (.entry 0xccc8ccc8cc888080ccc8cc80c0808080) (.entry 0xffffe0e0fcf8e000fac8000000000000)) (.entry
0xfaf8e0e0faf8c080fac8a080c0808080)) (.branch (.branch (.entry 0xeec8ecc0ee88e880eec8ec8088808880) (.entry
0xffffffa8fcf8e000fac8000000000000)) (.entry 0xffc8ffc8ee00e000fec8ec0000000000)))) (.branch (.branch (.branch (.branch (.entry
0xc8c8c8c8c888c880c8c88880c8808880) (.entry 0xffffe0e0eca8e000fae80000e0a00000)) (.entry 0xfaf8a0a0faf88080fae8a080e0a08080)) (.branch
(.branch (.entry 0xee00ec00ee00a800ee00ec00c8008800) (.entry 0xffffffa800000000fec8ec0000000000)) (.entry
0xffc8ffc8ea00a800fcc8cc00c8008800))) (.branch (.branch (.branch (.entry 0xe8e8e8e8e8a8c880e8e8a880e8a08880) (.entry
0xffffeca8ee00e000fc00ec0000000000)) (.entry 0xff00ff00ea00a800fc00cc00c8008800)) (.branch (.branch (.entry
0xeec8ecc8ee88e880eec8ec80c8808880) (.entry 0xffffffe000000000fec8ec0000000000)) (.entry 0xfff8ffe8fef80000fac8000000000000))))))) (.branch
(.branch (.branch (.branch (.branch (.branch (.branch (.entry 0xa8a8a8a8a8a8a880a8a8a880a8a08880) (.entry
0xffff0000eea80000fae80000e0a00000)) (.branch (.entry 0xf0f0e0c0f0f0c080f0a0a080e0a08080) (.entry 0xffffffe800000000eec8ec0000000000)))
(.branch (.branch (.entry 0xeac8e8c8ea00e800eac8a800c8008800) (.entry 0xffffece8ee00e000fc00ec0000000000)) (.entry
0xff00ff00ea00e800fe00cc00c8008800))) (.branch (.branch (.branch (.entry 0xccc8ccc0cc888880ccc0cc80c8808880) (.entry
0xffffe0e0fcf0e000eaa80000e0a00000)) (.entry 0xfaf8e0c0faf8c080faa8a080e0a08080)) (.branch (.branch (.entry
0xee88ec88ee88e080ee80ec80c0808080) (.entry 0xffffffa8ee00e000fcc8ec0000000000)) (.entry 0xffc8ffc8ea00e800fec8cc00c8008800)))) (.branch
(.branch (.branch (.branch (.entry 0xaaa8a8a8aaa88880aaa0a880a8a08880) (.entry 0xffff0000fef80000eaa80000e0a00000)) (.branch (.entry
0xf0f0e0e0f0f0e080f0a0a080a0a08080) (.entry 0xffffffe8faf8e0000000000000000000))) (.branch (.branch (.entry
0xeae8e8e8eaa8c880eae08880e8a08880) (.entry 0xffffffa0ee00e000ecc8ec0000000000)) (.entry 0xffc8ffc800000000fcc8ec0000000000))) (.branch
(.branch (.branch (.entry 0xccc8ccc8cc88c080ccc8cc80c0808080) (.entry 0xffffe0e0fef8e0000000000000000000)) (.entry
0xfaf8e0e0faf8e080fa88a080c0808080)) (.branch (.branch (.entry 0xeec8ecc8ee88a080eec8ec80c0808080) (.entry
0xffffffc8f8f8e000fac8000000000000)) (.entry 0xffc8ffc8ee00e800fec8ec00c8008800))))) (.branch (.branch (.branch (.branch (.branch (.entry
0xaaa8a8a8aaa08880aaa8a880a8a08880) (.entry 0xffff0000fcf80000f0e00000e0a00000)) (.branch (.entry 0xf0f0e0e0f0f0c080f0a0a080a0a08080)
(.entry 0xffffffe8ee00e000eec8ec0000000000))) (.branch (.branch (.entry 0xeae8e8e8eaa0c880eae88880e8a08880) (.entry
0xffffff88fcf8e0000000000000000000)) (.entry 0xff00ff00ee00e000fc00ec0000000000))) (.branch (.branch (.branch (.entry
0xccc8ccc8cc00c800ccc8cc00c8008800) (.entry 0xffffe0e0fcf8e000f0e00000e0a00000)) (.entry 0xfaf8e0e0faf8c080faa8a080a0a08080)) (.branch
(.branch (.entry 0xeec8ecc0ee88e880eec0ec8088808880) (.entry 0xffffffa8fcf80000fac8000000000000)) (.entry
0xffc8ffc8ee00e000fac8000000000000)))) (.branch (.branch (.branch (.branch (.entry 0xaaa8a8a8aaa8a880aaa8a880a8a08880) (.entry
0xffffe0e0eca8e000f0e00000e0a00000)) (.branch (.entry 0xfaf8a0a0faf88080faa8a080e0a08080) (.entry 0xffffffe8fef8e0000000000000000000)))
(.branch (.branch (.entry 0xeae8e8e8eaa8e880eae88880e8a08880) (.entry 0xffffffa800000000fcc8ec0000000000)) (.entry
0xffc8ffc8cc00c800fcc8ec00c8008800))) (.branch (.branch (.branch (.entry 0xe8e8e8e8e8a8c800e8e8a800e8a08800) (.entry
0xffffeca800000000fcc8ec0000000000)) (.entry 0xff00ff00cc00c800fc00ec00c8008800)) (.branch (.branch (.entry
0xeec8ecc8ee88e880eec0ec80c8808880) (.entry 0xffffffe000000000eec8ec0000000000)) (.entry 0xfff8ffe8fcf8e0000000000000000000)))))) (.branch
(.branch (.branch (.branch (.branch (.branch (.entry 0xaaa8a0a0aaa8a080aaa8a080a0a08080) (.entry 0xffff0000fcf00000fae80000e0a00000))
(.branch (.entry 0xf0f0e0c0f0f0e080f0a0a080e0a08080) (.entry 0xffffffe800000000fe00ec0000000000))) (.branch (.branch (.entry
0xeae8e0e0eaa8e000eae80000e0a00000) (.entry 0xffffff88f8f8e0000000000000000000)) (.entry 0xff00ff00ee00a800fc00cc00c8008800))) (.branch
(.branch (.branch (.entry 0xccc8ccc0cc88c880ccc0cc80c8808880) (.entry 0xffffe0e0fcf8e0000000000000000000)) (.entry
0xfaf8e0c0faf8e080faa8a080e0a08080)) (.branch (.branch (.entry 0xeec8ecc0ee88a880eec0ec8088808880) (.entry
0xffffffa8f8f8e000fac8000000000000)) (.entry 0xffc8ffc8ee00a800fcc8cc00c8008800)))) (.branch (.branch (.branch (.branch (.entry
0xaaa8a8a8aaa8a800aaa8a800a8a08800) (.entry 0xffff0000fef80000faa80000e0a00000)) (.branch (.entry 0xf0f0e0e0f0f0e080f0e0a080e0a08080)
(.entry 0xffffffe8fcf8e0000000000000000000))) (.branch (.branch (.entry 0xeae8e8e8eaa8e800eae0a800e8a08800) (.entry
0xffffffa800000000ecc8ec0000000000)) (.entry 0xffc8ffc8cc008800fcc8ec00c8008800))) (.branch (.branch (.branch (.entry
0xccc8ccc8cc88c880ccc8cc80c8808880) (.entry 0xffffe0e0fef8e000f0e00000e0a00000)) (.entry 0xfaf8e0e0faf8e080fae8a080a0a08080)) (.branch
(.branch (.entry 0xeec8ecc8ee88a880eec8ec80c8808880) (.entry 0xffffffc8fcf8e000fac8000000000000)) (.entry
0xfff8ffa8fef80000fac8000000000000))))) (.branch (.branch (.branch (.branch (.branch (.entry 0xaaa8a8a8aaa0a880aaa8a880a8a08880) (.entry
0xffff0000fef00000eaa80000e0a00000)) (.branch (.entry 0xf0f0e0e0f0f0c080f0e0a080e0a08080) (.entry 0xffffffe8ee00e000fe00ec0000000000)))
(.branch (.branch (.entry 0xeae8e8e8eaa0e880eae88880e8a08880) (.entry 0xffffffa000000000ecc8ec0000000000)) (.entry
0xff00ff00ee00e800fc00cc00c8008800))) (.branch (.branch (.branch (.entry 0xccc8ccc8cc888880ccc0cc80c8808880) (.entry
0xffffe0e0fef0e000eaa80000e0a00000)) (.entry 0xfaf8e0e0faf8c080fae8a080e0a08080)) (.branch (.branch (.entry
0xeec8ecc8ee00a800eec8ec00c8008800) (.entry 0xffffffa8fef80000fac8000000000000)) (.entry 0xffc8ffc8ee00e800fac8a800c8008800)))) (.branch
(.branch (.branch (.branch (.entry 0xcc88cc88cc888880cc88cc80c8808880) (.entry 0xffffe0e0eea8e000f0a00000e0a00000)) (.entry
0xfaf8a0a0faf8a080faa8a080e0a08080)) (.branch (.branch (.entry 0xee88ec88ee88a080ee80ec80c0808080) (.entry
0xffffffa8ee00e000ecc8ec0000000000)) (.entry 0xffc8ffc8ea00a800fec8cc00c8008800))) (.branch (.branch (.branch (.entry
0xe8e8e8e8e8a8e800e8e8a800e8a08800) (.entry 0xffffeca8ee00e000fe00ec0000000000)) (.entry 0xff00ff00ea00a800fe00cc00c8008800)) (.branch
(.branch (.entry 0xf0f0a0a0f0f08080f0e0a080e0a08080) (.entry 0xffffffe0ee00e000eec8ec0000000000)) (.entry
0xfff8ffe8fef8e000fac8000000000000)))))))))

end D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeTopologyRefutation.Ray207
