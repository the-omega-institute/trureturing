using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.ProjectiveTwist;

internal sealed class PivotDiskDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact oriented pivot-disk feasibility",
        H("Exact oriented pivot-disk feasibility"), Blocks(
            Describe.Lean(DescribeId.Create("positive-pivot-disk-feasibility"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/PivotDisk.pivot_feasibility"),
                H("Two remaining moments admit a positive Hermitian form exactly under the pivot-disk predicate"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Fix the two pivot diagonal moments. Positivity then defines an open disk for the complex pivot overlap. Two additional intensity equations become real lines in this disk. Independent lines determine a single point tested by a denominator-cleared quadratic comparison. Dependent lines must be consistent and have strictly subradius distance from the disk center. Tangency is excluded because the twist must be invertible. The physical projective chart and the recovery pencil are separate consumers."))),
                DescribeRole.Theorem),
            ReflectedEffectGate(),
            ReflectedEffectCompression(),
            ReflectedEffectDisks(),
            ReflectedEffectScope())));

    private static DocumentBlock ReflectedEffectGate() =>
        new DocumentBlock.Section(H("The reflected calibrated effect has a closed two-disk test"), Blocks(
            Paragraph(Text(
                "Wenlin Zhang (AlyciaBHZ) gives an exact positivity criterion for a fixed reflected tester under the calibrated row equations. "
                + "[Original preregistration](https://github.com/the-omega-institute/trureturing/issues/39256#issuecomment-7520331845) · "
                + "[Original submission #41820](https://github.com/the-omega-institute/trureturing/pull/41820) · "
                + "[Authored Lean source](https://github.com/the-omega-institute/trureturing/blob/5a16daa7d3576d0804e2eaa17fc3604eee7532a5/D5/S3/Quantum/Recovery/ProjectiveTwist/ReflectedEffectDisks.lean) · "
                + "[Lean at the submitted head](https://github.com/the-omega-institute/trureturing/blob/949f4d1c38baf10b453f4c5f28f163aad311f514/D5/S3/Quantum/Recovery/ProjectiveTwist/ReflectedEffectDisks.lean) · "
                + "[Original exposition](https://github.com/the-omega-institute/trureturing/blob/949f4d1c38baf10b453f4c5f28f163aad311f514/Blueprint/D5/S3/Quantum/Recovery/ProjectiveTwist/ReflectedEffectDisks.md)")),
            Paragraph(Text(
                "Indices range over Fin 4, with labels 0 through 3. A QMat is a curried complex matrix. Write Mᴴ for conjugate transpose and 1 for the all-ones column. "
                + "The original act(M,v) has entries (Mv)ᵢ = Σⱼ Mᵢⱼvⱼ and qform(M,u,v) = Σᵢ conj(uᵢ)(Mv)ᵢ. "
                + "The predicate PSD(M) means Re(qform(M,v,v)) ≥ 0 for every complex column v. Herm(M) separately requires Mᵢⱼ = conj(Mⱼᵢ). "
                + "The original outer(v) is vvᴴ, subM is entrywise subtraction, diagonal(p) places the real weights on the complex diagonal, and onPair(u,v) is (u,v,0,0).")),
            Paragraph(Text(
                "Identify QMat with the native Matrix on Fin 4. The original action and form become mulVec and the dot product of the conjugated first vector with the acted-on second vector. "
                + "For Hermitian M, Matrix.IsHermitian.star_dotProduct_mulVec_comm with the same vector twice makes the quadratic value self-adjoint. "
                + "Complex.re_nonneg_iff_nonneg then converts real-part nonnegativity to complex-order nonnegativity. "
                + "Matrix.posSemidef_iff_dotProduct_mulVec gives the equivalence with native Matrix.PosSemidef using the supplied Hermitian condition. "
                + "On arbitrary matrices the original PSD predicate omits the Hermitian conjunct. "
                + "[Pinned Hermitian identity](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/LinearAlgebra/Matrix/Hermitian.lean#L308) · "
                + "[Pinned complex-order conversion](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Complex/Basic.lean#L464) · "
                + "[Pinned native PSD criterion](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/LinearAlgebra/Matrix/PosDef.lean#L299)")),
            Paragraph(Text(
                "Take a Hermitian S, complex K and x, real weights p, a complex phase column q, and real L, w, y and δ. "
                + "Require L > 0, δ > 0, K = (1−δ) + δq₀ conj(q₁), S₀₀ = S₁₁ = w−y/L, S₀₁ = x/L, and p₀ = p₁ = w. "
                + "Require Σᵢ pᵢ = 1, conj(qᵢ)qᵢ = 1 for every i, Σᵢ pᵢqᵢ = 0, q₂ ≠ q₃, S·1 = P and Sq = 0, where P is p embedded in ℂ. "
                + "Read the sum normalization, matrix entries and phase identities with the indicated real-to-complex casts. Put D = diagonal(p).")),
            Paragraph(Text(
                "Then PSD(S) and PSD(D−S) hold together exactly when all three conditions hold. "
                + "The interval is Lw² ≤ y ≤ L(w−w²). The first closed disk is normSq(x−Lw²) ≤ (L(w−w²)−y)². "
                + "The second closed disk is normSq(δx+Lw²[K−(1−δ)]) ≤ (δ(y−Lw²))². Here normSq is the complex squared modulus."))));

    private static DocumentBlock ReflectedEffectCompression() =>
        new DocumentBlock.Section(H("Rank-one subtraction and principal-pair congruence"), Blocks(
            Paragraph(Text(
                "Set T = D−S, vᵢ = Pᵢqᵢ, R = S−PPᴴ and U = T−vvᴴ. The row equations give S·1 = P, Sq = 0, T·1 = 0 and Tq = v. "
                + "Real weights, balance and the unit phases give Pᴴ1 = 1, Pᴴq = 0, vᴴ1 = conj(Σᵢ pᵢqᵢ) = 0 and vᴴq = Σᵢ pᵢ conj(qᵢ)qᵢ = 1. "
                + "Thus R·1 = P−P = 0, Rq = 0−P·0 = 0, U·1 = 0−v·0 = 0 and Uq = v−v = 0. "
                + "These kernel equations follow before any PSD test. The two normalized quadratic values are qform(S,1,1) = 1 and qform(T,q,q) = 1. "
                + "The real diagonal and the Hermitian outer products ensure T, R and U are Hermitian.")),
            Paragraph(Text(
                "For Hermitian M and a column t with tᴴMt = 1, set a = Mt and B = taᴴ. Then MB = BᴴM = aaᴴ and Bᴴaaᴴ = aaᴴ. "
                + "Expanding (I−B)ᴴM(I−B) gives M−aaᴴ. In this expression I is the identity matrix. "
                + "Matrix.PosSemidef.conjTranspose_mul_mul_same transfers PSD to this difference. "
                + "Matrix.posSemidef_vecMulVec_self_star gives PSD of aaᴴ, and Matrix.PosSemidef.add gives the reverse implication by readdition. "
                + "Use (M,t) = (S,1) and (T,q) to obtain PSD(S) iff PSD(R) and PSD(T) iff PSD(U). "
                + "[Pinned congruence](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/LinearAlgebra/Matrix/PosDef.lean#L315) · "
                + "[Pinned outer-product positivity](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/LinearAlgebra/Matrix/PosDef.lean#L441) · "
                + "[Pinned PSD addition](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/LinearAlgebra/Matrix/PosDef.lean#L105)")),
            Paragraph(Text(
                "For either residual M, let Δ = q₂−q₃. Given any column ξ, set b = (ξ₂−ξ₃)/Δ, a = ξ₂−bq₂ and r = ξ−a·1−bq. "
                + "Then r₂ = r₃ = 0. The two kernel equations give Mξ = Mr, and Hermitianity kills the cross terms, so qform(M,ξ,ξ) = qform(M,r,r). "
                + "Let A be the principal block on {0,1} and E the 2×4 matrix with standard basis columns at 0 and 1, "
                + "Eₖ₂ = (q₃−qₖ)/Δ and Eₖ₃ = (qₖ−q₂)/Δ for k = 0,1. Then Eξ = (r₀,r₁).")),
            Paragraph(Text(
                "Writing C for the first two columns of M, the row identities give Mᵢ₂+Mᵢ₃ = −(Mᵢ₀+Mᵢ₁) and "
                + "q₂Mᵢ₂+q₃Mᵢ₃ = −(q₀Mᵢ₀+q₁Mᵢ₁). Subtract q₃ times the first equation from the second to isolate ΔMᵢ₂. "
                + "Subtract the second from q₂ times the first to isolate ΔMᵢ₃. Dividing by Δ proves M = CE, "
                + "and conjugating the equalities in the first two rows gives C = EᴴA. Hence M = EᴴAE. "
                + "Matrix.PosSemidef.submatrix gives the forward implication from M to A. The rectangular instance of "
                + "Matrix.PosSemidef.conjTranspose_mul_mul_same with B = E gives the converse even when A is singular. "
                + "The quadratic form of A is precisely qform(M,onPair(u,v),onPair(u,v)), so each side uses its own retained block. "
                + "[Pinned principal submatrix](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/LinearAlgebra/Matrix/PosDef.lean#L83) · "
                + "[Pinned rectangular congruence](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/LinearAlgebra/Matrix/PosDef.lean#L315)"))));

    private static DocumentBlock ReflectedEffectDisks() =>
        new DocumentBlock.Section(H("The closed disks and their endpoints"), Blocks(
            Paragraph(Text(
                "Write d₁ = L(w−w²)−y, d₂ = y−Lw², z₁ = x−Lw² and z₂ = x+Lw²q₀ conj(q₁). "
                + "In the retained block of R the common diagonal is d₁/L and the (0,1) entry is z₁/L. "
                + "In the retained block of U the common diagonal is d₂/L and the (0,1) entry is −z₂/L. "
                + "These follow by subtracting the two outer products from S and D−S and using p₀ = p₁ = w and the unit-phase identities. "
                + "In each block the reverse entry is the conjugate.")),
            Paragraph(Text(
                "For a block with real diagonal d and (0,1) entry z the real quadratic form is "
                + "diskForm(d,z,u,v) = d(normSq(u)+normSq(v)) + 2 Re(conj(u)zv). "
                + "In RT.PivotDisk.complete_square set both real pivot parameters to d, use Re(z), Im(z) for its overlap coordinates, "
                + "and split u and v into real and imaginary coordinates. The identity becomes "
                + "d·diskForm(d,z,u,v) = normSq(du+zv) + (d²−normSq(z))normSq(v). "
                + "The frozen PivotDisk module has statement ID sha256:306a70a6b2110171d17f2403f2057b1cad2e91e90984fe049c960386b3015990. "
                + "[Pinned completing-square identity](https://github.com/the-omega-institute/trureturing/blob/a516467419a25a2bbf2400f9efd1955034d8e415/D5/S3/Quantum/Recovery/ProjectiveTwist/PivotDisk.lean#L21) · "
                + "[Pinned module record](https://github.com/the-omega-institute/trureturing/blob/a516467419a25a2bbf2400f9efd1955034d8e415/Golden/Frozen/state/D5/S3/Quantum/Recovery/ProjectiveTwist/PivotDisk.lean.json)")),
            Paragraph(Text(
                "A form nonnegative for every u,v has d ≥ 0 by testing (1,0), which rules out a negative diagonal. "
                + "For d > 0, testing (−z,d) cancels the square and gives normSq(z) ≤ d² after division by the positive squared modulus of d. "
                + "Conversely this bound makes both terms in the square identity nonnegative, and division by d recovers nonnegativity. "
                + "For d = 0, testing (−z,1) gives −2 normSq(z) ≥ 0, so z = 0. Conversely when d = z = 0 the form vanishes. "
                + "This proves the closed test d ≥ 0 and normSq(z) ≤ d², including equality at positive radius.")),
            Paragraph(Text(
                "Because L > 0, clearing the diagonal and squared-norm denominators gives d₁ ≥ 0 and d₂ ≥ 0, exactly the interval, "
                + "together with normSq(z₁) ≤ d₁² and normSq(z₂) ≤ d₂². The squared modulus removes the outer minus in U₀₁. "
                + "The literal identity for K gives δz₂ = δx+Lw²[K−(1−δ)], which keeps the inner plus sign. "
                + "Since δ² > 0, scaling by δ² is reversible and gives the displayed second disk.")),
            Paragraph(Text(
                "At y = Lw² the second numerator δx+Lw²[K−(1−δ)] must vanish, with the upper interval bound and first disk still required. "
                + "At y = L(w−w²) the first disk forces x = Lw², with the lower interval bound and second disk still required. "
                + "If the endpoints coincide, both numerators must vanish."))));

    private static DocumentBlock ReflectedEffectScope() =>
        new DocumentBlock.Section(H("Signed physical input and applicability"), Blocks(
            Paragraph(Text(
                "The abstract input S₀₁ = x/L uses the signed entry in the chosen orientation and normalization. In the separate signed reconstruction, "
                + "physicalKernelEffect has off-diagonal −aᵢ conj(aⱼ)/conj(Hᵢⱼ) for nonzero off-diagonal Hᵢⱼ. The stationary reconstruction "
                + "satisfies −conj(Hᵢⱼ)Sᵢⱼ = λaᵢ conj(aⱼ) with λ > 0. This sign comes from the target-minus-Hadamard error in the stationary score. "
                + "Physical use of the gate requires matching that signed entry and identifying the multiplier and L in the source normalization. "
                + "[Signed reconstruction #41810](https://github.com/the-omega-institute/trureturing/pull/41810) · "
                + "[Pinned off-diagonal formula](https://github.com/the-omega-institute/trureturing/blob/4efca46891ceefbced7f348fab0b0cc6c63d6569/D5/S3/Quantum/Recovery/ProjectiveTwist/CalibratedKernelEffect.lean#L126)")),
            Paragraph(Text(
                "Zhang reports 448 exact cross-checks of full Hermitian pairs against all principal minors, including 336 with nonproportional residuals and 32 accepted boundary cases. "
                + "The fixture program, exact inputs and individual outputs remain unverified here. The universal equivalence follows from the symbolic derivation. "
                + "[Zhang’s reported checks](https://github.com/the-omega-institute/trureturing/issues/39256#issuecomment-7520331845) · "
                + "[Original submission](https://github.com/the-omega-institute/trureturing/pull/41820)")),
            Paragraph(Text(
                "Transport into the reflected oriented-source chart, actual orientation matching, source and product-Gram realization, "
                + "fixed-source physical tester stationarity, and existence or feasibility of a physical twist remain separate obligations. "
                + "The test accepts semidefinite boundaries. Strict positive definiteness and general RT remain outside this conditional result."))));
}
