using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.ProjectiveTwist;

internal sealed class StationaryElliptopeExactnessDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The stationary tester certifies the fixed-source positive phase relaxation",
        H("The stationary tester certifies the fixed-source positive phase relaxation"), Blocks(
            Describe.Lean(DescribeId.Create("rt-elliptope-stationary-hadamard"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/StationaryElliptopeExactness.stationary_hadamard_contraction"),
                H("Contract the actual fixed-source Hadamard variation with its stationary tester"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The original signed reciprocal identity converts the off-diagonal variation into the product-Gram kernel expectation. The equal diagonal eliminates the diagonal slack; the source matrix is held fixed in the actual target gauge."))), DescribeRole.Theorem),
            KernelMassCalibration(),
            SignedTesterReconstruction(),
            Describe.Lean(DescribeId.Create("rt-elliptope-phase-leakage"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/StationaryElliptopeExactness.equal_trace_forces_phase"),
                H("Every positive phase factor with zero leakage is the original phase under a simple tester kernel"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The pairing with an arbitrary Gram factor splits into the sum of the tester energy of its columns. If the pairing vanishes, every column has zero energy. A one-dimensional tester kernel then identifies each column up to its scalar, and one unit phase diagonal identifies the total scalar mass. No rank-one assumption is made on the comparator."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rt-elliptope-exact-fixed-source"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/StationaryElliptopeExactness.stationary_elliptope_exact"),
                H("The stationary gap controls every feasible comparator and fixes both matrices at equality"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For fixed actual source Gram, allow the replacement phase matrix to be any positive Gram with diagonal equal to its objective. The coherent original joint table gives an affine constraint. The objective gap is twice the positive slack multiplier times the comparator product-Gram expectation on the original kernel ray, plus the nonnegative comparator phase leakage. When the tester has a one-dimensional space of zero real quadratic form, a feasible comparator at equality has exactly the reference phase Gram and product Gram. This gives a unique minimizer when the reference threshold is feasible. This consumes calibrated stationarity, positivity and nonzero source entries; it does not infer them from a passing relaxation or resolve general recovery."))), DescribeRole.Theorem))));

    private static DocumentBlock KernelMassCalibration() =>
        new DocumentBlock.Section(H("Conditional kernel-mass calibration of the norming rows"), Blocks(
            Paragraph(Text(
                "Wenlin Zhang (AlyciaBHZ) gives the row and normalized equivalences in `RTKernelWeightCalibration.physical_calibrated_row_iff` and `RTKernelWeightCalibration.physical_kernel_mass_calibration` in the original submission. "
                + "[Preregistration](https://github.com/the-omega-institute/trureturing/issues/39256#issuecomment-7522897420) · "
                + "[Original submission #41842](https://github.com/the-omega-institute/trureturing/pull/41842) · "
                + "[Authored Lean source](https://github.com/the-omega-institute/trureturing/blob/45db58f0afe0cb17c02bb6ba8285aa0e48c45039/D5/S3/Quantum/Recovery/ProjectiveTwist/KernelWeightCalibration.lean) · "
                + "[Lean at the submitted head](https://github.com/the-omega-institute/trureturing/blob/acab3a10e71bb3f457221e19157dda44a54bd75e/D5/S3/Quantum/Recovery/ProjectiveTwist/KernelWeightCalibration.lean) · "
                + "[Original Scribe](https://github.com/the-omega-institute/trureturing/blob/acab3a10e71bb3f457221e19157dda44a54bd75e/Blueprint/D5/S3/Quantum/Recovery/ProjectiveTwist/KernelWeightCalibration.scribe.cs) · "
                + "[Original Markdown](https://github.com/the-omega-institute/trureturing/blob/acab3a10e71bb3f457221e19157dda44a54bd75e/Blueprint/D5/S3/Quantum/Recovery/ProjectiveTwist/KernelWeightCalibration.md)")),
            Paragraph(Text(
                "Let ι be an arbitrary finite index type with decidable equality. Take B, H, G, K : ι → ι → ℂ, a, q, p : ι → ℂ, real δ ≠ 0 and complex L. "
                + "Write C(z) for complex conjugation (`starRingEnd ℂ`) and d for δ embedded in ℂ, so C(d) = d and d ≠ 0. All sums are over ι. "
                + "For every i assume Bᵢᵢ = 0, Gᵢᵢ = 1, Σⱼ Gᵢⱼaⱼ = 0 and C(qᵢ)qᵢ = 1. For every i ≠ j assume "
                + "Bᵢⱼ C(Hᵢⱼ) = −aᵢ C(aⱼ), Kᵢⱼ = 2HᵢⱼGᵢⱼ and Kᵢⱼ = (1−d) + d qᵢ C(qⱼ).")),
            Paragraph(Text(
                "Put bᵢ = Σⱼ Bᵢⱼ, tᵢ = Σⱼ Bᵢⱼqⱼ and nᵢ = aᵢ C(aᵢ). Under these common hypotheses the norming rows, L(pᵢqᵢ) = bᵢqᵢ − tᵢ for every i, "
                + "hold if and only if the affine mass rows bᵢ = d L pᵢ + 2nᵢ hold for every i. This equivalence allows L = 0 and arbitrary Σᵢ pᵢ.")),
            Paragraph(Text(
                "For the row identity use the frozen `D5.S3.Quantum.Recovery.ProjectiveTwist.StationaryElliptopeExactness.stationary_hadamard_contraction` "
                + "from the module with statement ID `sha256:fc1aac4f7c164b0ce03ce455690869cd728d3c018c46b7b0dc979968c0e94f69`. "
                + "Write pair(S,X) = Σₖ Σⱼ SₖⱼXⱼₖ and qf(X,a) = Σⱼ Σₖ Xⱼₖ(aₖ C(aⱼ)). The contraction says "
                + "pair(S,F·(M−N)) = λ(qf(N,a) − qf(M,a)), with entrywise product, equal diagonals Nₖₖ = Mₖₖ and SₖⱼFⱼₖ = −λ(aₖ C(aⱼ)) for k ≠ j. "
                + "[Pinned supplier](https://github.com/the-omega-institute/trureturing/blob/22d5dd12d61c4b6679e7f64f9f0bc44ff1c36b77/D5/S3/Quantum/Recovery/ProjectiveTwist/StationaryElliptopeExactness.lean) · "
                + "[Pinned frozen record](https://github.com/the-omega-institute/trureturing/blob/22d5dd12d61c4b6679e7f64f9f0bc44ff1c36b77/Golden/Frozen/state/D5/S3/Quantum/Recovery/ProjectiveTwist/StationaryElliptopeExactness.lean.json)")),
            Paragraph(Text(
                "Fix any row i and take S = B, Fⱼₖ = C(Hₖⱼ), Mⱼₖ = C(Gₖⱼ) and λ = 1. Let Vⱼₖ = C(Gₖⱼ) if k = i and j ≠ i, and let Vⱼₖ = 0 otherwise. "
                + "Set N = M−V. The zero diagonal of V gives Nₖₖ = Mₖₖ, and Bₖⱼ C(Hₖⱼ) = −aₖ C(aⱼ) gives the supplier's signed premise. "
                + "Since M−N = V, the pairing selects row i and, using Bᵢᵢ = 0, is Σⱼ Bᵢⱼ C(Hᵢⱼ) C(Gᵢⱼ). "
                + "By linearity in the matrix, qf(N,a) − qf(M,a) = −qf(V,a). Conjugating Σⱼ Gᵢⱼaⱼ = 0 and multiplying by aᵢ gives "
                + "Σⱼ C(Gᵢⱼ)(aᵢ C(aⱼ)) = 0. The diagonal term of this zero sum is nᵢ by Gᵢᵢ = 1. Removing it gives qf(V,a) = −nᵢ, so the contraction gives the pairing nᵢ. "
                + "The doubled product for K and the zero diagonal of B therefore give Σⱼ Bᵢⱼ C(Kᵢⱼ) = 2nᵢ.")),
            Paragraph(Text(
                "Conjugating the coherent entries gives C(Kᵢⱼ) = (1−d) + d C(qᵢ)qⱼ off the diagonal. The diagonal contributes zero after multiplication by Bᵢᵢ. "
                + "Distribute the row sum to obtain 2nᵢ = (1−d)bᵢ + d C(qᵢ)tᵢ. "
                + "In the forward direction multiply the norming row by C(qᵢ) and use C(qᵢ)qᵢ = 1 to get C(qᵢ)tᵢ = bᵢ − Lpᵢ. Substitution gives bᵢ = d L pᵢ + 2nᵢ. "
                + "Conversely substitute the affine row into the coherent identity to get d C(qᵢ)tᵢ = d(bᵢ − Lpᵢ). Cancel d ≠ 0. "
                + "Unit phase gives C(qᵢ) ≠ 0 and identifies the resulting equality as C(qᵢ)L(pᵢqᵢ) = C(qᵢ)(bᵢqᵢ − tᵢ). Cancelling C(qᵢ) recovers the norming row.")),
            Paragraph(Text(
                "For the normalized equivalence add exactly L ≠ 0 and Σᵢ pᵢ = 1, both in ℂ. Put rᵢ = bᵢ − 2nᵢ and R = Σⱼ rⱼ. "
                + "Then the same norming rows hold if and only if L = R/d and pᵢ = rᵢ/R for every i. "
                + "Forward, the row equivalence gives rᵢ = d L pᵢ. Summing and using Σᵢ pᵢ = 1 gives R = d L ≠ 0. Divide by d to obtain L and by R to obtain each pᵢ. "
                + "In reverse, clear d ≠ 0 in L = R/d to get R = Ld ≠ 0 using L ≠ 0. Clear R in the weight equations to get rᵢ = pᵢR = d L pᵢ. "
                + "The affine rows follow, and the reverse row equivalence recovers every norming row.")),
            Paragraph(Text(
                "In a shared-source physical chart G is the product Gram with literal kernel vector a, K is the doubled off-diagonal product of H and G in the coherent gauge, and B is the zero-diagonal signed slack. "
                + "Where Hᵢⱼ ≠ 0 off the diagonal, the target-minus-Hadamard sign gives Bᵢⱼ = −aᵢ C(aⱼ)/C(Hᵢⱼ). This reciprocal requires C(Hᵢⱼ) ≠ 0. "
                + "The common hypotheses use the signed product and allow zero entries of H. The normalized formulas have no explicit q once the coherent chart and unit phases have been supplied. "
                + "The equivalences use complex p and L and either sign of real nonzero δ. In the physical interpretation with real weights and real scale, the affine row sums are real. "
                + "Reality and positivity of weights, positive scale and positive error are further physical conditions.")),
            Paragraph(Text(
                "Shared-source rank and positive semidefiniteness for H and G, oriented tensor and metric realization, the existence of a nonzero physical kernel vector and signed slack, and twist feasibility remain open here. "
                + "In the separate signed tester construction with positive real L, the off-diagonal entries are Sᵢⱼ = Bᵢⱼ/L and the multiplier is λ = 1/L. "
                + "Tester reconstruction with its matching sign and scale, positivity and bounds, phase balance and the local positivity and imbalance conditions remain separate obligations. "
                + "The symmetric double-swap exclusion and at-most-two-scale result, the latitude route and general recovery also remain separate. "
                + "[Signed tester source](https://github.com/the-omega-institute/trureturing/blob/4efca46891ceefbced7f348fab0b0cc6c63d6569/D5/S3/Quantum/Recovery/ProjectiveTwist/CalibratedKernelEffect.lean) · "
                + "[Symmetric exclusion #41789](https://github.com/the-omega-institute/trureturing/pull/41789) · "
                + "[Symmetric scale result #45705](https://github.com/the-omega-institute/trureturing/pull/45705)")),
            Paragraph(Text(
                "Zhang reports 49 exact positive-effect circulant Gram-only controls that fail the shared-source rank and positivity requirements on G and H. "
                + "The fixture program and individual inputs and outputs are unverified here. Whether these controls satisfy the literal algebraic hypotheses of the conditional equivalences is unverified. "
                + "The reported shared-source physical rank and positivity failures exclude treating them as physical stationary instances. "
                + "[Author's report](https://github.com/the-omega-institute/trureturing/issues/39256#issuecomment-7522897420)")),
            Paragraph(Text(
                "The original information-escape audit for both endpoints remains unfinished. A source-bound readout must preserve the complex conjugations, the same kernel vector in the signed and null rows, "
                + "the diagonal and coherent chart hypotheses, and both directions over all rows. The normalized endpoint also requires the normalization and both denominator-dependent conclusions. "
                + "The audit still needs compiled source selection and exact reconstruction, lawful readouts and their positive law, whole-family intervention, sensitivity and actual observational dependence. "
                + "[Audit scope in the preregistration](https://github.com/the-omega-institute/trureturing/issues/39256#issuecomment-7522897420)"))));

    private const string TesterSource =
        "https://github.com/the-omega-institute/trureturing/blob/4efca46891ceefbced7f348fab0b0cc6c63d6569/D5/S3/Quantum/Recovery/ProjectiveTwist/CalibratedKernelEffect.lean";

    private const string TesterMathlib =
        "https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/";

    private static DocumentBlock SignedTesterReconstruction() =>
        new DocumentBlock.Section(H("Reconstruct the signed fixed-source tester"), Blocks(
            Paragraph(Text(
                "After oriented phase matching, the fixed-source score varies the target-minus-Hadamard readout with the source Gram H held fixed. "
                + "Wenlin Zhang (AlyciaBHZ) derives the tester and its positive multiplier from two norming equations and the signed off-diagonal coefficient. "
                + "The exact reconstruction and its paired consequences below are repo-derived from Zhang’s submission. "
                + "[Registered scope](https://github.com/the-omega-institute/trureturing/issues/39256#issuecomment-7518835370) · "
                + "[Fixed-source score](https://github.com/the-omega-institute/trureturing/issues/39256#issuecomment-7475696579) · "
                + "[#41810](https://github.com/the-omega-institute/trureturing/pull/41810) · "
                + "[Authored commit](https://github.com/the-omega-institute/trureturing/commit/30930c95faecee2220c55bf5882ca81350b779d2) · "
                + $"[Exact Lean source]({TesterSource}) · "
                + "[Original Scribe](https://github.com/the-omega-institute/trureturing/blob/4efca46891ceefbced7f348fab0b0cc6c63d6569/Blueprint/D5/S3/Quantum/Recovery/ProjectiveTwist/CalibratedKernelEffect.scribe.cs) · "
                + "[Original Markdown](https://github.com/the-omega-institute/trureturing/blob/4efca46891ceefbced7f348fab0b0cc6c63d6569/Blueprint/D5/S3/Quantum/Recovery/ProjectiveTwist/CalibratedKernelEffect.md)")),
            new DocumentBlock.Section(H("The row and phase equations determine the whole matrix"), Blocks(
                Paragraph(Text(
                    "Take a finite index type ι with decidable equality, and write C(z) for complex conjugation. A matrix of type `CMat` is a function ι → ι → ℂ. "
                    + "Define act(M,v)ᵢ = Σⱼ Mᵢⱼvⱼ and row(M)ᵢ = Σⱼ Mᵢⱼ. For complex vectors p and q and any l ∈ ℂ, define "
                    + "candidate(B,p,l)ᵢⱼ = Bᵢⱼ/l plus a correction equal to pᵢ − row(B)ᵢ/l on the diagonal and zero elsewhere. "
                    + "Define residual(B,q)ᵢ = row(B)ᵢqᵢ − act(B,q)ᵢ and total(B,q) = Σᵢ C(qᵢ) residual(B,q)ᵢ. "
                    + "The action uses q directly. Conjugation enters the weighted total. "
                    + $"[Definitions]({TesterSource}#L23-L35)")),
                Paragraph(Text(
                    "For B with Bᵢᵢ = 0, any complex multiplier μ and any matrix S with row(S) = p and Sᵢⱼ = μBᵢⱼ for i ≠ j, "
                    + "the row sum fixes Sᵢᵢ = pᵢ − μ row(B)ᵢ. This gives every entry of S. "
                    + "Summing the candidate formula directly gives row(candidate(B,p,l)) = p and "
                    + "act(candidate(B,p,l),q)ᵢ = pᵢqᵢ − residual(B,q)ᵢ/l. "
                    + $"[`offdiag_row_reconstruction`]({TesterSource}#L49) · [Candidate identities]({TesterSource}#L37-L47) · "
                    + $"[Mathlib `Finset.sum_erase_add`]({TesterMathlib}Algebra/BigOperators/Group/Finset/Basic.lean#L779)")),
                Paragraph(Text(
                    "Now assume Bᵢᵢ = 0, C(qᵢ)qᵢ = 1 for every i and Σᵢ pᵢ = 1 in ℂ. Let `bounds` be any predicate on complex matrices. "
                    + "There exist a real λ > 0 and an S satisfying bounds(S), row(S) = p, act(S,q) = 0 and Sᵢⱼ = λBᵢⱼ for every i ≠ j "
                    + "if and only if there exists a real L > 0 such that total(B,q) equals the complex cast of L, bounds(candidate(B,p,L)) holds, "
                    + "and L(pᵢqᵢ) = residual(B,q)ᵢ for every i. Real scalars in complex expressions are cast into ℂ. "
                    + $"[`tester_reconstruction`]({TesterSource}#L69)")),
                Paragraph(Text(
                    "Forward, the row equation forces S = candidate(B,p,1/λ). The phase equation then reads pᵢqᵢ = λ residual(B,q)ᵢ. "
                    + "Multiply by C(qᵢ) and sum to obtain λ total(B,q) = Σᵢ pᵢ = 1. Thus L = 1/λ > 0, "
                    + "and dividing each phase equation by λ gives the required residual equation. The bounds carry over by equality of matrices. "
                    + "In reverse, take λ = 1/L and S = candidate(B,p,L). The candidate has the required rows and off-diagonal entries. "
                    + "The residual equations give act(S,q) = 0, and the given predicate applies to this same S. "
                    + "Whenever a tester exists, the total fixes L and λ uniquely and the candidate fixes the full S.")))),
            new DocumentBlock.Section(H("The target-minus-Hadamard sign and the Gram pairing"), Blocks(
                Paragraph(Text(
                    "On any index type with decidable equality, take a complex matrix H and vector a. "
                    + "The original `physicalKernelEffect` is Bᵢᵢ = 0 and Bᵢⱼ = −aᵢC(aⱼ)/C(Hᵢⱼ) for i ≠ j. "
                    + "Assume Hᵢⱼ ≠ 0 off the diagonal. Conjugation preserves nonzero entries, so −C(Hᵢⱼ)Bᵢⱼ = aᵢC(aⱼ) for every i ≠ j. "
                    + "For every i ≠ j, real scale l and complex entry variation v, the complex product (lBᵢⱼ)C(−Hᵢⱼv) equals l aᵢC(aⱼ)C(v). "
                    + "This sign already holds before taking the real score. With nonzero a and positive scale, the scaled slack λaa† is PSD of rank one. "
                    + $"[Signed effect definition]({TesterSource}#L128) · [`physical_kernel_slack`]({TesterSource}#L132) · [`signed_score_entry`]({TesterSource}#L146)")),
                Paragraph(Text(
                    "For the signed equivalence return to a finite index type with decidable equality. With this B, take the same complex p and q, unit phases, Σᵢ pᵢ = 1, and arbitrary bounds. "
                    + "On the tester side replace the off-diagonal condition by −C(Hᵢⱼ)Sᵢⱼ = λaᵢC(aⱼ) for every i ≠ j. "
                    + "Cancelling the nonzero conjugate gives Sᵢⱼ = λBᵢⱼ, and multiplying back recovers the signed condition. "
                    + "The two norming equations, the bounds on the full S, and all the conditions on the positive L side are exactly those of the general equivalence. "
                    + $"[`physical_tester_reconstruction`]({TesterSource}#L156)")),
                Paragraph(Text(
                    "Keep Hᵢⱼ ≠ 0 off diagonal and this same a and B. For complex matrices G and K with Gᵢᵢ = 1 and Kᵢⱼ = 2HᵢⱼGᵢⱼ for i ≠ j, "
                    + "suppose ΣᵢΣⱼ aᵢC(aⱼ)C(Gᵢⱼ) = 0. Then ΣᵢΣⱼ BᵢⱼC(Kᵢⱼ) = 2Σᵢ aᵢC(aᵢ). "
                    + "The off-diagonal summands are −2aᵢC(aⱼ)C(Gᵢⱼ). The omitted diagonal of the zero contraction contributes Σᵢ aᵢC(aᵢ). "
                    + "K has arbitrary diagonal because Bᵢᵢ = 0. A second input for this result is the literal null equation act(G,a)ᵢ = 0 for every i. "
                    + "Indeed the scalar contraction is Σᵢ aᵢC(act(G,a)ᵢ), which vanishes under that equation. "
                    + $"[`pairing_with_normalized_product`]({TesterSource}#L189) · [`kernel_gives_pairing`]({TesterSource}#L212)")),
                Paragraph(Text(
                    "For the independently checked pairing application, use `StationaryElliptopeExactness.stationary_hadamard_contraction` "
                    + "with tester B, source factor Fⱼᵢ = C(Hᵢⱼ), product G′ⱼᵢ = C(Gᵢⱼ), comparator Y = I and complex scale 1. "
                    + "The unit diagonals agree and BᵢⱼFⱼᵢ = −aᵢC(aⱼ) for every i ≠ j. In the supplier’s convention, qf(G′,a) is the given zero contraction and qf(I,a) = Σᵢ aᵢC(aᵢ). "
                    + "Doubling the resulting pairing gives the K identity. The stated matrix assumptions suffice without a Hermitian premise on G. "
                    + "The frozen module GID is `D5/S3/Quantum/Recovery/ProjectiveTwist/StationaryElliptopeExactness` with statement ID "
                    + "`sha256:fc1aac4f7c164b0ce03ce455690869cd728d3c018c46b7b0dc979968c0e94f69`. "
                    + "[Pinned supplier](https://github.com/the-omega-institute/trureturing/blob/c651e7a5a352bdb585a6a5ee1706da69b95038f7/D5/S3/Quantum/Recovery/ProjectiveTwist/StationaryElliptopeExactness.lean#L91) · "
                    + "[Pinned frozen record](https://github.com/the-omega-institute/trureturing/blob/c651e7a5a352bdb585a6a5ee1706da69b95038f7/Golden/Frozen/state/D5/S3/Quantum/Recovery/ProjectiveTwist/StationaryElliptopeExactness.lean.json)")))),
            new DocumentBlock.Section(H("The two positive effects supply the trace bounds"), Blocks(
                Paragraph(Text(
                    "On a finite index type define flatTrace(B) = Σᵢ row(B)ᵢ, phaseTrace(B,q) = Σᵢ C(qᵢ) act(B,q)ᵢ, "
                    + "and qform(M,x,y) = Σᵢ C(xᵢ) act(M,y)ᵢ. For any B and unit q, distributing the residual gives "
                    + "total(B,q) = flatTrace(B) − phaseTrace(B,q). For any B, K, q and real δ, "
                    + "if BᵢⱼC(Kᵢⱼ) = BᵢⱼC((1−δ) + δqᵢC(qⱼ)) for every i,j, summing gives "
                    + "ΣᵢΣⱼ BᵢⱼC(Kᵢⱼ) = (1−δ) flatTrace(B) + δ phaseTrace(B,q). Both trace identities require only finiteness of the index type. "
                    + $"[Trace definitions]({TesterSource}#L229-L230) · [Form definition]({TesterSource}#L339) · "
                    + $"[`total_is_trace_difference`]({TesterSource}#L233) · [`coherent_trace_pairing`]({TesterSource}#L246)")),
                Paragraph(Text(
                    "Let M be Hermitian, so Mᵢⱼ = C(Mⱼᵢ), with Re qform(M,w,w) ≥ 0 for every w. Take real p with Σᵢ (pᵢ cast to ℂ) = 1 "
                    + "and unit q satisfying act(M,q)ᵢ = pᵢqᵢ for every i. For any k put x = qₖeₖ, supported just at k. "
                    + "Then qform(M,x,x) = Mₖₖ, qform(M,x,q) = qform(M,q,x) = pₖ, and qform(M,q,q) = 1. "
                    + "Cauchy–Schwarz for the PSD form gives pₖ² ≤ Re Mₖₖ, including singular M and pₖ = 0. "
                    + $"[`normed_psd_diagonal`]({TesterSource}#L369) · "
                    + $"[Mathlib `Matrix.IsHermitian.star_dotProduct_mulVec_comm`]({TesterMathlib}LinearAlgebra/Matrix/Hermitian.lean#L308) · "
                    + $"[Mathlib `Matrix.PosSemidef.of_dotProduct_mulVec_nonneg`]({TesterMathlib}LinearAlgebra/Matrix/PosDef.lean#L310) · "
                    + $"[Mathlib `Matrix.toMatrixInnerProductSpace`]({TesterMathlib}Analysis/Matrix/Order.lean#L316) · "
                    + $"[Mathlib `inner_mul_inner_self_le`]({TesterMathlib}Analysis/InnerProductSpace/Basic.lean#L281)")),
                Paragraph(Text(
                    "Take two Hermitian PSD effects S and T with unit q and the same normalized real p. Assume separately that row(S)ᵢ = pᵢ, "
                    + "act(T,q)ᵢ = pᵢqᵢ, and Sᵢᵢ + Tᵢᵢ = pᵢ for every i. Use the diagonal inequality on S with the flat vector 1 and on T with q. "
                    + "Writing s = Σᵢ pᵢ², summation bounds each real trace below by s. Their sum is 1 by the complementary diagonal. "
                    + "Thus s ≤ Re tr(T) ≤ 1−s. "
                    + $"[`dual_effect_trace_sandwich`]({TesterSource}#L423)")),
                Paragraph(Text(
                    "For the reconstructed trace take zero-diagonal B, real E and L with flatTrace(B) equal to the complex cast of E, "
                    + "and S = candidate(B,p,L) with the real p cast into ℂ. Assume this S and its companion T are Hermitian PSD, q is unit, "
                    + "the cast weights sum to 1, act(T,q)ᵢ = pᵢqᵢ, and Sᵢᵢ + Tᵢᵢ = pᵢ for every i. "
                    + "The candidate has row(S) = p and the complementary diagonal forces Tᵢᵢ = row(B)ᵢ/L. "
                    + "Summing gives Re tr(T) = E/L, so s ≤ E/L ≤ 1−s. The trace statement uses Lean’s division with x/0 = 0 and allows L = 0. "
                    + $"[`reconstructed_effect_trace`]({TesterSource}#L453)")),
                Paragraph(Text(
                    "For four arbitrary real weights with p₀ + p₁ + p₂ + p₃ = 1, Cauchy–Schwarz with the all-ones vector gives "
                    + "1 ≤ 4(p₀² + p₁² + p₂² + p₃²). Hence s ≥ 1/4 even when some weights are negative. "
                    + $"[`four_weight_square_floor`]({TesterSource}#L286) · "
                    + $"[Mathlib `Finset.sum_mul_sq_le_sq_mul_sq`]({TesterMathlib}Algebra/Order/BigOperators/Ring/Finset.lean#L171)")))),
            new DocumentBlock.Section(H("The correctly signed multiplier window"), Blocks(
                Paragraph(Text(
                    "For real δ, L, E, Q, n and s, assume L > 0, n > 0, δ < 1/4 ≤ s, L = E−Q, "
                    + "(1−δ)E + δQ = 2n and s ≤ E/L ≤ 1−s. Substituting Q = E−L gives E/L = δ + 2n/L. "
                    + "Since 2n > 0, the two bounds give (s−δ)/(2n) ≤ 1/L ≤ (1−s−δ)/(2n), with 0 < (s−δ)/(2n). "
                    + $"[`positive_slack_window`]({TesterSource}#L264)")),
                Paragraph(Text(
                    "For the calibrated window use B from H and a with Hᵢⱼ ≠ 0 off diagonal, Gᵢᵢ = 1, act(G,a) = 0, and unit q. "
                    + "Require both Kᵢⱼ = 2HᵢⱼGᵢⱼ and Kᵢⱼ = (1−δ) + δqᵢC(qⱼ) off diagonal. Require Σᵢ aᵢC(aᵢ), flatTrace(B), "
                    + "phaseTrace(B,q), and total(B,q) to equal the complex casts of real n, E, Q, and L, respectively. "
                    + "Supply L > 0, n > 0, δ < 1/4 ≤ s, and both bounds s ≤ E/L and E/L ≤ 1−s. "
                    + "Zero diagonal of B extends the off-diagonal coherence to the all-entry weighted equality. The literal-kernel pairing and coherent trace formula then give "
                    + "(1−δ)E + δQ = 2n, and the trace difference gives L = E−Q. The scalar argument gives both bounds on 1/L and the strictly positive lower endpoint. "
                    + "For a reconstructed tester this is the window for λ. The trace sandwich can supply its two trace inputs when both positive effects satisfy the stated conditions. "
                    + $"[`calibrated_multiplier_window`]({TesterSource}#L308)")),
                Paragraph(Text(
                    "The sign diagnostic assumes real δ, L, E, Q and n with L > 0, n > 0, δ < 1/4, L = E−Q and 1/4 ≤ E/L. "
                    + "Using the opposite calibration (1−δ)E + δQ = −2n gives E/L = δ − 2n/L < 1/4, a contradiction. "
                    + "The contradiction diagnoses the erroneous sign under those hypotheses. Physical exclusion still requires a result about the actual signed score. "
                    + $"[`opposite_sign_incompatible`]({TesterSource}#L295)")))),
            new DocumentBlock.Section(H("Evidence and open physical conditions"), Blocks(
                Paragraph(Text(
                    "The prior scoped native Lean 4.35 check at dev `c651e7a5a352bdb585a6a5ee1706da69b95038f7` checked all 16 exact original theorem types "
                    + "and their ten definitions at source head `4efca46891ceefbced7f348fab0b0cc6c63d6569`. It checked 14 independent applications, "
                    + "the general equivalence in the original source, and the signed reduction using that equivalence. The checked declarations use `propext`, "
                    + "`Classical.choice` and `Quot.sound`. This evidence applies to the exact pinned sources and native Mathlib dependencies. "
                    + "[Preservation scope and evidence](https://github.com/the-omega-institute/trureturing/issues/39256#issuecomment-7873412899)")),
                Paragraph(Text(
                    "Finite quantum detection via semidefinite programming is literature-attested in Eldar, Megretski and Verghese, "
                    + "*Designing optimal quantum detectors via semidefinite programming*, equations (14)–(20) for the trace dual and complementary slackness. "
                    + "That background concerns minimum-error detection. The fixed-source reconstruction and paired applications use the traceable repository derivation above. "
                    + "[Library note](../../../../../../Library/Entropy/eldar2003detectors.md) · [DOI](https://doi.org/10.1109/TIT.2003.809510)")),
                Paragraph(Text(
                    "These exact equations and inequalities are independent of laboratory data. Zhang reports Gaussian-rational controls on 306 reflected "
                    + "rank-two source and rank-three product Gram fixtures with 3,672 nonzero signed score comparisons. Per-case inputs, the replay program and "
                    + "individual outcomes remain unverified here. No passing physical stationary twist has been established by the controls. "
                    + "[Author’s report](https://github.com/the-omega-institute/trureturing/issues/39256#issuecomment-7518835370)")),
                Paragraph(Text(
                    "Physical application still requires a single matched realization of the actual rank-two PSD source and rank-three PSD product Grams, "
                    + "with shared source, labels, reflected gauge, unit phases and oriented tensor and Bargmann data. One must verify genuine stationarity, "
                    + "positive slack, the same nonzero literal null vector in G and in the signed coefficient, nonzero H off diagonal and the actual doubled coherent K. "
                    + "The candidate and its companion still have to meet the physical phase balance, both norming directions, positive-effect bounds, "
                    + "complementary diagonal and trace conditions, and the connection to the actual objective and kernel-angle sensitivity. "
                    + "Twist feasibility and general recovery remain open in this scope. The latitude route and symmetric exclusion have separate scopes. "
                    + "[Latitude #41774](https://github.com/the-omega-institute/trureturing/pull/41774) · "
                    + "[Symmetric exclusion #41789](https://github.com/the-omega-institute/trureturing/pull/41789)")),
                Paragraph(Text(
                    "The original typed readout and realization audit remains open. A readout must bind the finite index type and instances, conjugation, B or the same H and a, "
                    + "p, q, arbitrary bounds, nonzero entries and both directions of the equivalence, including the positive scale, all matrix entries and every residual equation. "
                    + "For the calibrated application it must also bind the literal kernel, both K identities, real mass and trace casts, and both positive norming effects with their trace conditions. "
                    + "The audit still needs an enrolled typed template, exact source selection and reconstruction, realization equivalence, a lawful readout with its positive law, "
                    + "whole-family intervention, fixed-anchor sensitivity and actual observational dependence. "
                    + "[Registered scope](https://github.com/the-omega-institute/trureturing/issues/39256#issuecomment-7518835370)"))))));
}
