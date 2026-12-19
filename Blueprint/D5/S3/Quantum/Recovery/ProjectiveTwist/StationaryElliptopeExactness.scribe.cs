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
}
