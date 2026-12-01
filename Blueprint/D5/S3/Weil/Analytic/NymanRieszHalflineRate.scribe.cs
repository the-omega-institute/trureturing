using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.Analytic;

internal sealed class NymanRieszHalflineRateDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The fixed-damping Riesz rate on the positive half-line",
        H("The fixed-damping Riesz rate on the positive half-line"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("riesz-halfline-rate"),
                DeclarationHandle.Create(
                    "D5/S3/Weil/Analytic/NymanRieszHalflineRate.halfline_rate_fixed_damping"),
                H("Riesz cutoffs approximate the pointwise fractional-part series"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Weil/baezduarte2002nyman")),
                Blocks(
                    Paragraph(Text(
                        "Fix damping e in (0, 1/4] and a shift b in (0, e). For x > 0, "
                        + "sum the terms x^(-e) μ(n)n^(-2e) {1/(nx)} over integers n ≥ 1. "
                        + "The finite approximation multiplies each term by 1 − n/X "
                        + "and sums through floor(X). Both functions belong to L²(0,∞). "
                        + "For every real X > 0 their squared distance is at most "
                        + "K X^(-2b) with a single positive constant K for the fixed e and b. "
                        + "Below X = 1 the cutoff is empty, and the only weight at X = 1 is zero. "
                        + "The bound there gives the result for 0 < X < 1 since X^(-2b) ≥ 1.")),
                    Paragraph(Text(
                        "Báez–Duarte, §2.2, equations (2.6)–(2.7), gives the Mellin formula "
                        + "for the fractional part and its use with sharp cutoffs. "
                        + "Here subtracting two Riesz-weighted finite transforms cancels "
                        + "the reciprocal zeta term in the two arithmetic error estimates. "
                        + "Mellin–Plancherel with measure dt/(2π) bounds the physical-space "
                        + "difference. The pointwise series is absolutely convergent, so "
                        + "Fatou's lemma passes this bound to its actual fractional-part limit.")),
                    Paragraph(Text(
                        "The frozen riemannHypothesis in D5.S3.Zeros.GRH gives zeta "
                        + "nonvanishing to the right of the critical line "
                        + "away from the pole, as needed in the arithmetic estimate. "
                        + "The Mellin error estimate uses e ≤ 1/4 and b < e. "
                        + "The constant here depends on the fixed damping. The limit of "
                        + "vanishing damping requires a separate argument. "
                        + "The same cutoff and damping appear in Quantum Geometry, appendix M."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Weil/Analytic/NymanRieszMellinError")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Weil/Analytic/NymanMellinL2")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Weil/ZetaPntBounds/NymanWeightedFractionalInjectivity")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Zeros/GRH"))
        ]));
}
