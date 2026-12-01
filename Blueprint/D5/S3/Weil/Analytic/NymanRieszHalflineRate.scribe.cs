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
                        "Fix damping e in (0, 1/4] and a shift b in (0, e). "
                        + "The pointwise sum of the fractional dilations with coefficients "
                        + "μ(n)n^(-2e), multiplied by x^(-e), belongs to L²(0,∞). "
                        + "For every real X ≥ 1 the squared norm of the error from using "
                        + "the weights 1 − n/X through floor(X) is at most K X^(-2b) "
                        + "with a single positive constant K for the fixed e and b.")),
                    Paragraph(Text(
                        "The Mellin formula for a single dilation yields the transform of "
                        + "each finite sum. Subtracting two finite transforms cancels "
                        + "the reciprocal zeta term in the two arithmetic error estimates. "
                        + "Mellin–Plancherel with measure dt/(2π) bounds the physical-space "
                        + "difference. The pointwise series is absolutely convergent, so "
                        + "Fatou's lemma passes this bound to its actual fractional-part limit.")),
                    Paragraph(Text(
                        "Classical RH gives nonvanishing to the right of the critical line "
                        + "away from the pole, as needed in the arithmetic estimate. "
                        + "The constant here depends on the fixed damping. The limit of "
                        + "vanishing damping requires a separate argument."))),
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
