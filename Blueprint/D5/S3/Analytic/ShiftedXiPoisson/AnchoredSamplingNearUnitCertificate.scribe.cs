using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson;

internal sealed class AnchoredSamplingNearUnitCertificateDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Uniform derivative estimates near unit scale",
        H("Rational enclosures for the gap comparison"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("near-unit-gap-certificate"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingNearUnitCertificate.near_unit_gap_certificate"),
                H("Rational enclosures for the gap comparison"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For every scale t in [9999/10000, 1], the radial derivative of the normalized cost changes sign between the test ratios 0.70469 and 0.70471. When the cost ratio is in that enclosure, the quotient stationarity numerator is at least 0.00054 at 0.5875 and at most −0.00016 at 0.592.")),
                    Paragraph(Text("For ratio pairs in these two enclosures the cost curvature is at least 147.28. The scale derivative expression for the quotient at fixed test ratio is at most −3.85. Interval operations use rational endpoints and strictly positive denominators. The stationarity numerator estimates split the scale interval at 0.99995."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingUniqueness"))
        ]));
}
