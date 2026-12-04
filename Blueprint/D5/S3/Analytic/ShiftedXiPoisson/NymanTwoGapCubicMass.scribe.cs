using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson;

internal sealed class NymanTwoGapCubicMassDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The cubic mass of two ordered gaps",
        H("The cubic mass of two ordered gaps"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("pair-cubic-mass"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/NymanTwoGapCubicMass.cubicGapMass_pair"),
                H("Evaluate the two-gap cubic mass"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For 0 ≤ p < q, partial fractions express the residual kernel as the difference of two scaled Cauchy tails divided by q²−p²."
                    + " " + "Integrating gives K(p,q) = 2(q⁵−p⁵)/(q²−p²)."
                    + " " + "The open ordering keeps the denominator nonzero and allows p = 0."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("pair-cubic-lower-bound"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/NymanTwoGapCubicMass.two_le_cubicGapMass_pair"),
                H("A lower bound uniform in the gap ratio"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The two-gap formula gives K(p,q) ≥ 2q³, since q³p² ≥ p⁵."
                    + " " + "This lower bound controls division by the cubic mass as both gaps shrink and the ratio approaches either endpoint or varies without converging."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanCubicGapDefect"))
        ]));
}
