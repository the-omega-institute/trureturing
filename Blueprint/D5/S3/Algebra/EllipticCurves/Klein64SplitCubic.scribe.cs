using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Algebra.EllipticCurves;

internal sealed class Klein64SplitCubicDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Rational abscissas of the split cubic in the retention experiment",
        H("Rational abscissas of the split cubic"),
        Blocks(Describe.Lean(
            DescribeId.Create("klein64-split-cubic-abscissas"),
            DeclarationHandle.Create("D5/S3/Algebra/EllipticCurves/Klein64SplitCubic.rational_abscissas"),
            H("Five possible rational abscissas"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("The split descent at 2 and 5 limits the image of the descent map to four square-class signatures. The three rational roots account for a two-torsion group of size four. At good reduction modulo seven the curve has eight points, and the eight displayed rational points exhaust that bound."))),
            DescribeRole.Theorem))));
}
