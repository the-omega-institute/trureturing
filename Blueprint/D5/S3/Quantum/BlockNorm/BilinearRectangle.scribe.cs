using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.BlockNorm;

internal sealed class BilinearRectangleDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/BlockNorm/BilinearRectangle.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Simultaneous sign averaging controls the two opposite-corner inner products of a complex bilinear contraction.",
        H("Complex bilinear rectangle"),
        Blocks(Describe.Lean(
            DescribeId.Create("bilinear-rectangle-cap"),
            DeclarationHandle.Create(Owner + "bilinear_cap"),
            H("Balance and optimize the two input radii"),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(
                "Restrict a contractive complex bilinear map to two orthonormal input pairs. " +
                "Each corner deficit is one minus its squared norm. Averaging the two simultaneous signs gives two inner-product terms whose phases align independently. " +
                "At unit radii this gives the balanced bound. Optimizing over the product and ratio of positive radii bounds the sum of the two moduli by the sum of the corresponding geometric means of deficits. " +
                "A positive approximation includes zero deficits."))),
            DescribeRole.Theorem))));
}
