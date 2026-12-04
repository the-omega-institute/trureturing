using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Matrix.QuadraticModulus;

internal sealed class RectangularPaddingDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Literal rectangular zero padding preserves the full complex cross Gram and trace pairing.",
        H("Carrier identities for the direct rectangular norm proof"),
        Blocks(Describe.Lean(
            DescribeId.Create("quadratic-rectangular-padding-cross-gram"),
            DeclarationHandle.Create("D5/S3/Quantum/Matrix/QuadraticModulus/RectangularPadding.rectangularPad_crossGram"),
            H("The entire cross Gram, with additional zeros"),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("For arbitrary finite row and column "
                + "types, pad a complex rectangle Z as the upper-right "
                + "block of a square zero matrix on the sum carrier. "
                + "For any two such rectangles Y,Z, the product of "
                + "the padded adjoint of Y and padded Z is exactly "
                + "the lower-right corner Y* Z with all other blocks "
                + "zero. Consequently its full complex trace equals "
                + "Tr(Y* Z). Padding is injective and preserves zero. "
                + "The full Cartesian stack retains both components "
                + "and has Gram sum_a H_a* H_a, equal to sum_a H_a "
                + "squared for actual Hermitian components. These are "
                + "generic consumed carrier adapters. They are not a "
                + "standalone content witness, a duality theorem or "
                + "an implementation of the unchanged complete host."))),
            DescribeRole.Theorem))));
}
