using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Algebra.AffineWalsh;

internal sealed class AxisWalshAlgebraDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Quantum/Algebra/AffineWalsh/AxisWalshAlgebra";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The single-axis affine action in Walsh coordinates over a field of characteristic zero.",
        H("The one-axis affine image is the full Walsh lower block algebra"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("axis-forward-walsh-lower-block"),
                DeclarationHandle.Create(Gid + ".axisForwardWalshImage_iff_lowerBlock"),
                H("The one-axis affine image is the full Walsh lower block algebra"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The Walsh conjugate of every forward affine generator has zero "
                    + "entries in the constant output row for all nonconstant inputs. "
                    + "This condition is closed under algebra operations. The established "
                    + "one-axis matrix-unit proof supplies all remaining positions, and "
                    + "scalar extension keeps each of those matrix units in the image. "
                    + "Thus the only constrained block is the constant output row on "
                    + "nonconstant inputs."))),
                DescribeRole.Theorem))));
}
