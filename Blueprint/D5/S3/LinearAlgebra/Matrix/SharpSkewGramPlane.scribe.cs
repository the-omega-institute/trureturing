using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra.Matrix;

internal sealed class SharpSkewGramPlaneDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The sharp planar skew interval is determined by the sum of the two Gram column lengths.",
        H("Sharp skew realization on a Gram spectral plane"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("feasible-iff"),
                DeclarationHandle.Create("D5/S3/LinearAlgebra/Matrix/SharpSkewGramPlane.feasible_iff"),
                H("Orthogonal columns realize exactly the sharp skew interval"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For two nonnegative prescribed column lengths, two-dimensional orthogonal columns with the given lengths and an assigned skew entry exist exactly when the absolute skew entry is at most the sum of the lengths.")),
                    Paragraph(Text("Necessity bounds the two contributing entries by their column lengths. Sufficiency divides the desired skew entry by the sum of lengths and uses the square root of one minus its square for the other entry of a planar rotation. The zero-sum case uses zero columns.")),
                    Paragraph(Text("This supplies the planar algebraic component of a local fluid-rest Hessian compatibility test in the marked radiation constraint."))),
                DescribeRole.Theorem)
        ), []));
}
