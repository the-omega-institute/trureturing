using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational;

internal sealed class AxesDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Rational support and the three axes",
        H("Rational support and the three axes"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("tetrahedral-rational-axes"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/TetrahedralRational/Axes.rational_tetrahedral_axes_with_rank"),
                H("Rational support and the three axes"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a rational symmetric matrix with positive semidefinite complexification and the exact tetrahedral reading, the rational support projector has the same rank as the matrix. That rank is at most twice the child dimension. Four compressed parent projections give three pairwise anticommuting rational axes. The associated weighted traces retain the equal and unequal parent readings."))),
                DescribeRole.Theorem))));
}
