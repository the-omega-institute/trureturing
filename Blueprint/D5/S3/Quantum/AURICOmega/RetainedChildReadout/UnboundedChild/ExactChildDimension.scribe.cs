using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild;

internal sealed class ExactChildDimensionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact retained child dimension of the rational table",
        H("Exact retained child dimension of the rational table"),
        Blocks(Describe.Lean(
            DescribeId.Create("unbounded-child-exact-rank"),
            DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/ExactChildDimension.exact_child_dimension"),
            H("Exact retained child dimension of the rational table"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("The symmetric projection family attains the rank bound. Orthogonality within each pair recovers complementary projections on the common support in any Gram factorization."))),
            DescribeRole.Theorem))));
}
