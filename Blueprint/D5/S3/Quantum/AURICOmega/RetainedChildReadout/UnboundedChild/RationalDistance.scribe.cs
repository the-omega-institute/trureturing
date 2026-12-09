using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild;

internal sealed class RationalDistanceDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact total variation of the rational tables",
        H("Exact total variation of the rational tables"),
        Blocks(Describe.Lean(
            DescribeId.Create("unbounded-child-variation"),
            DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/RationalDistance.indexed_variation"),
            H("Exact total variation of the rational tables"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("Break the 64 cells into four diagonal blocks and twelve off-diagonal blocks. The signs of their differences give the formula."))),
            DescribeRole.Theorem),
        Describe.Lean(
            DescribeId.Create("unbounded-child-convergence"),
            DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/RationalDistance.variation_converges"),
            H("Convergence in total variation"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("The index parameter tends to zero, so the computed distance tends to zero."))),
            DescribeRole.Theorem))));
}
