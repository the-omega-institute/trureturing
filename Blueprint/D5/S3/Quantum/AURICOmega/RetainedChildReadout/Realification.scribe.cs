using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.RetainedChildReadout;

internal sealed class RealificationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Realification preserves the table with twice the child dimension",
        H("Realification preserves the table with twice the child dimension"),
        Blocks(Describe.Lean(
            DescribeId.Create("retained-gram-doubling"),
            DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/RetainedChildReadout/Realification.realify_density"),
            H("Realification preserves the table with twice the child dimension"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("The real matrix of complex multiplication preserves positivity. The same factor multiplies the squared block norms and the purity."))),
            DescribeRole.Theorem))));
}
