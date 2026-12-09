using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.RetainedChildReadout;

internal sealed class AttainableSetsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The attainable table set is compact",
        H("The attainable table set is compact"),
        Blocks(Describe.Lean(
            DescribeId.Create("retained-gram-compact"),
            DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/RetainedChildReadout/AttainableSets.attainable_compact"),
            H("The attainable table set is compact"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("The Frobenius-normalized factor domain is closed and each of its complex entries lies in the closed unit disk."))),
            DescribeRole.Theorem),
        Describe.Lean(
            DescribeId.Create("retained-gram-semialgebraic"),
            DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/RetainedChildReadout/AttainableSets.attainable_semialgebraic"),
            H("The attainable table set is semialgebraic"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("Project the polynomial graph defined by one energy equation and the table entry equations onto the real table coordinates."))),
            DescribeRole.Theorem))));
}
