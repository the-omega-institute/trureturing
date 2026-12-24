using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild;

internal sealed class GramRelationsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Transporting linear relations through trace Gram data",
        H("Transporting linear relations through trace Gram data"),
        Blocks(Describe.Lean(
            DescribeId.Create("unbounded-child-gram-transport"),
            DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/GramRelations.transport_pair_relations"),
            H("Recover the paired relations from the trace Gram matrix"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("Matching trace Gram matrices for two Hermitian factor families preserve the common sum of each pair, the scalar relation with the four positive-labelled factors, and nonvanishing of the common pair sum."))),
            DescribeRole.Theorem))));
}
