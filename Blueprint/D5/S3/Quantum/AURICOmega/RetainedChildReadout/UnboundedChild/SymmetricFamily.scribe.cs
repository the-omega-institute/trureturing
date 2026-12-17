using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild;

internal sealed class SymmetricFamilyDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Realizing the normalized rational table by symmetric projections",
        H("Realizing the normalized rational table by symmetric projections"),
        Blocks(Describe.Lean(
            DescribeId.Create("unbounded-child-symmetric-rational-table"),
            DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/SymmetricFamily.normalized_factor_trace"),
            H("Trace pairings recover the normalized rational entries"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("For each k the symmetric family has four rank-k projections in dimension 2k+1. Pair each projection with its complement and multiply the eight factors by 1/(4√(2k+1)). Their trace pairings give the entries of the rational table used in the attainable-dimension proof."))),
            DescribeRole.Theorem))));
}
