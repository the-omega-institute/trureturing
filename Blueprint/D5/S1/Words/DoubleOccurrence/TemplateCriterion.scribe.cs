using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Words.DoubleOccurrence;

internal sealed class TemplateCriterionDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Words/DoubleOccurrence/TemplateCriterion.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Boundary joins characterize accepted templates independently of the long lengths.",
        H("Testing the Contracted Templates"),
        Blocks(
            Describe.Lean(DescribeId.Create("the-boundary-test"),
                DeclarationHandle.Create(Prefix + "accepts_iff_join_counts"), H("The boundary test"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For k slots, acceptance requires zero joined boundaries at first. Some first occurrence represents a pair whose deletion produces k minus 4 joined boundaries, leaving exactly one maximal pair."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("invariance-under-changing-long-lengths"),
                DeclarationHandle.Create(Prefix + "normalizeLengths_accepts"), H("Invariance under changing long lengths"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The boundary test uses the distinction between singleton and long blocks and the orientation of each long pair. Changing long lengths to two preserves acceptance."))), DescribeRole.Theorem))));
}
