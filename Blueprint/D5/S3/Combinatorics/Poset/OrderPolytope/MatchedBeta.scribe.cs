using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Poset.OrderPolytope;

internal sealed class MatchedBetaDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Poset/OrderPolytope/MatchedBeta";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A matched-mean Beta density bounds the second moment across a single superlevel interval.",
        H("The matched-mean Beta bound"),
        Blocks(Describe.Lean(
            DescribeId.Create("secondmoment-le-matchedbeta"),
            DeclarationHandle.Create(Module + ".secondMoment_le_matchedBeta"),
            H("The matched-mean Beta bound"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(
                    Paragraph(Text("Compare a density on the unit interval with a Beta density of equal mass and mean. Log- "
                        + "concavity in the threshold coordinate makes the strict upper set of the density "
                        + "difference an interval. A quadratic changing sign at the two endpoints of that interval "
                        + "bounds the second moment by the Beta moment."))),
            DescribeRole.Theorem))));
}
