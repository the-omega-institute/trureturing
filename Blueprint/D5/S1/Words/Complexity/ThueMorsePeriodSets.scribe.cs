using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Words.Complexity;

internal sealed class ThueMorsePeriodSetsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Words/Complexity/ThueMorsePeriodSets.";
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Uniform growth of the number of period sets over all Thue-Morse factors.",
        H("Period sets at every length"),
        Blocks(
            Describe.Lean(DescribeId.Create("period-set-divergence"),
                DeclarationHandle.Create(Prefix + "period_set_divergence"),
                H("A logarithmic lower bound"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At length n, collect the sets of positive periods below n over all starting positions. Doubling a factor and trimming at most one end preserves a copy of every comparison. Halving its even periods recovers the shorter period set. At even lengths from four onward, an unaligned factor has neither a one-letter nor a two-letter border, while aligned factors always have one of them. At lengths congruent to one modulo four from five onward, two trims have the same projection but differ on the two-letter border. Every two halvings therefore give a strict decrease until the length falls below four. Iteration gives at least k + 1 distinct period sets whenever n is at least four to the power k."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S1/Words/Complexity/ThueMorseReducedAbelianOdd"))]));
}
