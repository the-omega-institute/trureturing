using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutations;

internal sealed class SharedScoreCycleBoundDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Permutations/SharedScoreCycleBound.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A shared additive shift can realize all but one row per complete nontrivial permutation cycle.",
        H("Sharp Shared-Score Success Bound"),
        Blocks(
            Describe.Lean(DescribeId.Create("least-score-maximizer"),
                DeclarationHandle.Create(Owner + "Wins"), H("Least maximizer"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A winner has maximal score and beats every smaller label strictly."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("complete-permutation-cycles"),
                DeclarationHandle.Create(Owner + "fullCycles"), H("Complete cycles"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Keep the nontrivial cycle factors whose supports lie in the specified set of rows."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("shared-score-success-rows"),
                DeclarationHandle.Create(Owner + "successes"), H("Successful rows"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At a row indexed by a moved point, the unshifted score must select its successor and the shifted score must select the point itself. Each row has an independent initial score vector. The same real increment is added to every row."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("shared-score-feasibility"),
                DeclarationHandle.Create(Owner + "feasible_iff"), H("Simultaneous feasibility"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("A set of moved points admits simultaneous success exactly when it contains no complete cycle support.")),
                    Paragraph(Text("The two winner comparisons force the increment to decrease strictly from each successful point to its successor. The fixed tie break makes one of the two comparisons strict. Conversely, a strict increment difference admits a base score row with both prescribed winners. When every cycle is cut, the first forward exit time from the row set supplies a strictly decreasing increment."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("sharp-shared-score-bound"),
                DeclarationHandle.Create(Owner + "sharp_success_bound"), H("Sharp success count"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The largest number of successful rows is the number of tested moved points minus the number of nontrivial cycles supported entirely on those points.")),
                    Paragraph(Text("Every complete cycle must contain an unsuccessful row. Their disjoint supports give distinct omissions. Conversely, omit one representative from each complete cycle and apply simultaneous feasibility to the remaining rows."))),
                DescribeRole.Theorem))));
}
