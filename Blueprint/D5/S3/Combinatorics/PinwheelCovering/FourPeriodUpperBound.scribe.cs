using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.PinwheelCovering;

internal sealed class FourPeriodUpperBoundDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/PinwheelCovering/FourPeriodUpperBound.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The Four-Period Upper Bound.",
        H("The Four-Period Upper Bound"),
        Blocks(
            Describe.Lean(DescribeId.Create("four-period-threshold"), DeclarationHandle.Create(Prefix + "four_period_threshold"),
                H("Density 139/120 for Four Distinct Periods"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Every finite family of positive integer periods with at most four distinct values and density at least 139/120 covers every integer slot. The three-period theorem covers families with at most three values. For four distinct periods, grouping agents by increasing period lets one apply the large-second-period bound at 15 and the large-third-period bound at 35.")),
                    Paragraph(Text("In the remaining range, a team that fills its folded calendar finishes the schedule. For unsaturated prefixes, the first two ceiling errors give an affine bound on the argument of the third ceiling. After clearing denominators, the bound at the first tail period certifies every larger one. The remaining affine cases use a uniform cutoff at 33 and check the folded period directly for every original fourth period from c+1 through 32, where c is the third original period.")),
                    Paragraph(Text("The prefix with periods 2, 3 and 5 and one agent each folds the last period d to the ceiling of d/8. The prefix with periods 3, 5 and 7 and multiplicities 1, 3 and 1 uses the word ABBABCBABBABR with one residual slot per 13. Together with the unschedulable four-period family whose densities approach 139/120 from below, the upper bound gives the exact threshold."))),
                DescribeRole.Theorem))));
}
