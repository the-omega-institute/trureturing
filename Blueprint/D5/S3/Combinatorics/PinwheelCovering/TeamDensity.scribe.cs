using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.PinwheelCovering;

internal sealed class TeamDensityDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/PinwheelCovering/TeamDensity.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "One- and Two-Period Covering.",
        H("One- and Two-Period Covering"),
        Blocks(
            Describe.Lean(DescribeId.Create("cover-team"), DeclarationHandle.Create(Prefix + "cover_team"),
                H("Residue Cycling"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A nonempty team covers the integer timeline when its common period is at most its size. The slot residue modulo the team size selects the agent."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cover-of-selection"), DeclarationHandle.Create(Prefix + "cover_of_selection"),
                H("Relabeling a Schedule"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("An injective map of agents transports a schedule when every image agent has period at most the period of its original agent. Agents outside the image need never be assigned."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("density-sum-team"), DeclarationHandle.Create(Prefix + "density_sum_team"),
                H("Adding a Constant-Period Team"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Prepending x agents of period a adds x/a to the density."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("exists-minimum-team"), DeclarationHandle.Create(Prefix + "exists_minimum_team"),
                H("Splitting off the Smallest Team"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A finite family with positive periods and positive density splits into a nonempty smallest-period team and a remaining family with strictly larger periods. The relabeling preserves periods, the distinct period count drops by one, and density is additive."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cover-two-teams"), DeclarationHandle.Create(Prefix + "cover_two_teams"),
                H("Density One for Two Teams"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Two labeled teams with positive periods cover all slots when their total density is at least one. This includes empty teams and equal periods. A saturated team gives a residue schedule. Otherwise a balanced fold makes the other team large enough to cycle."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cover-by-two-folds"), DeclarationHandle.Create(Prefix + "cover_by_two_folds"),
                H("Lifting Two Balanced Folds"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For two nonempty leading teams, either team can cover its calendar if saturated. When neither is saturated in its own calendar, a schedule for the twice-folded tail lifts through the second and then the first fold."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cover-of-two-periods"), DeclarationHandle.Create(Prefix + "cover_of_two_periods"),
                H("Density One for Two Distinct Periods"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Any finite family of positive periods taking at most two values covers all integer slots when its density is at least one."))),
                DescribeRole.Theorem))));
}
