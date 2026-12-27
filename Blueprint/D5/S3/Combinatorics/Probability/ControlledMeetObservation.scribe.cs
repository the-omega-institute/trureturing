using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Probability;
internal sealed class ControlledMeetObservationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Actual finite controlled meet observations",
        H("Finite meet filters and identifiable channel pushforwards"), Blocks(
            Describe.Lean(DescribeId.Create("actual-meet-filter-power"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/ControlledMeetObservation.actual_meet_filter_power"),
                H("Actual iid upper-filter power"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Represent each finite semilattice atom by its principal ideal. The existing full iid coupon intersection mass gives the exact power of each upper-filter probability for arbitrary channel maps and real weights."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-rooted-observation"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/ControlledMeetObservation.actual_rooted_observation"),
                H("Common-anchor observation equals rooted-channel observation"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Idempotent meet with an initial principal ideal turns every further draw into the rooted channel. The equality is for the actual complete coupon intersection law at positive horizon."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-observation-eq-iff-push"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/ControlledMeetObservation.actual_observation_eq_iff_push"),
                H("Full observation identifies precisely the channel pushforward"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Regroup actual iid atom sums by principal ideal and use the existing positive-horizon intersection identifiability theorem. Two nonnegative hidden laws have equal full observations precisely when their channel pushforwards agree."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-anchored-observation-eq-iff"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/ControlledMeetObservation.actual_anchored_observation_eq_iff"),
                H("Common-anchor observation identifies rooted pushforwards"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For each anchor and each positive number of draws, exact full common-anchor observation equality is equivalent to equality of the actual rooted meet pushforward laws."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-controlled-observation-eq-iff"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/ControlledMeetObservation.actual_controlled_observation_eq_iff"),
                H("Controlled observation equality is stacked channel equality"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The equality test holds simultaneously for arbitrary channels with dependent finite semilattice output types, without requiring injective channel maps. The native equality mechanism is the input to separately written rank, adaptive testing and sample-complexity arguments, which are not claimed kernel-native here."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-controlled-anchored-eq-iff"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/ControlledMeetObservation.actual_controlled_anchored_eq_iff"),
                H("Controlled common-anchor observations equal stacked rooted probability laws"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A common hidden anchor induces a possibly different actual meet anchor in each channel. Equality of all such positive-horizon preanchored observations is exactly the collection of separate channel rooted pushforward equality constraints."))),
                DescribeRole.Theorem))));
}
