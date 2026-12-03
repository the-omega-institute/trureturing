using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Conditioning;

internal sealed class SignedBlockProbesDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "What can every ternary probe reveal about signed clock groups?",
        H("Recovering relative orientations from probes"),
        Blocks(
            Paragraph(Text("A labelled clock belongs to one of three groups and has orientation +1 or −1. Group zero is distinguished. A probe assigns each clock a coefficient −1, 0 or 1. Multiply each coefficient by its clock orientation. If the resulting values vary on any group, the response is zero. Otherwise the response is −1 when some clock in group zero has nonzero coefficient and +1 when none does.")),
            Describe.Lean(DescribeId.Create("signed-block-probes"),
                DeclarationHandle.Create("D5/S3/Observer/Conditioning/SignedBlockProbes.signed_partition_recovery"),
                H("Three intrinsic pieces of the partition are identifiable"),
                StatementSource.FromAuthor(Disp(Seq(
                    F.Id("R"), Open, F.Id("P"), Close, Sp, Eq, Sp, F.Id("R"), Open, F.Id("Q"), Close,
                    Sp, Iff, Sp, F.Id("D"), Open, F.Id("P"), Comma, Sp, F.Id("Q"), Close))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("For any finite number of labelled clocks, write R(P) for the function of all ternary probes on partition P. The condition D(P,Q) says that each clock pair belongs to the same group in P exactly when it does in Q, that relative orientations agree within each such pair, and that membership in the distinguished group is identical. Empty groups are allowed.")),
                    Paragraph(Text("At a clock i construct a probe supported on its entire group, with coefficients equal to their orientations. It is coherent and has nonzero response. If another partition has the same responses, it cannot put an active and an inactive coefficient in one group. Applying the argument in both directions recovers the relation of belonging to the same group. On each recovered group the same probe compares the two orientations at any pair of clocks. Its response sign decides whether that group is distinguished.")),
                    Paragraph(Text("Conversely, an orientation flip applied to a whole group preserves every equality of oriented probe coefficients within it. Labelling the two ordinary groups in the opposite order also preserves the distinctions a probe can read. These symmetries account for every equality of the response functions. For continuous phase measurements an analytic argument is required to obtain the discrete responses from those measurements."))),
                DescribeRole.Theorem))));
}
