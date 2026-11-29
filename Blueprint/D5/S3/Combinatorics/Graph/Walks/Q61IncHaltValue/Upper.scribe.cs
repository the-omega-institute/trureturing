using StrataLint.Engine;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Walks.Q61IncHaltValue;

internal sealed class Q61IncHaltValueUpperDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/Walks/Q61IncHaltValue/Upper";
    private const string Digest =
        "Finite-horizon upper bound for the increment-halt value and the first zero-loss return.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        Digest,
        H("Physical upper bounds for the increment–halt game"),
        Blocks(
            Paragraph(Text("The first mark contributes at most one reward to the upper estimate. Later marked "
                    + "pieces use the short-return loss certificate or the length bound. Unmarked tails "
                    + "cannot increase the unrewarded mean.")),
            Describe.Lean(
                DescribeId.Create("value-piecewise"),
                DeclarationHandle.Create(Module + ".value_piecewise"),
                H("Three affine rates give the piecewise value"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Adjacent winning periods tie at the proved intersections. Nonpositive rewards give "
                    + "zero."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("horizon-upper"),
                DeclarationHandle.Create(Module + ".horizon_upper"),
                H("Every legal walk satisfies the finite-horizon upper bound"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The bound is the horizon times the candidate value plus the nonnegative initial mark "
                    + "allowance. It is uniform in Alice's initial and final vertices."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("shortest-zero-loss-return"),
                DeclarationHandle.Create(Module + ".shortest_zero_loss_return"),
                H("Nineteen edges are necessary and sufficient"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The return begins and ends at P with one final mark. A verified period attains zero "
                    + "and the loss checker excludes all shorter returns."))),
                DescribeRole.Theorem))));
}
