using StrataLint.Engine;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Walks;

internal sealed class Q61IncHaltExactValueDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/Walks/Q61IncHaltExactValue";
    private const string Digest =
        "Unconditional literal increment-halt value with legal offline Bob endpoints.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        Digest,
        H("Exact physical value of the increment–halt game"),
        Blocks(
            Paragraph(Text("Alice chooses a legal walk and Bob minimizes the total reward over his legal offline "
                    + "walks. The proof uses a bounded entry path, repetitions of a winning period, and "
                    + "tight padding to arbitrary horizon. The concrete replay discharges the upper bound. "
                    + "https://arxiv.org/html/2603.21449v1#S6.Thmlemma1 https://github.com/the-omega- "
                    + "institute/trureturing-source-theories/pull/63")),
            Describe.Lean(
                DescribeId.Create("offline-bob-minimum"),
                DeclarationHandle.Create(Module + ".offline_bob_minimum"),
                H("Bob's offline minimum is attained"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For each legal Alice walk, the min-plus payoff equals the minimum attained by a "
                    + "legal Bob walk with free endpoints."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("breakpoint-periods"),
                DeclarationHandle.Create(Module + ".breakpoint_periods"),
                H("Adjacent winning periods tie at the thresholds"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The periods of nineteen and nine edges tie at the first threshold. The periods of "
                    + "nine and two edges tie at the second."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("exact-horizons"),
                DeclarationHandle.Create(Module + ".exact_horizons"),
                H("Every finite horizon has an attained maximum"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every real reward and nonempty set of allowed Alice starts, the maximum exists "
                    + "at each horizon. Dividing by the horizon gives the piecewise limit identified in the "
                    + "upper module."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("exact-free-value"),
                DeclarationHandle.Create(Module + ".exact_free_value"),
                H("Exact value with free endpoints"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Both of Alice's endpoints are free, and scores use the original three Bob states and "
                    + "physical reward units."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("exact-fixed-start-value"),
                DeclarationHandle.Create(Module + ".exact_fixed_start_value"),
                H("Exact value from every prescribed Alice start"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The same value limit holds from every phase with Alice's final phase free."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("shortest-return"),
                DeclarationHandle.Create(Module + ".shortest_return"),
                H("The first marked zero-loss return has length nineteen"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A nineteen-edge return ends with all scores zero from zero scores. Every return from "
                    + "P with one final mark and nonnegative ending mean takes at least nineteen edges."))),
                DescribeRole.Theorem))));
}
