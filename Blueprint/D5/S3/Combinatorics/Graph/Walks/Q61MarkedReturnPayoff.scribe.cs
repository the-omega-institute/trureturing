using StrataLint.Engine;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Walks;

internal sealed class Q61MarkedReturnPayoffDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/Walks/Q61MarkedReturnPayoff";
    private const string Digest =
        "Exact marked-edge rewards and compact block bounds for offline min-plus payoffs.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module, Digest, "evidence-not-specified-by-formal-manifest",
            Anchor.ParseCanonical("mathlib/module/Mathlib.Analysis.SpecificLimits.Basic"),
            Anchor.ParseCanonical("mathlib/module/Mathlib.Data.List.Count")),
        H("Offline payoffs with a marked return reward"),
        Blocks(
            Paragraph(Text("Meyerovitch and Young's Question 6.1 asks about exact value computation and field membership for primitive offline games over ℚ(√2). "
                + "The exact payoff shift and the small-reward block bound below support a study of the value's response to rewarding all four guarded C → P return branches in a two-coordinate game. "
                + "The application uses an ordinary mathematical proof for the projective reset, the exclusion of two marked returns on a tight nonhalting walk, the existence of the value limit, and the differentiability reduction. "
                + "https://arxiv.org/html/2603.21449v1#S6.Thmlemma1")),
            Describe.Lean(
                DescribeId.Create("physical-marked-payoff-shift"),
                DeclarationHandle.Create(Module + ".matrixMinimum_reward"),
                H("The physical payoff gains one reward per marked occurrence"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Adding reward e to every entry of each marked edge matrix shifts all terminal scores by e times the number of marked occurrences, including repetitions. The normalized scores are unchanged. With zero initial scores and both Bob endpoints free, the payoff shifts by that same amount."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("compact-marked-block-slack"),
                DeclarationHandle.Create(Module + ".compact_marked_block_slack"),
                H("Blocks with two marks incur uniform positive slack"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Under the assignment caps on a finite graph, suppose every legal length-N walk with at least two marked occurrences fails tightness throughout the common projective box. Compactness gives a uniform positive unperturbed slack δ in total-score units. The least slack is attained whenever the loss set is nonempty."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("finite-marked-block-payoff-bound"),
                DeclarationHandle.Create(Module + ".compact_marked_block_payoff_bound"),
                H("Small rewards contribute at most one reward per complete block"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For positive N, a common within-row spread bound and the preceding slack hypotheses give a positive reward interval. For a length-T walk from s to t with m Bob states, the free-endpoint payoff is at most T times the base rate plus (H(s) − H(t))/m and e times (⌊T/N⌋ + T mod N)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("marked-value-limit-upper-bound"),
                DeclarationHandle.Create(Module + ".compact_marked_value_bound"),
                H("The value limit is at most the base rate plus e/N"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Under the finite-block hypotheses, maximize over legal Alice walks with free endpoints and divide by the horizon. The bounded potential and remainder terms vanish. Any existing limit is at most the base rate plus e/N for sufficiently small nonnegative e. At base rate zero this is the upper bound used in the ordinary nonhalting argument."))),
                DescribeRole.Theorem))));
}
