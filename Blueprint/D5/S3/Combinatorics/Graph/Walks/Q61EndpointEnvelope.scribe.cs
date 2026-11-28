using StrataLint.Engine;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Walks;

internal sealed class Q61EndpointEnvelopeDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/Walks/Q61EndpointEnvelope";
    private const string Digest =
        "Two-endpoint reconstruction and strict cutoffs for three-score min-plus walks.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module, Digest, "evidence-not-specified-by-formal-manifest"),
        H("Two-endpoint envelopes for marked returns"),
        Blocks(
            Paragraph(Text("Each original literal closing mark leaves Bob's three scores in the form "
                + "(min(v+y,v), v+y, v), where y is the difference of columns 1 and 2 and lies in [−2,2].")),
            Describe.Lean(
                DescribeId.Create("two-endpoint-reconstruction"),
                DeclarationHandle.Create(Module + ".endpointScores_eq_envelope"),
                H("Two actual endpoint vectors determine all three scores"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Fix v and a closed interval [L,U] for y. Each output column of a min-plus word "
                    + "has the form min(y+a,b) because the row-zero input min(v+y,v) contributes to both "
                    + "branches. If ℓⱼ and rⱼ are the actual scores at L and U, the score in column j is exactly "
                    + "min(y−L+ℓⱼ,rⱼ). "
                    + "This includes the empty word and singleton intervals. Appending an edge updates each "
                    + "endpoint vector by the original three-score min-plus map."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("pareto-pruning"),
                DeclarationHandle.Create(Module + ".pareto_prune"),
                H("A common legal suffix preserves dominance"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Compare two prefixes of equal length with the same start and current Alice phase. "
                    + "If the retained prefix is at least as large in all six endpoint scores, the reconstruction "
                    + "gives coordinatewise dominance at every marked-boundary input. Min-plus monotonicity preserves "
                    + "that order along any common legal suffix. The replacement preserves total length and "
                    + "cannot lower a terminal score or the gain in mean score."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("finite-kink-maximum"),
                DeclarationHandle.Create(Module + ".replayMaximum_physical"),
                H("A breakpoint attains the maximum gain"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("In replay units, scale scores by three and remove the common input offset. "
                    + "The input is (min(Y,0),Y,0) for Y = 3y in [−6,6]. The output sum minus (Y + min(Y,0)) "
                    + "is nine times the physical mean gain. It is affine between −6, 0, 6 and the three "
                    + "column kinks rⱼ−ℓⱼ−6, with endpoint readouts taken in replay units. The kinks lie "
                    + "in the interval because each output is nondecreasing with slope at most one. "
                    + "One of these candidates therefore attains the maximum over every physical input."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("strict-replay-cutoff"),
                DeclarationHandle.Create(Module + ".strict_cutoff_of_replay_bound"),
                H("A strict prefix cutoff holds through the closing mark"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A nonpositive diagonal sum on every unrewarded edge makes the mean "
                    + "nonincreasing along the suffix. If the prefix's maximum replay gain is strictly below a "
                    + "target, every completion through the closing mark stays strictly below it before reward. "
                    + "For the increment–halt instance, the shortest eligible final length m gives the cutoff "
                    + "−9ℓₘ, where ℓₘ is the target mean loss. The targets in gain units are nondecreasing "
                    + "with length, so the cutoff also applies to longer eligible completions. Equality is retained."))),
                DescribeRole.Theorem),
            Paragraph(Text("Section 18 of theory PR 63 uses these bounds for the exact value at every reward "
                + "in the original increment–halt primitive graph pair. The standalone enumeration table for "
                + "lengths 9 through 18 uses exact arithmetic replay and is outside this Lean module. "
                + "https://github.com/the-omega-institute/trureturing-source-theories/pull/63")))));
}
