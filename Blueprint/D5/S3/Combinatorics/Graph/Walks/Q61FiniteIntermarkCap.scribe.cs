using StrataLint.Engine;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Walks;

internal sealed class Q61FiniteIntermarkCapDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/Walks/Q61FiniteIntermarkCap";
    private const string Digest = "Same-length capped replacements and exact physical payoff optimization.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module, Digest, "evidence-not-specified-by-formal-manifest",
            Anchor.ParseCanonical("mathlib/module/Mathlib.Data.Set.Finite.List")),
        H("A finite cap on physical intermark lengths"),
        Blocks(
            Paragraph(Text("Each mark adds the same reward e to every entry. Assume the unperturbed row differences M_f(i,j) − M_f(i,k) are at most B for all edges and indices, "
                + "and the unperturbed update never increases the three-score mean for any raw input. A positive return consists of a legal P-to-P word of length p "
                + "with exactly one mark at its end and rewarded free-Bob payoff at least g > 0. It also supplies an unmarked one-edge loop at P whose r-fold repetition "
                + "from zero gives every score at least −B₀ for each natural r < p.")),
            Describe.Lean(
                DescribeId.Create("same-length-replacement-dominates"),
                DeclarationHandle.Create(Module + ".replacement_dominates"),
                H("A sufficiently long one-mark piece admits a uniform same-length replacement"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Let k be the least natural number with kg ≥ e + 2B + B₀. For every legal P-to-P piece of length n ≥ pk whose only mark is its last edge, "
                    + "replace it by n mod p copies of the preparation loop followed by ⌊n/p⌋ copies of the positive return. From every input with pairwise score differences "
                    + "at most B, the rewarded replacement dominates the old scores coordinatewise. The old scores are at most the least input score plus e + 2B. "
                    + "The new scores are at least the least input score minus B₀ plus ⌊n/p⌋g."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("capped-walk-with-physical-endpoints"),
                DeclarationHandle.Create(Module + ".exists_capped_walk"),
                H("One capped walk dominates for every initial score and fixed Bob start"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Assume e > 0 and every mark lands at P. For every legal walk there is a legal replacement of the same length and with the same two Alice endpoints. "
                    + "It preserves the prefix through the first mark and the suffix after the last mark. Each piece between consecutive marks, including its closing mark, "
                    + "now has length at most D = max(2p − 1, pk − 1). Every replacement score is at least the corresponding original score for all real initial vectors, "
                    + "and the same walk dominates the product row for every fixed Bob start. An unmarked walk can be kept verbatim."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("same-attained-horizon-maximum"),
                DeclarationHandle.Create(Module + ".exists_common_horizon_maximum"),
                H("The cap preserves the attained maximum at every nonempty horizon"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("With these hypotheses and a finite edge type, impose any predicate on Alice's pair of endpoints. For every physical horizon with a nonempty set of allowed words, "
                    + "every real initial Bob vector and every monotone real terminal objective, the full set of words and its capped subset attain the same maximum. "
                    + "For free Bob endpoints, start from zero and take the least final score. Alice's endpoints are both free when every pair is allowed."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("value-from-capped-physical-rates"),
                DeclarationHandle.Create(Module + ".value_eq_cappedRate"),
                H("The value limit is the least upper bound of capped physical word rates"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Use the same cap hypotheses. Suppose the free-endpoint physical maximum exists at each horizon and the maxima divided by their physical horizons converge to V. "
                        + "If b is a least upper bound of the rewarded free-Bob payoffs divided by length over nonempty legal P-to-P concatenations of capped pieces, then V = b.")),
                    Paragraph(Text("The positive return gives a positive rate. The full-horizon payoff is bounded by b times its length plus e + 4B/3, using a constant allowance for the first mark and the unmarked suffix. "
                        + "For the reverse bound, repeating any eligible P-to-P word gives legal walks with payoff at least the number of repetitions times the payoff of one copy."))),
                DescribeRole.Theorem))));
}
