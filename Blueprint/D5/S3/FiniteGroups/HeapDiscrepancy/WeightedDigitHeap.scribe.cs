using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.FiniteGroups.HeapDiscrepancy;

internal sealed class WeightedDigitHeapDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/FiniteGroups/HeapDiscrepancy/WeightedDigitHeap";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Which changes to binary digit weights preserve the outcome of every heap comparison?",
        H("Weighted digits and a switched high bit"),
        Blocks(
            Paragraph(Text("Write a lifted word as a low word u of width m and one high bit b. " +
                "Read low bit i with integer weight 2 to the power i times an arbitrary odd integer. " +
                "Add any fixed integer translation to the weighted sum, then append a contribution " +
                "of 2 to the power m times the bit obtained by applying the switch f(u) to b. " +
                "All comparisons take place modulo 2 to the power m+1.")),
            Describe.Lean(DescribeId.Create("weighted-heap-switched-comparison"),
                DeclarationHandle.Create(Module + ".switch_agrees_iff"),
                H("The same triples pass for every odd choice of digit multipliers"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Fix a Boolean switch f on the low words and three entire lifted words. " +
                    "Form their componentwise XOR heap. The two opposite-pair sums of their four readings " +
                    "are congruent precisely when they are congruent with the ordinary digit weights, " +
                    "zero translation and the same switch. At the least nonzero signed digit collision, " +
                    "the power of two dividing the discrepancy is determined by that position. " +
                    "If all lower comparisons survive, the remaining high-bit correction therefore " +
                    "has the same success predicate for both sets of weights."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("weighted-heap-switch-score"),
                DeclarationHandle.Create(Module + ".switchScore_eq"),
                H("Every switch keeps its score on every sample"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For any finite set of ordered triples, the weighted reading and " +
                    "the ordinary digits count the same number of agreements. Each triple keeps its " +
                    "own outcome, so the claim holds for a singleton, an empty sample and the whole " +
                    "word space. Taking the full table gives the equality of total scores switch by switch."))),
                DescribeRole.Theorem),
            Paragraph(Text("Oddness matters already with one low bit, no translation and no switch. " +
                "Take low inputs (1,0,1) and high bits all zero. The XOR output is zero. Ordinary " +
                "weights give opposite-pair sums 2 and 0, unequal modulo 4. Giving the low bit " +
                "weight 2 changes the sums to 4 and 0, which agree.")),
            Paragraph(Text("Transporting the switch scores to ordinary digits permits their comparison " +
                "within the classification of maximal compatible towers. " +
                "[Weighted construction and classification](https://github.com/the-omega-institute/trureturing-books/issues/1952#issuecomment-7251895469)"))),
        []));
}
