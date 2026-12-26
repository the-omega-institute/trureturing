using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Probability;
internal sealed class CouponMissingTripleCounterexampleDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "CouponMissingTripleCounterexample", H("Simultaneous canonical domination fails for missing triples"), Blocks(
            Paragraph(Text("Zderzhikov and Shabanov, arXiv:2611.38970v1, Section 8, ask for simultaneous dominance at all draw counts in the seven-label missing-triple model. The failure convention is nonempty intersection of the independently drawn missing sets.")),
            Describe.Lean(DescribeId.Create("actual-eight-atom-law"), DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CouponMissingTripleCounterexample.actual_eight_atom_law"),
                H("A normalised eight-atom missing-triple law"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Two disjoint triples have mass 47/100 each, and their six spare-label replacements each have mass 1/100. Every atom has three labels and the weights form a probability law."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-failure-three"), DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CouponMissingTripleCounterexample.actual_failure_three"),
                H("Exact probability of still missing a label after three independent draws"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The recursive intersection law computes its exact failure probability 125081/500000. Same-group contributions total one quarter and mixed-group contributions require the shared spare label."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-failure-four-hundred"), DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CouponMissingTripleCounterexample.actual_failure_four_hundred"),
                H("Actual union bound at 400 draws"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("All seven single-label missing probabilities are at most 49/100. The positive iid intersection recursion yields the union bound 7 times (49/100) to the power 400 without enumerating length-400 words."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("no-simultaneous-canonical-domination"), DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CouponMissingTripleCounterexample.no_simultaneous_canonical_domination"),
                H("Every three-plus-four canonical parameter loses at an explicit horizon"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For any real isolated-triple mass q in [0,1], either at horizon three or at horizon 400 the eight-atom law has strictly smaller failure than the canonical law. The split at 197/400 gives exact inequalities; relabelling of the partition leaves failure unchanged."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("result"), DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CouponMissingTripleCounterexample.result"),
                H("Negative answer to simultaneous domination"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("No canonical parameter dominates this counterexample at all horizons. This resolves the published seven-label missing-triple question negatively; it does not resolve the different drawn-triple question or global fixed-horizon or expected-time optimisation. The extension to all b at least three with 2b+1 labels is a separate written proof."))), DescribeRole.Theorem))));
}
