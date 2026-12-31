using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ConceptDynamics.Coding.DecisionTrees;

internal sealed class OrderedPairCutsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Fixed prefix queries must include every internal cut, and deterministic adaptive prefix queries have an exact capacity for identifying a pair of ordered positions.",
        H("Finding two positions by prefix counts"),
        Blocks(
            Describe.Lean(DescribeId.Create("ordered-pair-cuts-fixed"),
                DeclarationHandle.Create("D5/S3/ConceptDynamics/Coding/DecisionTrees/OrderedPairCuts.fixed_iff"),
                H("Fixed cuts"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Two positions are selected from a linearly ordered set, with repetition allowed. A cut reports the number of selected positions strictly below it. A fixed set of cuts determines the unordered pair precisely when it includes every internal cut.")),
                    Paragraph(Text("If one internal cut is omitted, the repeated pair immediately to its left and the repeated pair immediately to its right agree on all the retained cuts. The internal counts, together with the known zero and full counts at the endpoints, locate the smaller position at the first increase and the larger position where the count reaches two."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("ordered-pair-cuts-adaptive"),
                DeclarationHandle.Create("D5/S3/ConceptDynamics/Coding/DecisionTrees/OrderedPairCuts.adaptive_iff"),
                H("Exact adaptive capacity"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("A deterministic adaptive protocol identifies every unordered pair within d queries on each actual path exactly when the positive number of positions is at most the capacity for d. The capacity is one at zero. At budget 2k+1 it is 2 raised to k+1, and at budget 2k+2 it is three times 2 raised to k.")),
                    Paragraph(Text("A count of zero or two leaves both positions in one interval. A count of one leaves one position in each of two separated intervals. Every further cut can split at most one of those intervals. The exact cost of the split state is the sum of the two ceiling base-two logarithms, even when a protocol interleaves the searches.")),
                    Paragraph(Text("The two same-interval branches and the split-state cost constrain both sides of the first cut. Comparing these constraints by budget parity gives the capacity. An internal split of the stated sizes realizes it, and each branch recursively builds a protocol. Cuts with a fixed answer, repeated questions, and early stopping are covered by the actual-transcript formulation."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/ConceptDynamics/Experiment/PassiveAdaptiveTranscriptUpperBound"))
        ]));
}
