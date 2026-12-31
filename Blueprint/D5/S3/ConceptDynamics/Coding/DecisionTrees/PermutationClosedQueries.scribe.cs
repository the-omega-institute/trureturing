using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ConceptDynamics.Coding.DecisionTrees;

internal sealed class PermutationClosedQueriesDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Under coordinate permutation closure, a fixed set of the budgeted size recovers a target whenever some deterministic adaptive point-query protocol does.",
        H("Target recovery under coordinate permutations"),
        Blocks(
            Describe.Lean(DescribeId.Create("permutation-closed-queries-adaptive-fixed"),
                DeclarationHandle.Create("D5/S3/ConceptDynamics/Coding/DecisionTrees/PermutationClosedQueries.adaptive_iff_fixed"),
                H("Fixed and adaptive recovery"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The coordinates form a finite set. State, answer, and target types are arbitrary. For each state and coordinate permutation there must be a state with the permuted readout and the same target.")),
                    Paragraph(Text("A deterministic point-query protocol recovers the target with budget k if each actual transcript has length at most k and states with equal transcripts have equal targets. Such a protocol exists exactly when the readout on any fixed set of min(k, number of coordinates) coordinates determines the target.")),
                    Paragraph(Text("Two states that agree on the fixed set can be permuted together along a common protocol path. The permutation sends each already visited coordinate into the agreement set. At a fresh coordinate an unused agreement position can be assigned without changing earlier answers. A repeat uses its previous assignment and still counts as a query. A realizing state at each prefix makes the budget bound applicable.")),
                    Paragraph(Text("When the fixed set contains every coordinate, equal reads give equal transcripts directly. In the other direction, reading the chosen set once gives a fixed protocol with the required budget. Early stops and empty coordinate sets are included.")),
                    Paragraph(Text("Without closure, the first bit of a three-bit state can specify which of the other two bits is the target. Two adaptive queries recover it by reading the selector and then the selected data bit. The fixed pair consisting of the selector and the first data bit can miss the target."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/ConceptDynamics/Experiment/PassiveAdaptiveTranscriptUpperBound"))
        ]));
}
