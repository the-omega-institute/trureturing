using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Huang;

internal sealed class Q9WeightedRatioCycleDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9WeightedRatioCycle.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Weighted vacant Huang rows impose exact coordinate-word constraints on permutation cycles.",
        H("Weighted ratio cycles in the nine-cube"),
        Blocks(
            Entry("permutation-ratio-product", "permuted_ratio_product", "Cancellation around a permutation",
                "Multiplying the amplitude equations indexed by a finite set cancels the nonzero amplitudes because the successor is a permutation. The products of the two weight lists must agree."),
            Entry("universal-coordinate-count", "universal_product_coordinate_count", "Coordinate counts from universal products",
                "If two coordinate-weight products are equal for every positive weighting, evaluating a weighting that differs from one on a single coordinate identifies its multiplicity."),
            Entry("vacant-two-contact-ratio", "two_contact_ratio", "Exact weighted vacant-row ratio",
                "A signed Huang row with only two possibly nonzero contacts has zero sum exactly in the direction needed here. The flip coefficients have absolute value one, so weighted absolute amplitudes agree."),
            Entry("weighted-vacant-cycle", "weighted_absent_cycle_product", "Weight product around vacant rows",
                "Apply the two-contact cancellation at each gap and multiply the resulting amplitude equations around the given permutation. All occupied amplitudes are nonzero."),
            Entry("universal-vacant-cycle", "universal_absent_cycle_coordinate_count", "Universal coordinate multiplicity obstruction",
                "If every positive weighting admits the prescribed nonzero amplitudes and vacant-row equalities, the two coordinate words must have the same multiplicity of each axis. This condition can reject a candidate using only the vacant rows and their occupied contacts, before solving the remaining eigenvector equations."),
            Paragraph(Text("In the centered order-90 reduction of Hong–Wu–Xia Problem 2, a connected signed cubic candidate with fifteen edges in each direction has a four-step vacant-row cycle with unequal coordinate words. The theorem gives the reusable weighted obstruction used to eliminate that candidate. The finite support classification and verification of its particular contacts are separate steps.")))));

    private static DocumentBlock.Describe Entry(string id, string declaration, string title, string explanation) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(explanation))), DescribeRole.Theorem);
}
