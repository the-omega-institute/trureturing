using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.NonBacktracking.Tricyclic;

internal sealed class CoreSupportDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/NonBacktracking/Tricyclic/CoreSupport.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/lisunyang2026extremal");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The listed cores provide checked endpoint, incidence and hub relabeling data. The rational row transition is cast to real entries. Exact checks supply stochasticity and strictly decreasing distance witnesses for positive paths.",
        H("Endpoint and transition certificates on the listed cores"),
        Blocks(
            Describe.Lean(DescribeId.Create("ends-bounds"),
                DeclarationHandle.Create(Prefix + "ends_bounds"), H("Endpoint bounds and order"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Each row has canonically ordered endpoints in its branch range, as needed for the branch coordinates of subdivisions."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("endpoints-size-bounds"),
                DeclarationHandle.Create(Prefix + "endpoints_size_bounds"), H("Core edge count bounds"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Every listed core has three through six edges, giving the sizes and nonemptiness needed for subdivision counts, connectivity and the expanded-chain metric."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("branch-min-degree"),
                DeclarationHandle.Create(Prefix + "branch_min_degree"), H("Branch incidence bound"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Every branch has at least three outgoing darts. The subdivision uses this bound at branch vertices."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("branch-tail-exists"),
                DeclarationHandle.Create(Prefix + "branch_tail_exists"), H("A dart at every branch"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Positive incidence gives a dart tail at every branch, used to connect realized vertices and recover all original branch coordinates."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("hub-rotation-endpoints"),
                DeclarationHandle.Create(Prefix + "hub_rotation_endpoints"), H("Hub rotation transports endpoints"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The cyclic permutation of the three hub arms carries both endpoints of every strand with the indicated orientation flip, as required by the subdivision isomorphism."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("reverse-spec"),
                DeclarationHandle.Create(Prefix + "reverse_spec"), H("Reversal properties"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Reversal is involutive, has no fixed dart, preserves the edge, and exchanges the head and tail."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("transition-real-stochastic"),
                DeclarationHandle.Create(Prefix + "transitionReal_stochastic"), H("Row and column sums"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Every real core transition is doubly stochastic."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("transition-real-reaches"),
                DeclarationHandle.Create(Prefix + "transitionReal_reaches"), H("Positive reachability"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Every pair of core darts is connected by a positive-transition path, proved by descent in a checked distance table."))), DescribeRole.Theorem))));
}
