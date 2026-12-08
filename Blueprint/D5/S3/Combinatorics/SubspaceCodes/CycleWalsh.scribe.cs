using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SubspaceCodes;
internal sealed class CycleWalshDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An integer absolute readout detects the cubic Eulerian endpoint, and local Fisher ports encode even incidence.",
        H("Cycle-space Walsh readout"),
        Blocks(
            Describe.Lean(DescribeId.Create("cubic-cycle-matching-endpoint"),
                DeclarationHandle.Create("D5/S3/Combinatorics/SubspaceCodes/CycleWalsh.cubicEndpoint_iff_oneFactor"),
                H("Identify cubic Eulerian endpoint complements"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("In a cubic bipartite graph with equally many vertices on both sides, an even-incidence edge set reaches twice the side size exactly when its complement has degree one on both sides. The proof uses degree budgets for every fiber and treats edge sets without assuming existence of a matching."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cubic-cycle-one-readout"),
                DeclarationHandle.Create("D5/S3/Combinatorics/SubspaceCodes/CycleWalsh.cubicOneReadout"),
                H("Count cubic matching complements in a single readout"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For any supplied enumeration of even-incidence edge sets the cubic endpoint is separated by at least two integer units from all other levels. The affine offset one above the endpoint makes the absolute moment equal the signed first moment plus twice the endpoint count. This theorem does not assert an evaluation complexity class or construct the Bell operator."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cubic-fisher-port-matching"),
                DeclarationHandle.Create("D5/S3/Combinatorics/SubspaceCodes/CycleWalsh.portPair_unique"),
                H("Match the uncovered ports of a Fisher triangle uniquely"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(
                    LibraryNoteRef.Create("D5/L/SpinModels/fisher1966dimer")),
                Blocks(Paragraph(Text("Section 3, page 1779, Figure 5 gives the degree-three case. A polygon bond leaves the corresponding external dimer bond unoccupied, so zero uncovered ports select the empty internal matching and two select the edge joining them. The declaration establishes this local completion rule."))),
                DescribeRole.Theorem))));
}
