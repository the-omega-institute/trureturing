using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.MatchedInvolution;

internal sealed class TerminalChecksDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/MatchedInvolution/TerminalChecks.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/andresrezan2026strictlymatched");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Spanning, cut, and assignment checks certify connectivity, nonisomorphism, and absence of a local edge-moving involution.",
        H("Terminal checks"),
        Blocks(
            Describe.Lean(DescribeId.Create("matched-involution-terminalchecks-adjacent-iff"),
                DeclarationHandle.Create(Prefix + "adjacent_iff"),
                H("Adjacent iff"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The Boolean adjacency predicate agrees with adjacency in the graph represented by the labels."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-terminalchecks-reachfrom-sound"),
                DeclarationHandle.Create(Prefix + "reachFrom_sound"),
                H("Reach from sound"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Each vertex reached by the finite expansion from an initial list has a graph walk from the specified root if the initial list does."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-terminalchecks-connected-of-spanning"),
                DeclarationHandle.Create(Prefix + "connected_of_spanning"),
                H("Connected of spanning"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A checked spanning expansion proves connectivity of the represented graph."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-terminalchecks-disconnected-of-edge-cut"),
                DeclarationHandle.Create(Prefix + "disconnected_of_edge_cut"),
                H("Disconnected of edge cut"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A checked edge cut separating two vertices proves that the graph is disconnected."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-terminalchecks-assignment-of-injective"),
                DeclarationHandle.Create(Prefix + "assignment_of_injective"),
                H("Assignment of injective"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("An injective assignment satisfying the allowed pair conditions is accepted by the finite partial-assignment search."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-terminalchecks-isosearch-of-iso"),
                DeclarationHandle.Create(Prefix + "isoSearch_of_iso"),
                H("Iso search of iso"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Every actual graph isomorphism yields a successful assignment in the isomorphism search."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-terminalchecks-witnesssearch-of-hasedgefree"),
                DeclarationHandle.Create(Prefix + "witnessSearch_of_hasEdgeFree"),
                H("Witness search of has edge free"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Every edge-moving involution yields a successful assignment in the local-witness search."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-terminalchecks-localfast-false-of-search"),
                DeclarationHandle.Create(Prefix + "localFast_false_of_search"),
                H("Local fast false of search"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Failure of the complete local-witness search implies failure of the equivalent local-witness test."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-terminalchecks-usable-of-connected"),
                DeclarationHandle.Create(Prefix + "usable_of_connected"),
                H("Usable of connected"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Connectivity, the checked edge bound and a positive local-witness check imply usability under the stated nontrivial carrier assumption."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-terminalchecks-unusable-of-disconnected"),
                DeclarationHandle.Create(Prefix + "unusable_of_disconnected"),
                H("Unusable of disconnected"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A disconnected representative fails the usability test."))), DescribeRole.Theorem)),
        []));
}
