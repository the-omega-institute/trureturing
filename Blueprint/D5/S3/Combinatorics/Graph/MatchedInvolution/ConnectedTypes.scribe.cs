using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.MatchedInvolution;

internal sealed class ConnectedTypesDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/MatchedInvolution/ConnectedTypes.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/andresrezan2026strictlymatched");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Ordinary connected nonisolated graph types with bounded edge count admit canonical quotient representatives and invariant edge and vertex weights.",
        H("Connected types"),
        Blocks(
            Describe.Lean(DescribeId.Create("matched-involution-connectedtypes-vertices-out"),
                DeclarationHandle.Create(Prefix + "vertices_out"),
                H("Vertices out"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The number of vertices of the quotient type equals the order of its chosen representative."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-connectedtypes-edges-out"),
                DeclarationHandle.Create(Prefix + "edges_out"),
                H("Edges out"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The edge count of the representative agrees with the quotient type's edge count."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-connectedtypes-localwitness-out"),
                DeclarationHandle.Create(Prefix + "localWitness_out"),
                H("Local witness out"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("An edge-moving involution exists for the quotient type exactly when its representative has one."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-connectedtypes-edges-pos"),
                DeclarationHandle.Create(Prefix + "edges_pos"),
                H("Edges pos"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Every connected nonisolated type has at least one edge."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-connectedtypes-edges-le"),
                DeclarationHandle.Create(Prefix + "edges_le"),
                H("Edges le"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The edge count of a type is bounded by the defining parameter."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-connectedtypes-ofgraph-eq-iff"),
                DeclarationHandle.Create(Prefix + "ofGraph_eq_iff"),
                H("Of graph eq iff"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The types of two connected, supported finite graphs with the required edge bounds are equal exactly when the graphs are isomorphic."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-connectedtypes-ofgraph-eq-of-iso-representative"),
                DeclarationHandle.Create(Prefix + "ofGraph_eq_of_iso_representative"),
                H("Of graph eq of iso representative"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A graph is assigned the given type when it is isomorphic to that type's representative."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-connectedtypes-connectedgraphs"),
                DeclarationHandle.Create(Prefix + "ConnectedGraphs"),
                H("Connected graphs"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Connected graphs on finite carriers with positive edge count bounded by the given deficit and full support."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("matched-involution-connectedtypes-connectedtypes"),
                DeclarationHandle.Create(Prefix + "ConnectedTypes"),
                H("Connected types"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The quotient of connected graph representatives by ordinary graph isomorphism."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("matched-involution-connectedtypes-ofgraph"),
                DeclarationHandle.Create(Prefix + "ofGraph"),
                H("Of graph"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The connected type of a finite connected supported graph satisfying the edge bound."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("matched-involution-connectedtypes-isorepresentative"),
                DeclarationHandle.Create(Prefix + "isoRepresentative"),
                H("Iso representative"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("An isomorphism from the input graph to the chosen representative of its type."))), DescribeRole.Definition)),
        []));
}
