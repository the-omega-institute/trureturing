using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.MatchedInvolution;

internal sealed class WeightedComponentsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/MatchedInvolution/WeightedComponents.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/andresrezan2026strictlymatched");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Connected-component multiplicities preserve edge and vertex weights and encode the parity condition for edge-moving involutions.",
        H("Weighted components"),
        Blocks(
            Describe.Lean(DescribeId.Create("matched-involution-weightedcomponents-componentmultiplicity-eq"),
                DeclarationHandle.Create(Prefix + "componentMultiplicity_eq"),
                H("Component multiplicity eq"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Counting occurrences of the component's quotient type recovers its ordinary component multiplicity."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-weightedcomponents-multiplicities-iso"),
                DeclarationHandle.Create(Prefix + "multiplicities_iso"),
                H("Multiplicities iso"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Isomorphic supported graphs have identical multiplicity functions on connected types."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-weightedcomponents-allowed-iff-hasedgefree"),
                DeclarationHandle.Create(Prefix + "allowed_iff_hasEdgeFree"),
                H("Allowed iff has edge free"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For a supported graph with the given edge bound, each type without a local edge-moving involution must occur an even number of times, and this condition suffices for an edge-moving involution."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-weightedcomponents-assemble-support"),
                DeclarationHandle.Create(Prefix + "assemble_support"),
                H("Assemble support"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The dependent disjoint union of the prescribed connected types has no isolated vertices."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-weightedcomponents-assemble-vertices"),
                DeclarationHandle.Create(Prefix + "assemble_vertices"),
                H("Assemble vertices"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The number of vertices of the assembled graph is the weighted sum of component orders."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-weightedcomponents-assemble-edges"),
                DeclarationHandle.Create(Prefix + "assemble_edges"),
                H("Assemble edges"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The number of edges of the assembled graph is the weighted sum of component edge counts."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-weightedcomponents-multiplicities-assemble"),
                DeclarationHandle.Create(Prefix + "multiplicities_assemble"),
                H("Multiplicities assemble"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Under the edge bound, decomposition of the assembled graph recovers the prescribed multiplicities."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-weightedcomponents-multiplicities"),
                DeclarationHandle.Create(Prefix + "multiplicities"),
                H("Multiplicities"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For each connected isomorphism type, count the components of that type."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("matched-involution-weightedcomponents-allowed"),
                DeclarationHandle.Create(Prefix + "Allowed"),
                H("Allowed"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Each type without a local witness has even multiplicity."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("matched-involution-weightedcomponents-vertexweight"),
                DeclarationHandle.Create(Prefix + "vertexWeight"),
                H("Vertex weight"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The sum of each type's vertex order times its multiplicity."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("matched-involution-weightedcomponents-edgeweight"),
                DeclarationHandle.Create(Prefix + "edgeWeight"),
                H("Edge weight"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The sum of each type's edge count times its multiplicity."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("matched-involution-weightedcomponents-assemble"),
                DeclarationHandle.Create(Prefix + "assemble"),
                H("Assemble"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The dependent disjoint union with the prescribed number of copies of each connected representative."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("matched-involution-weightedcomponents-assemblemultiplicitiesiso"),
                DeclarationHandle.Create(Prefix + "assembleMultiplicitiesIso"),
                H("Assemble multiplicities iso"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The original supported graph is isomorphic to the disjoint union specified by its multiplicities."))), DescribeRole.Definition)),
        []));
}
