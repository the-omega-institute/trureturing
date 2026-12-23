using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.MatchedInvolution;

internal sealed class ComponentAssemblyDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/MatchedInvolution/ComponentAssembly.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/andresrezan2026strictlymatched");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Disjoint unions of connected graphs have component indices and edge sets represented by dependent sums.",
        H("Component assembly"),
        Blocks(
            Describe.Lean(DescribeId.Create("matched-involution-componentassembly-family-reachable-index"),
                DeclarationHandle.Create(Prefix + "family_reachable_index"),
                H("Family reachable index"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Any walk between vertices of the dependent disjoint union stays in a single summand."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-componentassembly-familycomponentequiv"),
                DeclarationHandle.Create(Prefix + "familyComponentEquiv"),
                H("Family component equiv"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The components of a disjoint union of connected graphs are indexed by the summands."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("matched-involution-componentassembly-familycomponentiso"),
                DeclarationHandle.Create(Prefix + "familyComponentIso"),
                H("Family component iso"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A connected component of the union is isomorphic to its summand."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("matched-involution-componentassembly-familyiso"),
                DeclarationHandle.Create(Prefix + "familyIso"),
                H("Family iso"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A bijection of summand indices together with isomorphisms of summands induces a graph isomorphism of disjoint unions."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("matched-involution-componentassembly-familyedgeequiv"),
                DeclarationHandle.Create(Prefix + "familyEdgeEquiv"),
                H("Family edge equiv"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The edge set of the disjoint union is equivalent to the dependent sum of the summand edge sets."))), DescribeRole.Definition)),
        []));
}
