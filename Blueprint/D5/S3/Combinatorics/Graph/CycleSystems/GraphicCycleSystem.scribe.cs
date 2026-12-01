using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.CycleSystems;

internal sealed class CorryCycleSystemsGraphicCycleSystemDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/CycleSystems/GraphicCycleSystem.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/corry2025cycle");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Graphic circuits are edge sets of closed walks satisfying Mathlib's IsCycle predicate.",
        H("Cycle systems on finite simple graphs"),
        Blocks(
            Describe.Lean(DescribeId.Create("corry-circuit"), DeclarationHandle.Create(Prefix + "Circuit"),
                H("Graphic circuits"), StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("Each edge is an unordered pair of vertices. A circuit is the set of edges of a simple closed cycle in the graph."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("corry-unique-union"), DeclarationHandle.Create(Prefix + "UniqueUnion"),
                H("Unique union"), StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("An edge belongs to the unique union of a finite family exactly when it belongs to exactly one member."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("corry-cycle-system"), DeclarationHandle.Create(Prefix + "IsCycleSystem"),
                H("Cycle systems"), StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The family is an unordered finite set of edge sets. Each member is a union of circuits, and the family has size equal to the number of edges plus the number of connected components minus the number of vertices. For every nonempty subfamily its unique union contains a circuit. These are Definitions 3.1 and 3.3 applied to the graphic matroid."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("corry-count"), DeclarationHandle.Create(Prefix + "cycleSystemCount"),
                H("Number of cycle systems"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Count the families on the fixed vertex set. The same family with its members listed in a different order counts once. Distinct edge-set families related by a graph automorphism remain distinct."))), DescribeRole.Definition)),
        []));
}
