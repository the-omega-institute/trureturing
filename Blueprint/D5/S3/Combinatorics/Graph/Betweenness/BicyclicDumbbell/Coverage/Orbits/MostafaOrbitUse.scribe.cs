using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Orbits;

internal sealed class MostafaOrbitUseDocument : IScribeDocumentDefinition
{
    private const string Dir = "D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/";
    private static readonly LibraryNoteRef Paper = LibraryNoteRef.Create("D5/L/GraphMetrics/mostafa2026cyclomatic");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Relabeling core vertices and reordering and reversing slots give graph isomorphisms and preserve the candidate score comparison.",
        H("Orbit representatives for subdivision codes"),
        Blocks(
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create(Dir + "Coverage/Orbits/MostafaOrbitExact.survivor_has_orbitCover"),
                H("Orbit coverage"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Paper),
                Blocks(
                    Paragraph(Text("Every surviving subdivision code has a representative in the orbit cover. Packed slot values encode the endpoints and subdivision length, and their range is sufficient for the specified core and vertex orders."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("result-2"),
                DeclarationHandle.Create(Dir + "Coverage/Orbits/MostafaOrbitUse.orbitCover3_explicit"),
                H("Three-core orbit list"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Paper),
                Blocks(
                    Paragraph(Text("The three-core orbit cover is obtained by decoding its explicit ordered list of packed keys."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("result-3"),
                DeclarationHandle.Create(Dir + "Coverage/Orbits/MostafaOrbitUse.orbitCover5_explicit"),
                H("Five-core orbit list"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Paper),
                Blocks(
                    Paragraph(Text("The five-core orbit cover is obtained by decoding its explicit ordered list of packed keys."))),
                DescribeRole.Theorem))));
}
