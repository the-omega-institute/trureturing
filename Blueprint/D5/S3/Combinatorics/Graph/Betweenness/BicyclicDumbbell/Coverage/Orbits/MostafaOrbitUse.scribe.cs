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
                DeclarationHandle.Create(Dir + "FinalCore.strict_residual3_of_scores"),
                H("Three-core residual score transfer"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Paper),
                Blocks(
                    Paragraph(Text("Strict scores on the connected decodings of the explicit three-core key tail imply strictness for every residual three-core candidate. The proof checks the list alignment and the distinguished head representative."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("result-3"),
                DeclarationHandle.Create(Dir + "FinalCore.strict_residual5_of_scores"),
                H("Five-core residual score transfer"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Paper),
                Blocks(
                    Paragraph(Text("Strict scores on the connected decodings of the explicit five-core key list imply strictness for every residual five-core candidate. The proof checks the list alignment and transports scores by graph isomorphism."))),
                DescribeRole.Theorem))));
}
