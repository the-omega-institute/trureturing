using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell;

internal sealed class FinalCoreDocument : IScribeDocumentDefinition
{
    private const string Dir = "D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/";
    private static readonly LibraryNoteRef Paper = LibraryNoteRef.Create("D5/L/GraphMetrics/mostafa2026cyclomatic");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Strict score inequalities on four finite key lists imply the sharp gamma theorem at every admissible order.",
        H("Finite score obligations for the bicyclic gamma bound"),
        Blocks(
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create(Dir + "FinalCore.coverCheck_of_four_scores"),
                H("Sufficiency of the representative scores"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Paper),
                Blocks(
                    Paragraph(Text("Every candidate is isomorphic to a graph in the finite cover. Cuts and triangle guards resolve the skipped cases, and the core orders at most two are checked directly. For core orders three and five, the explicit orbit lists give representatives. The three-core head representative already satisfies the check. For core orders four and six, the packed endpoint coverage gives the representatives. The proof checks the permutations between the exported lists and the packed coverage lists. Strict scores for the connected decodings of these four residual lists therefore imply that the finite cover check equals true."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("result-2"),
                DeclarationHandle.Create(Dir + "FinalCore.mostafa_problem_3_of_four_scores"),
                H("Sharp bound from the four score hypotheses"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Paper),
                Blocks(
                    Paragraph(Text("Assume the strict pair-count inequalities on the connected decodings of the three-core orbit tail, the four-core ordered list, the five-core orbit list and the six-core ordered list. At every order at least ten the canonical triangle dumbbell attains the stated bound, every connected bicyclic graph has gamma at least that bound with positive denominator, and equality holds exactly up to isomorphism. Graphs with a leaf satisfy strict inequality."))),
                DescribeRole.Theorem))));
}
