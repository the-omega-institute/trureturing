using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.MatchedInvolution;

internal sealed class SixEdgeWitnessesDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/MatchedInvolution/SixEdgeWitnesses.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/andresrezan2026strictlymatched");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The twenty-two verified supports have distinct computed graph signatures. The signature is invariant under graph isomorphism, so the supports are pairwise nonisomorphic.",
        H("Distinct support witnesses"),
        Blocks(
            Describe.Lean(DescribeId.Create("matched-involution-sixedgewitnesses-sixedgewitness-nonisomorphic"),
                DeclarationHandle.Create(Prefix + "sixEdgeWitness_nonisomorphic"),
                H("Distinct support witnesses"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The twenty-two verified supports have distinct computed graph signatures. The signature is invariant under graph isomorphism, so the supports are pairwise nonisomorphic."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-sixedgewitnesses-originalcount-deficitsix-of-complete-witnesses"),
                DeclarationHandle.Create(Prefix + "originalCount_deficitSix_of_complete_witnesses"),
                H("Counting from an exhaustive support list"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Assume every graph of order at most twelve with no isolated vertices, exactly six edges and an involutive automorphism moving every unordered edge is isomorphic to a listed witness. The witnesses of order at most the smaller of n and twelve then correspond bijectively to the ordinary isomorphism classes of such graphs within that bound. The count at order twelve and sixty edges is twenty-two, and for every n at least four the deficit-six count equals sixCumulative n."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-sixedgewitnesses-sixedgewitness"),
                DeclarationHandle.Create(Prefix + "sixEdgeWitness"),
                H("Six edge witness"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("An index from zero to twenty-one chooses a nonisolated six-edge complement with an edge-moving involution."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("matched-involution-sixedgewitnesses-sixedgecensuscomplete"),
                DeclarationHandle.Create(Prefix + "SixEdgeCensusComplete"),
                H("Six edge census complete"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Every six-edge support of order at most twelve admitting an edge-moving involution is isomorphic to a listed witness."))), DescribeRole.Definition)),
        []));
}
