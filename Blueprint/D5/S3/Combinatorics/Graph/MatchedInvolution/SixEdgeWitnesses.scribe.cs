using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.MatchedInvolution;

internal sealed class SixEdgeWitnessesDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/MatchedInvolution/SixEdgeWitnesses.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/andresrezan2026strictlymatched");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The twenty-two verified supports are pairwise nonisomorphic.",
        H("Distinct support witnesses"),
        Blocks(
            Describe.Lean(DescribeId.Create("matched-involution-sixedgewitnesses-sixedgewitness-nonisomorphic"),
                DeclarationHandle.Create(Prefix + "sixEdgeWitness_nonisomorphic"),
                H("Distinct support witnesses"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The twenty-two verified supports are pairwise nonisomorphic."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-sixedgewitnesses-originalcount-deficitsix-of-complete-witnesses"),
                DeclarationHandle.Create(Prefix + "originalCount_deficitSix_of_complete_witnesses"),
                H("Counting from an exhaustive support list"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("When the witnesses exhaust the supports, counting those of order at most n gives the number of original isomorphism classes."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-sixedgewitnesses-sixedgewitness"),
                DeclarationHandle.Create(Prefix + "sixEdgeWitness"),
                H("Six edge witness"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("An index from zero to twenty-one chooses a nonisolated six-edge complement with an edge-moving involution."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("matched-involution-sixedgewitnesses-sixedgewitness-top-order"),
                DeclarationHandle.Create(Prefix + "sixEdgeWitness_top_order"),
                H("Six edge witness top order"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The final witness has twelve vertices."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-sixedgewitnesses-originalcount-deficitsix-lt-plateau"),
                DeclarationHandle.Create(Prefix + "originalCount_deficitSix_lt_plateau"),
                H("Original count deficit six lt plateau"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The witness of order twelve implies a strict increase from every admissible smaller order to twelve."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-sixedgewitnesses-originalcount-twelve-sixty-ge-22"),
                DeclarationHandle.Create(Prefix + "originalCount_twelve_sixty_ge_22"),
                H("Original count twelve sixty ge 22"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The distinct witnesses give a lower bound of 22 at twelve vertices and sixty edges."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-sixedgewitnesses-sixedgecensuscomplete"),
                DeclarationHandle.Create(Prefix + "SixEdgeCensusComplete"),
                H("Six edge census complete"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Every six-edge support of order at most twelve admitting an edge-moving involution is isomorphic to a listed witness."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("matched-involution-sixedgewitnesses-sixcumulative-le-originalcount-deficitsix"),
                DeclarationHandle.Create(Prefix + "sixCumulative_le_originalCount_deficitSix"),
                H("Six cumulative le original count deficit six"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("At every admissible order the available witnesses give the cumulative lower bound."))), DescribeRole.Theorem)),
        []));
}
