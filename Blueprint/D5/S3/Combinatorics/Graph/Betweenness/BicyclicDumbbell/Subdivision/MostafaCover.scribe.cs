using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Subdivision;

internal sealed class MostafaCoverDocument : IScribeDocumentDefinition
{
    private const string Dir = "D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/";
    private static readonly LibraryNoteRef Paper = LibraryNoteRef.Create("D5/L/GraphMetrics/mostafa2026cyclomatic");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The remaining strict inequality for graphs with leaves of orders ten through sixteen reduces to a finite enumeration of subdivision codes.",
        H("Finite subdivision reduction for small bicyclic graphs"),
        Blocks(
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create(Dir + "Subdivision/MostafaSubdivision.subdivision_collection"),
                H("Subdivision into trails"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Paper),
                Blocks(
                    Paragraph(Text("Nonregular vertices are endpoints of trails whose internal vertices have degree two. The trails partition the edge set, retaining endpoint incidences and lengths."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("result-2"),
                DeclarationHandle.Create(Dir + "Subdivision/MostafaFiniteReduction.counterexample_yields_candidate"),
                H("Small-order counterexample reduction"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Paper),
                Blocks(
                    Paragraph(Text("A counterexample to the small-order strict count inequality yields a finite subdivision code representing an isomorphic graph. The exceptional degree profile bounds the core order by six."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("result-3"),
                DeclarationHandle.Create(Dir + "Subdivision/MostafaCover.candidate_has_cover"),
                H("Finite enumeration covers candidates"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Paper),
                Blocks(
                    Paragraph(Text("Endpoint relabeling and slot sorting preserve the subdivision graph up to isomorphism. The degree and length constraints place every candidate in the enumerated cover after recoding."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("result-4"),
                DeclarationHandle.Create(Dir + "Subdivision/MostafaCover.strict_small_leaves_of_cover"),
                H("Transfer from the finite check"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Paper),
                Blocks(
                    Paragraph(Text("If the Boolean cover check equals true, the certified strict count inequality transports along graph isomorphisms to every connected bicyclic graph with a leaf and order between ten and sixteen inclusive."))),
                DescribeRole.Theorem))));
}
