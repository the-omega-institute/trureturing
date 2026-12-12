using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.CutComplex;

internal sealed class ChandrakarHexFiveDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/CutComplex/ChandrakarHexFive";
    private const string Graph = "D5/S3/Combinatorics/Graph/CutComplex/ChandrakarHex";
    private const string Shelling = "D5/S3/Combinatorics/Graph/CutComplex/FiveCutShelling";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/TriangleFreeGraphs/chandrakar2025hexagonalgridcuts");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Shellability of the five-cut complexes of Chandrakar's labelled hexagonal grids.",
        H("Five-cut shellability of Chandrakar’s labelled hexagonal grids"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("hex-grid-five-cut-shelling"),
                DeclarationHandle.Create(Module + ".hasCutShelling_five"),
                H("Question 5.1 at k = 5 for every m,n ≥ 1"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For all positive integers m,n, the five-cut complex of "),
                        Ref(Graph + ".hex"), Text(" is shellable under the paper's void convention. "
                        + "Its facets are complements of the disconnected induced five-sets.")),
                    Paragraph(Text("The edge ranges bound the degree by three and exclude a "
                        + "rectangle across the two halves of the labels. Every edge crosses these "
                        + "halves, so each closed walk has even length. This excludes a five-cycle "
                        + "and gives the remaining hypothesis of "),
                        Ref(Shelling + ".hasCutShelling_five_of_maxDegree_le_three"), Text("."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("chandrakar-2025-question-5-1-k5"),
                    ResolutionKind.Proved)))));
}
