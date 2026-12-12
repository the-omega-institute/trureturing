using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.CutComplex;

internal sealed class ChandrakarHexDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/CutComplex/ChandrakarHex";
    private const string CutShelling = "D5/S3/Combinatorics/Graph/CutComplex/CutShelling";
    private const string FourCutShelling = "D5/S3/Combinatorics/Graph/CutComplex/FourCutShelling";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/TriangleFreeGraphs/chandrakar2025hexagonalgridcuts");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Shellability of the four-cut complexes of Chandrakar's labelled hexagonal grids.",
        H("Four-cut shellability of Chandrakar’s labelled hexagonal grids"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("hex-grid-vertices"),
                DeclarationHandle.Create(Module + ".Vertex"),
                H("One-based vertex labels"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("For m,n ≥ 1 there are 2m + 2n + 2mn vertices. The paper labels "
                    + "them from 1 through 2m + 2n + 2mn. The Lean vertex type uses Fin of that size "
                    + "and the label of v is v.val + 1."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("hex-grid-adjacency"),
                DeclarationHandle.Create(Module + ".hex"),
                H("The four undirected edge families of Definition 2.1"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text("Write q = n + mn and h = m + q. All intervals below include both "
                        + "endpoints. In each family i is the smaller label.")),
                    Paragraph(Text("E₁ contains {i, i + h} for i ∈ [1,m] ∪ [q + 1,h].")),
                    Paragraph(Text("E₂ contains {i, i + q} for i ∈ [m + 1,h].")),
                    Paragraph(Text("E₃ contains {i, i + h + 1} for i ∈ [1,h − 1].")),
                    Paragraph(Text("E₄ contains {i, i + h + 2} for t(m + 1) ≤ i ≤ t(m + 1) + m − 1 "
                        + "and 1 ≤ t ≤ n − 1. This family is empty when n = 1.")),
                    Paragraph(Text("Adjacency accepts each edge in either direction and is decidable."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("hex-grid-four-cut-shelling"),
                DeclarationHandle.Create(Module + ".hasCutShelling_four"),
                H("Question 5.1 at k = 4 for every m,n ≥ 1"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For every pair of positive integers m,n, the four-cut complex of the "
                        + "paper-labelled H₁×ₘ×ₙ is shellable. Its facets are the complements of disconnected "
                        + "induced four-sets, with the void convention of "),
                        Ref(CutShelling + ".HasCutShelling"), Text(".")),
                    Paragraph(Text("The edge ranges bound each degree by three. All edges run between "
                        + "the two halves of the labels, and the ranges exclude a rectangle of four "
                        + "edges between two labels in each half. These facts give both hypotheses of "),
                        Ref(FourCutShelling + ".hasCutShelling_four_of_maxDegree_le_three"), Text("."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("chandrakar-2025-question-5-1-k4"),
                    ResolutionKind.Proved)))));
}
