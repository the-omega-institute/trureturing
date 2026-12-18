using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Coloring;

internal sealed class CycleChromaticPolynomialDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Coloring/CycleChromaticPolynomial.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The ordinary chromatic polynomial of an edge-glued cycle assembly is x(x−1) times the product of the normalized attachment factors.",
        H("Edge-glued cycles at the clique threshold"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("chromaticpolynomial-cycle"),
                DeclarationHandle.Create(Prefix + "chromaticPolynomial_cycle"),
                H("The chromatic polynomial of a cycle"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/TriangleFreeGraphs/zhangdong2026welsh")),
                Blocks(Paragraph(Text("Fix distinct colors at the endpoints of a path of a steps. The count of extensions satisfies q₀=0 and qₐ₊₁=(x−1)ᵃ−qₐ because adding the final color excludes precisely the paths already ending in it. Choosing the two distinct colors contributes x(x−1)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("edgecycleassembly"),
                DeclarationHandle.Create(Prefix + "EdgeCycleAssembly"),
                H("Cycles attached along edges"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/TriangleFreeGraphs/zhangdong2026welsh")),
                Blocks(Paragraph(Text("Start with one edge. Each step identifies a labelled edge of the existing graph with a labelled edge of an incoming cycle of length at least four, keeping all other vertices of the incoming cycle fresh. The corresponding list entry is that cycle's length minus one."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("edge-glued-cycle-classification"),
                DeclarationHandle.Create(Prefix + "edge_glued_cycle_classification"),
                H("Exact classification for the ordinary chromatic polynomial"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/TriangleFreeGraphs/zhangdong2026welsh")),
                Blocks(Paragraph(Text("The clique number is two. The midpoint inequality at every real center at least the clique number holds exactly when the number of odd-length attachment pieces is odd or all pieces are squares and there are at most two. The clique gluing identity yields the polynomial product by canceling the initial-edge factor at each step."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("even-cycle-chromatic-obstruction"),
                DeclarationHandle.Create(Prefix + "even_cycle_chromatic_obstruction"),
                H("A uniform obstruction for long even cycles"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/TriangleFreeGraphs/zhangdong2026welsh")),
                Blocks(Paragraph(Text("The ordinary chromatic polynomial of every even cycle of length at least six has negative midpoint deficit at the same real argument x=9/4."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("edge-glued-cycle-boundaries"),
                DeclarationHandle.Create(Prefix + "edge_glued_cycle_boundaries"),
                H("Endpoint, equality, and failure for the graph"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/TriangleFreeGraphs/zhangdong2026welsh")),
                Blocks(Paragraph(Text("For real centers at least two, an odd number of odd pieces gives equality only at two. For zero, one, or two attachments, all of them squares, the deficit is strictly positive at every real center at least two. A positive even number of odd pieces fails immediately to the right of two. In the all-even case outside the square exception the deficit is negative at 9/4. At two itself the deficit equals four when there are no odd pieces and zero otherwise."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cycle-clique-assembly"),
                DeclarationHandle.Create(Prefix + "CycleCliqueAssembly"),
                H("Mixed clique and cycle assemblies"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/TriangleFreeGraphs/zhangdong2026welsh")),
                Blocks(Paragraph(Text("Start at a vertex. Attach a complete graph along a nonempty proper clique, or a cycle of length at least four along a vertex or an edge."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("mixed-cycle-clique-chromatic-midpoint"),
                DeclarationHandle.Create(Prefix + "mixed_cycle_clique_chromatic_midpoint"),
                H("Strictness at the clique threshold and at least three"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/TriangleFreeGraphs/zhangdong2026welsh")),
                Blocks(Paragraph(Text("Every mixed assembly has positive midpoint deficit at each real center at least three and at least its clique number. The clique gluing identity gives the normalized cycle factors and a consecutive block of linear factors for each complete piece."))),
                DescribeRole.Theorem)), []));
}
