using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Coloring;

internal sealed class ZhangDongCycleFactorsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Coloring/ZhangDongCycleFactors.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The normalized cycle factors give a sharp real-threshold classification for the edge-glued polynomial model in Zhang and Dong's Problem 6.",
        H("Midpoint inequalities for cycle factors"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("cyclefactor"),
                DeclarationHandle.Create(Prefix + "cycleFactor"),
                H("Normalized cycle factor"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/TriangleFreeGraphs/zhangdong2026welsh")),
                Blocks(Paragraph(Text("An entry a denotes a piece of length a+1. The recurrence q₀=0 and qₐ₊₁=yᵃ−qₐ performs cancellation in the polynomial ring."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("cyclefactor-eval"),
                DeclarationHandle.Create(Prefix + "cycleFactor_eval"),
                H("Evaluation after cancellation"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/TriangleFreeGraphs/zhangdong2026welsh")),
                Blocks(Paragraph(Text("At y different from −1 the recurrence gives qₐ(y) = (yᵃ − (−1)ᵃ)/(y + 1). The polynomial itself evaluates at every real y."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cyclefactor-midpoint"),
                DeclarationHandle.Create(Prefix + "cycleFactor_midpoint"),
                H("Strictness for both cycle parities"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/TriangleFreeGraphs/zhangdong2026welsh")),
                Blocks(Paragraph(Text("For a≥3 and y≥2 the two shifted factors have product strictly below the square at the center. The square has an explicit quadratic deficit. The long even cycles use a Bernoulli lower bound for the power ratio, and the odd cycles use the arithmetic–geometric mean estimate for the inverse-power correction."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cyclefactor-long-even-obstruction"),
                DeclarationHandle.Create(Prefix + "cycleFactor_long_even_obstruction"),
                H("The common rational factor bound"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/TriangleFreeGraphs/zhangdong2026welsh")),
                Blocks(Paragraph(Text("For odd a≥5, the ratio of the shifted product to the center square exceeds 45/13 at y=5/4. This beats the ratio of 13/45 contributed by the initial edge."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("even-cycle-obstruction"),
                DeclarationHandle.Create(Prefix + "even_cycle_obstruction"),
                H("Even-cycle polynomial deficit"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/TriangleFreeGraphs/zhangdong2026welsh")),
                Blocks(Paragraph(Text("For odd a≥5 the polynomial x(x−1)qₐ(x−1) has negative midpoint deficit at x=9/4."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("edgecyclepolynomial"),
                DeclarationHandle.Create(Prefix + "edgeCyclePolynomial"),
                H("Edge-glued polynomial model"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/TriangleFreeGraphs/zhangdong2026welsh")),
                Blocks(Paragraph(Text("The base polynomial is x(x−1). Each list entry contributes the normalized factor at y=x−1."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("oddpiececount"),
                DeclarationHandle.Create(Prefix + "oddPieceCount"),
                H("Counting odd-length pieces"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/TriangleFreeGraphs/zhangdong2026welsh")),
                Blocks(Paragraph(Text("An even list entry represents an odd-length cycle. The count includes multiplicities."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("midpointdeficit"),
                DeclarationHandle.Create(Prefix + "midpointDeficit"),
                H("Midpoint deficit"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/TriangleFreeGraphs/zhangdong2026welsh")),
                Blocks(Paragraph(Text("The center square minus the product at the unit shifts is evaluated over the reals."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("edge-cycle-classification"),
                DeclarationHandle.Create(Prefix + "edge_cycle_classification"),
                H("Exact edge-glued polynomial classification"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/TriangleFreeGraphs/zhangdong2026welsh")),
                Blocks(Paragraph(Text("For every finite list with entries aᵢ≥3, the deficit is nonnegative for every real x≥2 exactly when the number of odd pieces is odd or the list consists of at most two squares. The empty list represents the initial edge."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("edge-cycle-boundaries"),
                DeclarationHandle.Create(Prefix + "edge_cycle_boundaries"),
                H("Equality and failure ranges"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/TriangleFreeGraphs/zhangdong2026welsh")),
                Blocks(Paragraph(Text("At x=2 the deficit is zero when there is an odd piece and four otherwise. For odd r the deficit vanishes only at two, and for the square exception it is always positive. Positive even r gives failure in a right neighborhood of two. With r=0 outside the square exception it fails at 9/4."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mixed-cycle-clique-midpoint"),
                DeclarationHandle.Create(Prefix + "mixed_cycle_clique_midpoint"),
                H("Mixed cycle and clique factors"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/TriangleFreeGraphs/zhangdong2026welsh")),
                Blocks(Paragraph(Text("The polynomial starts with x and multiplies by a factor x−j for each complete-piece offset, a factor qₐ(x−1) for each cycle, and a factor x−1 for each vertex attachment of a cycle. Its deficit is strict for every real x≥3 that also satisfies x≥j+1 for every listed offset."))),
                DescribeRole.Theorem)), []));
}
