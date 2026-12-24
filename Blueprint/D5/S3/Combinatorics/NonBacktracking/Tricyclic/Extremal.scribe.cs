using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.NonBacktracking.Tricyclic;

internal sealed class ExtremalDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/NonBacktracking/Tricyclic/Extremal.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/lisunyang2026extremal");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Section 6 asks for the fixed-cyclomatic-number extremizers at every cyclomatic number greater than two. The following results settle the tricyclic subcase for finite connected simple graphs with minimum degree at least two. The metric is the uniform first-hit mean of equations (2.3)–(2.4), with zero self-hitting time. Cyclomatic numbers at least four remain open here.",
        H("Sharp tricyclic nonbacktracking Kemeny classification"),
        Blocks(
            Describe.Lean(DescribeId.Create("large-kemeny-maximum-formula"),
                DeclarationHandle.Create(Prefix + "largeKemenyMaximum_formula"), H("Large-order exact formula"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every natural n, write m=n+2. The algebraic formula is (55m²−99m−27−10ε)/(18m), with ε zero if 3 divides the natural truncated difference max(m−3,0) and one otherwise. For n≥10 this value is the sharp graph maximum."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("large-extremal"),
                DeclarationHandle.Create(Prefix + "large_extremal"), H("Three balanced cycles attached to a common hub"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For n≥10 the unique isomorphism class maximizing the metric consists of three vertex-disjoint cycles of lengths at least three summing to n−1 and differing by at most one. Each cycle is joined by one bridge to a new common hub."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("small-extremal"),
                DeclarationHandle.Create(Prefix + "small_extremal"), H("Six exact small-order maximizers"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("At orders 4, 5, 6, 7, 8 and 9 the maxima are respectively 133/12, 2741/210, 769/48, 302/15, 1151/50 and 611/22. The graphs in order are K₄. Two triangles sharing a vertex with an edge joining one nonshared vertex from each triangle. Two disjoint triangles with two edges from one vertex of the first to two vertices of the second. A triangle joined by a bridge to a degree-three vertex of a diamond. A four-cycle joined in the same way to a diamond. Three disjoint triangles with two bridges from the same vertex of one triangle to one vertex of each of the others."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("tricyclic-extremal"),
                DeclarationHandle.Create(Prefix + "tricyclic_extremal"), H("Sharp bound and all equality graphs"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The class is empty below order four. At each allowed order the sharp upper bound holds and equality is equivalent to isomorphism with the corresponding explicitly constructed graph."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("tricyclic-attainment"),
                DeclarationHandle.Create(Prefix + "tricyclic_attainment"), H("Attainment at every admissible order"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For each n≥4 there is an actual finite connected simple graph with n vertices, n+2 edges and minimum degree at least two attaining the bound."))), DescribeRole.Theorem))));
}
