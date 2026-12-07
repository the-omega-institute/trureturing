using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.Lattices;

internal sealed class B6CollinearClassificationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Arith/Lattices/B6CollinearClassification.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Convexity/sakunkoosakunkoopaquin2026collinear");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "With six boundary lattice points, only one or two interior lattice points force collinearity.",
        H("Lattice triangles with six boundary points"),
        Blocks(
            Describe.Lean(DescribeId.Create("b6-collinear-classification"),
                DeclarationHandle.Create(Prefix + "b6_collinear_iff_unconditional"),
                H("Forced collinearity"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("A positive integer k is B6-collinear if a nondegenerate lattice triangle "
                        + "with six boundary lattice points and k interior lattice points exists and every "
                        + "such triangle has collinear interior lattice points. This holds exactly for k = 1 "
                        + "or k = 2.")),
                    Paragraph(Text("The three integer vertices determine their convex hull in the real plane. "
                        + "Boundary and interior counts are cardinalities of the integer preimages of its "
                        + "frontier and its topological interior. The signed determinants along the three "
                        + "edges, divided by the oriented double area, are the barycentric coefficients. "
                        + "Strict positivity gives interior membership, and nonnegativity with at least "
                        + "one zero gives frontier membership. Vanishing determinants for every triple "
                        + "of interior points are equivalent to real affine collinearity.")),
                    Paragraph(Text("The triangles with vertices (0,0), (3,0), (2,2) and (0,0), (4,0), (3,2) "
                        + "realize one and two interior points, respectively. Any set of one or two points "
                        + "lies on a line. For each larger feasible count the witness families below "
                        + "supply three interior points of determinant one."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("sakunkoo-sakunkoo-paquin-2026-b6-collinear"), ResolutionKind.Proved)),
            Describe.Lean(DescribeId.Create("b6-feasible-interior-counts"),
                DeclarationHandle.Create(Prefix + "b6_interior_count_exists_iff_unconditional"),
                H("Feasible positive interior counts"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For a positive integer k, a lattice triangle with exactly six boundary "
                        + "points and k interior points exists exactly when k is even or is one modulo "
                        + "three. An infeasible count fails the existence clause in B6-collinearity.")),
                    Paragraph(Text("The positive gcd contents of the edges sum to six. Counting each "
                        + "edge with its initial endpoint included and its final endpoint excluded gives "
                        + "the sum. Two consecutive contents have product dividing the absolute determinant. "
                        + "The unordered triples (1,1,4), (1,2,3) and (2,2,2) therefore force divisibility "
                        + "by four or six. The triangular Pick identity gives absolute determinant "
                        + "2(k+2), yielding the stated residues.")),
                    Paragraph(Text("For even k at least four, put h = (k+2)/2 = 2^s m with m odd and use "
                        + "vertices (0,0), (4,0), (m+2,h). Both slanted edges are primitive. For k at "
                        + "least four and one modulo three, put h = (k+2)/3 and use (0,0), (3,0), "
                        + "(2,2h), with edge contents three, one and two. The determinant gives the "
                        + "required interior count for both families. At heights one and two, the strict "
                        + "side inequalities put two consecutive lattice points on the first row and "
                        + "a third on the second row, proving noncollinearity.")),
                    Paragraph(Text("The triangular Pick identity comes from counting a half-open fundamental "
                        + "parallelogram by horizontal rows after a unimodular change of coordinates. "
                        + "Central reflection pairs the two open triangles, and the remaining points "
                        + "give the boundary correction."))),
                DescribeRole.Theorem))));
}
