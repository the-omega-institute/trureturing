using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Polynomials;

internal sealed class TothmereszActivitySeriesDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Polynomials/TothmereszActivitySeries.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/RibbonEmbeddings/tothmeresz2026hypergraphtutte");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Nearest activity interval partitions of the same constant-total family give equal integer polynomials.",
        H("Activity polynomials from nearest lattice partitions"),
        Blocks(
            Paragraph(Text("Tóthmérész's journal Theorem 15 compares activity polynomials through "
                + "a Crapo partition. Theorem 32 and Corollary 33 apply that comparison to emerald "
                + "embedding activities. Here the series comparison takes two nearest activity "
                + "partitions of the same finite family as inputs. For the violet current-edge "
                + "order in Conjecture 55 (arXiv v2 Conjecture 5.2), the required geometric input is "
                + "the partition determined by the violet Jaeger tours.")),
            DescribeResult("activity-coordinate-sum", "tsum_coordinate", "The one-coordinate series",
                "A positive displacement contributes a power of u and a negative displacement "
                + "contributes a power of v indexed by its magnitude. The center contributes one. "
                + "If the increasing side is active, add u times the inverse of 1 − u. "
                + "If the decreasing side is active, add v times the inverse of 1 − v. "
                + "These sums use extended nonnegative real arithmetic."),
            DescribeResult("activity-product-sum", "tsum_pi_product", "Summing a product of coordinate weights",
                "For finitely many coordinates, the extended nonnegative real sum over tuples "
                + "of the product of the coordinate weights equals the product of the separate sums."),
            DescribeResult("activity-directional-distances", "directionalDistances_eq", "Distances to tied centers",
                "The sum of the increasing and decreasing distances is the Manhattan distance. "
                + "Their difference is the coordinate total of the lattice point minus the total "
                + "of the center. If two centers have equal totals and are at the same Manhattan "
                + "distance from the point, the increasing distances and the decreasing distances agree."),
            DescribeResult("activity-lattice-sum", "lattice_tsum", "The series of an activity partition",
                "Take a finite family H of integer vectors on a finite coordinate set. Each activity "
                + "box permits decreases on internally active coordinates and increases on externally "
                + "active coordinates, with zero displacement always allowed. Suppose each lattice point "
                + "lies in exactly one box and choose its center. The sum over the lattice of u raised "
                + "to the increasing distance times v raised to the decreasing distance equals the sum "
                + "over H of the products of the one-coordinate series. Translating each box by its "
                + "center identifies its lattice points with independent allowed displacements."),
            DescribeResult("activity-polynomial-equality", "polynomial_eq", "Equality of the integer activity polynomials",
                "Let both box families partition the integer lattice and let each assigned center "
                + "minimize Manhattan distance among the members of the same finite family H. "
                + "Assume all members of H have the same coordinate total. The two choices of "
                + "center at each point then give equal directional distances, so the lattice sums agree. "
                + "The polynomial sums the products of the factors 1, X, Y, and X + Y − 1 over H, "
                + "using X for internal activity and Y for external activity. For u and v in [0, 1), "
                + "its real evaluation at X = 1/(1 − v) and Y = 1/(1 − u) equals the factor sum. "
                + "Every X and Y greater than one is attained by this substitution. Equality on that "
                + "product of infinite sets gives equality of the real polynomials, and the injective "
                + "coefficient map from the integers to the reals gives equality over the integers."))));

    private static DocumentBlock DescribeResult(string id, string declaration, string title, string prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
