using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.BoundaryPolynomial;

internal sealed class K2FactorDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Combinatorics/Graph/BoundaryPolynomial/K2Factor.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/GraphInvariants/carballosamasipreyes2027boundary");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The boundary polynomial of the complete graph on two vertices detects its connected components "
            + "in any finite simple graph. The highest dividing power is the number of those components.",
        H("The two-vertex factor of the boundary polynomial"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("boundary-polynomial-k2-component"),
                DeclarationHandle.Create(Gid + "factor_dvd_boundaryPolynomial_iff_exists_K2_component"),
                H("The complete graph on two vertices detects its components"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "For a finite simple graph G, sum one monomial over each vertex subset S. "
                        + "The exponent of x counts the vertices outside S adjacent to S, and the exponent "
                        + "of y is the size of S. The resulting polynomial B_G lies in ℤ[x][y]. The four "
                        + "subsets of the complete graph K₂ give B_K₂ = 1 + 2xy + y². The theorem says "
                        + "B_K₂ divides B_G exactly when some connected component of G is isomorphic to K₂.")),
                    Paragraph(Text(
                        "This gives K₂ as a witness for the reported existential formulation of journal "
                        + "Problem 4.3. Carballosa, Masip and Reyes already recover the number m₂ of K₂ "
                        + "components as B₀,₂ minus the number of unordered pairs drawn from B₀,₁ "
                        + "isolated vertices, in preprint Theorem 2.2(vii). The factor criterion uses "
                        + "divisibility of the full bivariate polynomial."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("boundary-polynomial-k2-exact-powers"),
                DeclarationHandle.Create(Gid + "factor_pow_dvd_extendCoeffs_boundaryPolynomial_iff"),
                H("Exact dividing powers in characteristic zero"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Let R be a characteristic-zero commutative ring with identity, and extend "
                        + "the integer coefficients of B_G to R. For every finite simple graph G "
                        + "and every natural number r, the r-th power of 1 + 2xy + y² divides the "
                        + "extended polynomial in R[x][y] exactly when r is at most m₂(G). This "
                        + "includes r = 0 and the empty graph, for which B_G = 1 and m₂(G) = 0.")),
                    Paragraph(Text(
                        "In a connected graph on n vertices, the empty and full subsets give "
                        + "B_G(0,y) = 1 + yⁿ. Divisibility by the two-vertex factor forces "
                        + "n ≡ 2 modulo 4. At y = 1 both the polynomial and its y-derivative have "
                        + "even coefficients under the divisibility assumption. When n > 2, "
                        + "relative complementation outside a fixed one- or two-element deletion "
                        + "pairs the admissible subsets. Counting the same incidences by subsets "
                        + "then shows that the x coefficient in the derivative plus the x² "
                        + "coefficient in the polynomial is congruent to the number of vertex "
                        + "pairs modulo 2. That number is odd for n ≡ 2 modulo 4.")),
                    Paragraph(Text(
                        "The two-vertex factor is prime over the integers. The component product "
                        + "therefore adds one to its exponent for each K₂ component. Monic division "
                        + "in y and injectivity of the coefficient map from ℤ transport the exact "
                        + "power criterion to R. In characteristic two, two isolated vertices give "
                        + "B_G = 1 + y², which equals the image of the factor despite m₂(G) = 0."))),
                DescribeRole.Theorem))));
}
