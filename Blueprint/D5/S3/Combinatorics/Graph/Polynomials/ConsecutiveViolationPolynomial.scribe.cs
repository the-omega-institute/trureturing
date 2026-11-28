using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Polynomials;

internal sealed class ConsecutiveViolationPolynomialDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Paper = LibraryNoteRef.Create("D5/L/Combinatorics/bautistaramos2026linear");
    private const string Prefix = "D5/S3/Combinatorics/Graph/Polynomials/ConsecutiveViolationPolynomial.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For each positive natural K, one fixed arm parameter and reflected index give all K strict consecutive log-concavity violations in the specified rational polynomial for every sufficiently large path-copy parameter.",
        H("Arbitrarily long blocks in the reflected candidate polynomial"),
        Blocks(
            Paragraph(Text("The reflected polynomial specializes Theorem 4.11(ii) at k=2, n=1 in Bautista-Ramos, Guillén-Galván and Gómez-Salgado, Linear recurrences for non-log-concave independence polynomials of trees. Its first term counts sets omitting the root v, with full seven-vertex paths, and its second counts sets containing v, with two three-vertex paths left by each middle-vertex deletion. The determinant estimate extends the five consecutive violations in the final paragraph of Section 4.4 to every positive K by fixing the arm count and taking all sufficiently large copy counts. See arXiv:2603.14204v1, pp. 10 and 12, DOI 10.1007/s00373-026-03054-4.")),
            Paragraph(Text("The exact exponent interpolation gives the coefficient polynomial in m for each fixed index r. Its degree bound is r and its coefficient there is b_r=(10^r+2^l·6^r)/r!. At positive index r=n+1 the determinant has degree at most 2r and coefficient b_(r−1)b_(r+1)−b_r^2 at that degree. The exact calculation, with t=2^l(3/5)^r, factors this coefficient as 10^(2r)/(r!^2(r+1)) times the bracket 4rt/15−(1+t)^2. Positivity of the bracket implies that the determinant has this exact degree and positive leading coefficient. Polynomial growth at infinity and the finite conjunction over the K indices give simultaneous eventual positivity.")),
            Node("reflected", "reflectedPolynomial", "Candidate reflected polynomial", "For every natural l,m, the rational polynomial is ((1+X)^l+X(2+X)^l)(1+10X+15X²+7X³+X⁴)^m+(2+X)^l(1+6X+11X²+6X³+X⁴)^m.", DescribeRole.Definition, AssessedProvenance.FromLiterature(Paper)),
            Node("determinant", "determinantPolynomial", "Determinant in the copy parameter", "For every natural l,n, take the exponent polynomial of the coefficient at index n times that at n+2, minus the square of that at n+1, using the exact interpolation of both terms of reflectedPolynomial.", DescribeRole.Definition),
            Node("top", "determinant_top", "Exact coefficient at the determinant degree bound", "For every natural l,n and r=n+1, the coefficient of degree 2r in determinantPolynomial(l,n) is 10^(2r)/(r!²(r+1)) times (4rt/15−(1+t)²), where t=2^l(3/5)^r in the rational numbers.", DescribeRole.Theorem),
            Node("eventual", "eventually_consecutive_violations", "Simultaneous eventual strict violations", "For every positive natural K, there exists a positive natural j such that eventually for natural m tending to infinity, for every h in Fin K, the square of the coefficient of reflectedPolynomial(15·5^K,m) at j+h is strictly smaller than the product of its coefficients at j+h−1 and j+h+1.", DescribeRole.Theorem)),
        []));

    private static DocumentBlock Node(string id, string declaration, string title, string prose,
        DescribeRole role, AssessedProvenance? provenance = null) => Describe.Lean(
            DescribeId.Create("consecutive-violation-polynomial-" + id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), provenance ?? AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), role);
}
