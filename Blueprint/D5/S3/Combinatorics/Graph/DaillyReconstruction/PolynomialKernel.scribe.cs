using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.DaillyReconstruction;

internal sealed class PolynomialKernelDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/DaillyReconstruction/PolynomialKernel.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The zero branch-incidence sum forces all coordinates to vanish when the third weight on the "
            + "four-vertex arm lies between −1 and 1.",
        H("The Integer Incidence Kernel for Arm Lengths 1, 4, and 20m+7"),
        Blocks(
            Paragraph(Text("The arm contribution uses the rooted incidence formula with a common factor X removed. "
                + "Clearing the square of 1−X gives an equation involving the long-arm polynomial and its "
                + "reflection. With N=20m+8, eliminating the reflection shows that the resulting short-arm "
                + "polynomial equals X times the long-arm polynomial times (1+X)(1−X^4)(1−X^5).")),
            Node("short-weights", "Five short-arm weights", "ShortArms",
                "The integer a is on the length-one arm. The integers b, c, d, and e are the weights on the "
                + "length-four arm in increasing distance from the center.", DescribeRole.Definition),
            Node("geom", "Integer geometric polynomial", "geom",
                "For n natural, geom(n) sums X^k over 0 ≤ k < n in the integer polynomial ring.", DescribeRole.Definition),
            Node("branch-incidence", "Weighted branch incidence", "branchIncidence",
                "For v on Fin(L) and an integer polynomial P for the other arms, the term at i is v(i) times "
                + "the sum of geom(i.val+1)geom(L−i.val) and X^(i.val+1)geom(L−i.val)P. The branch contribution "
                + "sums these terms.", DescribeRole.Definition),
            Node("incidence-sum", "Three branch contributions", "incidenceSum",
                "For lengths 1, 4, and L, the respective other-arm factors are geom(5)geom(L+1), "
                + "geom(2)geom(L+1), and geom(2)geom(5). The center weight has already been removed.", DescribeRole.Definition),
            Node("incidence-kernel", "Vanishing of all arm weights", "incidence_coordinates_zero",
                "For every tuple s of five integer weights, natural m, and integer weights v on Fin(20m+7), "
                + "assume incidenceSum(s,v)=0 and −1 ≤ s.d ≤ 1. Then s.a, s.b, s.c, s.d, s.e and every v(i) are "
                + "zero. Remainders modulo X²+1, 1+X+X²+X³+X⁴ and (X+1)² force the short weights to be "
                + "(−e,−e,2e,−2e,e). The bound on d and integrality force e=0. The elimination identity and the "
                + "nonzero polynomial factor then force the long-arm polynomial and its individual coordinates to "
                + "vanish.", DescribeRole.Theorem)),
        []));

    private static DocumentBlock Node(string id, string title, string declaration, string prose,
        DescribeRole role) => Describe.Lean(DescribeId.Create(id),
            DeclarationHandle.Create(Owner + declaration), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(prose))), role);
}
