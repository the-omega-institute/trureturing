using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Chordal.Reconstruction;

internal sealed class CubicAndQuarticSchattenExactSeparationDocument : IScribeDocumentDefinition
{
    private const string Root = "D5/S3/Combinatorics/Graph/Chordal/Reconstruction/";
    private const string Main = "CubicAndQuarticSchattenExactSeparation";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Sharp powered Jung bounds for real cubic and five-site quartic coordinate spaces. "
        + "One family of four symmetric integer matrices separates the real and complex Schatten "
        + "four-site bounds at both exponents four and six.",
        H("Exact cubic and quartic Jung bounds and the two Schatten separations"),
        Blocks(
            Paragraph(Text("All centers are ambient and lists may repeat sites. "
                + "The proofs formalize the finite-dimensional statements in C433, Section 3 and Appendix B. "
                + "The real costs are powers of coordinate norms. The Schatten costs use ordinary unnormalized trace.")),
            Result("cubic-upper", "real_l3_upper", "The real cubic bound for every list size",
                "Minimize the maximum cubed cost and choose probability weights supported on the maximal sites. "
                + "Coordinatewise stationarity cancels the signed terms in the scalar cubic inequality. "
                + "If F is the powered radius and P is the sum of squared weights, the weighted unordered pair "
                + "cost lies between (1 + 2P)F and (1 − P)D/2 for the powered diameter D. "
                + "Cauchy–Schwarz gives P ≥ 1/k and yields the coefficient (k − 1)/(2(k + 2))."),
            Result("cubic-attainment", "real_l3_attainment", "The ordered-pair cloud attains the cubic bound",
                "On each ordered pair of distinct labels, place +1 at its first site and −1 at its second site. "
                + "Each site uses 2(k − 1) coordinates. A pair differs by magnitude two in two coordinates "
                + "and magnitude one in 4(k − 2), giving powered diameter 4(k + 2). "
                + "Pairing the opposite entries bounds the uniform cost at every center by its value at zero."),
            Result("quartic-upper", "real_l4_five_point_upper", "The five-site real quartic upper bound",
                "Use the shared quartic side estimate at λ = 107/200. A radius power above 2D/11 forces "
                + "P < 1/5 + (5/4)(7/40)², and Cauchy–Schwarz on the other four weights gives μᵢ > 1/40. "
                + "Cube balance and positivity of the coordinate coefficients give a second-moment term "
                + "of at least 2F/5. The weighted pair cost is then at least 11F/5 and at most 2D/5."),
            Result("quartic-attainment", "real_l4_five_point_attainment", "Quartic attainment in twenty coordinates",
                "The ordered-pair cloud has quartic site cost eight and distinct pair cost forty-four. "
                + "Opposite coordinate entries give cube balance and minimize the uniform cost at the origin."),
            Result("sextic-upper", "real_l6_four_point_upper", "The four-site real sextic upper bound",
                "Choose the midpoint of the coordinate maximum and minimum on each coordinate. "
                + "Each powered residual is bounded by one sixty-fourth of the sum of the three other powered "
                + "coordinate distances from the site. Summing coordinates and using the diameter gives 3/64."),
            Result("schatten4-lower", "schatten4_four_by_four_lower", "The improved quartic Schatten lower bound",
                "Apply the four even-product sign rows to the three symmetric integer generators of order four. "
                + "Their site cost is 288 and distinct pair cost is 1792. The existing quartic trace tangent "
                + "and Hermitian-part contraction apply through zero padding. The cubes sum to zero, so "
                + "averaging the tangent bounds gives a maximum cost at least 288 at every complex center."),
            Result("schatten6-lower", "schatten6_four_by_four_lower", "The sextic Schatten separation",
                "For the same sites, the sixth-power traces are 3456 and the pair traces are 53248. "
                + "Trace cyclicity expresses the Hermitian-part contraction and the second derivative "
                + "of the Hermitian sextic trace in sums of squared Frobenius norms. The fifth powers sum to zero, "
                + "so the averaged tangent bound gives the radius power 3456 against every complex center. "
                + "The ratio 27/416 exceeds the real upper bound 3/64 in every finite dimension."))));

    private static DocumentBlock.Describe Result(string id, string declaration, string heading, string proof) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Root + Main + "." + declaration),
            H(heading), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(proof))), DescribeRole.Theorem);
}
