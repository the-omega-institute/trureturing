using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Polynomials;

internal sealed class IndependencePowerCoefficientsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Polynomials/IndependencePowerCoefficients.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For arbitrary rational polynomials H and Q and natural index r, the coefficient of X^r in H(1+XQ)^m is an exact polynomial in the natural exponent m. Its degree is at most r and its coefficient at degree r is H(0)Q(0)^r/r!.",
        H("Exact polynomial dependence on the exponent"),
        Blocks(
            Paragraph(Text("Expand the power by the binomial theorem. The term with index q has coefficient zero when q exceeds r, since it contains X^q. For q at most r its contribution is choose(m,q) times the coefficient of X^(r−q) in H Q^q. The descending Pochhammer polynomial divided by q! evaluates to choose(m,q), including the case m<q. Only the term q=r can contribute to degree r in the exponent variable.")),
            Node("definition", "exponentPolynomial", "Falling-factorial interpolation", "For every H,Q in the rational polynomial ring and r in the natural numbers, sum C((H Q^q).coeff(r−q)/q!) times the descending Pochhammer polynomial of order q over q=0 through r. Here C inserts a rational constant into the polynomial ring of the exponent variable.", DescribeRole.Definition),
            Node("evaluation", "eval_exponentPolynomial", "Exact natural-exponent evaluation", "For all rational polynomials H,Q and natural r,m, evaluating exponentPolynomial(H,Q,r) at the rational image of m gives the coefficient of degree r in H(1+XQ)^m. All natural exponents are included.", DescribeRole.Theorem),
            Node("degree", "natDegree_exponentPolynomial_le", "Degree bound", "For all rational polynomials H,Q and natural r, the natural degree of exponentPolynomial(H,Q,r) is at most r, including when the highest coefficient vanishes.", DescribeRole.Theorem),
            Node("top", "coeff_exponentPolynomial_top", "Coefficient at the degree bound", "For all rational polynomials H,Q and natural r, the coefficient of degree r in exponentPolynomial(H,Q,r) equals H.coeff(0) times Q.coeff(0)^r divided by r!. No nonvanishing assumption is imposed.", DescribeRole.Theorem)),
        []));

    private static DocumentBlock Node(string id, string declaration, string title, string prose,
        DescribeRole role) => Describe.Lean(
            DescribeId.Create("independence-power-coefficients-" + id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), role);
}
