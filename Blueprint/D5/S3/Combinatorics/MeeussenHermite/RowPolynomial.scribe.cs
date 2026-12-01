using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.MeeussenHermite;

internal sealed class RowPolynomialDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/MeeussenHermite/RowPolynomial.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/Analysis/govindarajan2012higher");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The polynomial representing the labelled ideal count has the exact normalized coefficients of (3.1). The inverse transform (3.4) cancels every nonempty forced skeleton, leaving the physicists Hermite recurrence.",
        H("Meeussen’s first beta column"),
        Blocks(
            Node("rowpolynomial-quadraticproduct", "Forward free quadratic product", "quadraticProduct",
                "Multiply X²+X-2(b+i) for 0 ≤ i < q.", DescribeRole.Definition),
            Node("rowpolynomial-rowterm", "Normalized skeleton polynomial", "rowTerm",
                "For a skeleton of size p on t active axes with b forced quadratic nodes, the term is (2^p m descending p / t!) times the descending Pochhammer polynomial in X of length t times the free quadratic product of length m-p.", DescribeRole.Definition),
            Node("rowpolynomial-rowterm-eval", "Evaluation of a skeleton term", "rowTerm_eval",
                "At each nonnegative axis count r, the term evaluates to 2^m m! choose(r,t) choose(choose(r+1,2)-b,m-p). The r<t case is zero by the descending Pochhammer factor.", DescribeRole.Theorem),
            Node("rowpolynomial-rowpolynomial", "Normalized row polynomial", "rowPolynomial",
                "Sum the normalized contribution over t from zero through m and the full-support labelled skeletons of size at most m.", DescribeRole.Definition),
            Node("rowpolynomial-rowpolynomial-eval", "Exact polynomial for the actual count", "rowPolynomial_eval",
                "At every natural r the polynomial evaluates to 2^m m! times the actual finite ideal count A_m(r).", DescribeRole.Theorem),
            Node("rowpolynomial-rowpolynomial-degree", "Degree bound", "rowPolynomial_degree",
                "Its degree is at most 2m. A skeleton of size p and support t contributes degree at most 2m-2p+t.", DescribeRole.Theorem),
            Node("rowpolynomial-alpha", "Literal alpha coefficients", "alpha",
                "The coefficient of X^(2m-z) in the normalized row polynomial for z≤2m, and zero for z>2m, as in (3.1).", DescribeRole.Definition),
            Node("rowpolynomial-beta", "Literal first beta column", "beta",
                "Equation (3.4) at y=0 gives the sum over m=0,…,n of (-1)^(m+n) choose(n,m) alpha(m,n).", DescribeRole.Definition),
            Node("rowpolynomial-beta-recurrence", "Recurrence for the actual beta column", "beta_recurrence",
                "Reflect the normalized polynomial at degree 2m. A nonempty skeleton contributes an extra deficit 2p-t with t<p. Every contribution to beta(n) then has difference order strictly below n, even in rows m<p because the falling factorial vanishes. Only the empty skeleton survives. Consequently beta(0)=beta(1)=1 and beta(n+2)=beta(n+1)-2(n+1)beta(n).", DescribeRole.Theorem),
            Node("rowpolynomial-result", "Meeussen Conjecture 3.3", "result",
                "For every natural n including zero, the literal beta(n,0) equals H_n(1/2), where H is the physicists Hermite polynomial with H_0=1, H_1=2X. The inverse transform leaves the empty-skeleton top difference, whose recurrence and initial values agree with the finite coefficient formula for HermiteSignedMode.physicistsHermite.", DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("govindarajan-2012-meeussen-hermite-column"),
                    ResolutionKind.Proved)),
            Node("rowpolynomial-alpha-boundaries", "All source alpha boundaries", "alpha_boundaries",
                "The leading coefficient alpha(m,0) is one. The row is zero-extended for z>2m. For m>0 the constant coefficient alpha(m,2m) is zero, since there are no extras on zero axes.", DescribeRole.Theorem)
        ), []));

    private static DocumentBlock Node(string id, string title, string declaration, string prose,
        DescribeRole role, OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), role, resolution);
}
