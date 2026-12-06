using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Compositions;

internal sealed class PrellbergFourPartDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Compositions/PrellbergFourPart.";
    private static readonly Formula N = F.Id("n");
    private static readonly Formula Q = F.Id("q");
    private static readonly Formula P = F.Id("p");
    private static readonly Formula Compositions = new Formula.Apply(F.Id("P"), [N]);
    private static readonly Formula Exponent = new Formula.Apply(F.Id("s"), [P]);
    private static readonly Formula GeneratingSum =
        Seq(new Formula.Subscript(Sum, Seq(P, InMacro, Sp, Compositions)), new Formula.Power(Q, Exponent));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An explicit statistic realizes the Gaussian quotient for positive ordered quadruples with n≥12 divisible by four.",
        H("Prellberg’s Gaussian quotient for four-part compositions"),
        Blocks(
            Describe.Lean(DescribeId.Create("positive-ordered-quadruples"),
                DeclarationHandle.Create(Owner + "Composition"),
                H("The positive ordered quadruples"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For a natural n, P(n) consists of all ordered quadruples (a,b,c,d) of positive natural "
                    + "numbers with a+b+c+d=n. Each entry is at most n, so this is a finite set."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("four-part-statistic"),
                DeclarationHandle.Create(Owner + "statistic"),
                H("The exponent from the three cut positions"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Write x=a−1, y=a+b−2, z=a+b+c−3 and L=n−4. Then 0≤x≤y≤z≤L. "
                        + "The inverse cut map is (x+1,y−x+1,z−y+1,n−3−z). Put H=L/2 and C=L+5.")),
                    Paragraph(Text(
                        "For a correction vertex in chain i at position j starting from zero, "
                        + "assign exponent 2i+4j. Otherwise take the path selected by the residual classifier. "
                        + "If its initial rank is r and the rank of the vertex is r+j, assign exponent r+Cj."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("four-part-generating-polynomial"),
                DeclarationHandle.Create(Owner + "compositionPolynomial"),
                H("The generating polynomial"),
                StatementSource.FromAuthor(Disp(Seq(new Formula.Apply(F.Id("A"), [N]), Eq, GeneratingSum))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "In the integer polynomial ring with indeterminate q, sum q raised to the "
                    + "statistic over each ordered quadruple in P(n)."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("four-part-quotient-identity"),
                DeclarationHandle.Create(Owner + "composition_identity"),
                H("The cross-multiplied Gaussian identity"),
                StatementSource.FromAuthor(Identity()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "The identity holds in the integer polynomial ring for every natural n "
                        + "with n≥12 and 4 dividing n. Here G is the Gaussian binomial polynomial. "
                        + "The result covers the stated m=4 subfamily of Thomas Prellberg’s Problem 2 "
                        + "in Section 5 of A positivity conjecture of Prellberg and Stanton, "
                        + "arXiv:2610.26878v1.")),
                    Paragraph(Text("A direct strip classifier gives the identity for every even n≥8 in "),
                        Ref("D5/S3/Combinatorics/Compositions/PrellbergFourPartEven.composition_identity"),
                        Text(".")),
                    Paragraph(Text(
                        "The cut bijection represents all compositions by lattice points. "
                        + "The Gaussian rectangle theorem gauss_rectangle enumerates these points by x+y+z "
                        + "using the decreasing triple (z,y,x). For each correction chain i, "
                        + "at positions 0≤j<C, its points are (j,i,i) when j≤i, "
                        + "(i,i,j) when i<j≤L, and (i,i+j−L,L) when L<j. "
                        + "The rank is 2i+j, and the correction position recovers i and j uniquely. "
                        + "The remaining points are covered by the saturated paths of the residual classifier. "
                        + "Their canonical start and rank offset give a bijection with the product of "
                        + "the set of starts and the four positions.")),
                    Paragraph(Text(
                        "Write S(r,d) for the sum of q^(jd) over 0≤j<r. "
                        + "For a correction chain, the old rank polynomial is q^(2i)S(C,1) and "
                        + "the transported polynomial is q^(2i)S(C,4). "
                        + "For a residual path with initial rank r, the two polynomials are "
                        + "q^r S(4,1) and q^r S(4,C). The equality "
                        + "S(4,1)S(C,4)=S(C,1)S(4,C) follows from the geometric-series formula. "
                        + "Summing the cross-multiplied equalities over the disjoint covering proves the identity."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("geometric-series-step"),
                DeclarationHandle.Create(Owner + "series_mul_step"),
                H("Geometric series with step d"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For natural r and d, write S(r,d) for the sum of q^(jd) over 0≤j<r. "
                    + "Multiplying S(r,d) by q^d−1 gives q^(rd)−1 by telescoping."))),
                DescribeRole.Theorem))));

    private static Formula Parenthesized(Formula value) => Seq(Open, value, Close);

    private static Formula Identity()
    {
        var c = Seq(N, Plus, D(1));
        var factor = Parenthesized(Seq(D(1), Plus, Q, Plus, new Formula.Power(Q, D(2)),
            Plus, new Formula.Power(Q, D(3))));
        var gaussian = new Formula.Apply(F.Id("G"), [Seq(N, Minus, D(1)), D(3)]);
        var stretched = Parenthesized(Seq(D(1), Plus, new Formula.Power(Q, c), Plus,
            new Formula.Power(Q, Seq(D(2), Parenthesized(c))), Plus,
            new Formula.Power(Q, Seq(D(3), Parenthesized(c)))));
        return Disp(Seq(factor, Thin, Parenthesized(GeneratingSum), Eq, gaussian, Thin, stretched));
    }
}
