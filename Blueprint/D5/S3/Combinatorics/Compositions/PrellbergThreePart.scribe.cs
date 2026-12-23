using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Compositions;

internal sealed class PrellbergThreePartDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Compositions/PrellbergThreePart.";
    private static readonly Formula N = F.Id("n");
    private static readonly Formula Q = F.Id("q");
    private static readonly Formula P = F.Id("p");
    private static readonly Formula Compositions = new Formula.Apply(F.Id("P"), [N]);
    private static readonly Formula Exponent = new Formula.Apply(F.Id("s"), [P]);
    private static readonly Formula GeneratingSum =
        Seq(new Formula.Subscript(Sum, Seq(P, InMacro, Sp, Compositions)), new Formula.Power(Q, Exponent));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An explicit weight on positive ordered triples realizes the Gaussian quotient for totals n≥6 divisible by three.",
        H("Prellberg’s Gaussian quotient for three-part compositions"),
        Blocks(
            Describe.Lean(DescribeId.Create("positive-ordered-triples"),
                DeclarationHandle.Create(Owner + "Composition"),
                H("The positive ordered triples"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For a natural n, P(n) consists of all ordered triples (a,b,c) of positive natural "
                    + "numbers with a+b+c=n. Each entry is at most n, so this is a finite set."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("three-part-statistic"),
                DeclarationHandle.Create(Owner + "statistic"),
                H("The exponent from the two cut positions"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Write x=a−1, y=a+b−2, and L=n−3. Then 0≤x≤y≤L. For x=0 or for y=L "
                        + "and x≤3, the statistic is 3(x+y).")),
                    Paragraph(Text(
                        "At every other point let u=3⌊(x−1)/3⌋+1, the first positive coordinate "
                        + "in the block containing x. If u+2≤y, the statistic is "
                        + "u+y+(x−u)(L+4). Otherwise it is 2u+(x+y−2u)(L+4). "
                        + "All quantities in the rule are natural numbers."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("three-part-generating-polynomial"),
                DeclarationHandle.Create(Owner + "compositionPolynomial"),
                H("The generating polynomial"),
                StatementSource.FromAuthor(Disp(Seq(new Formula.Apply(F.Id("A"), [N]), Eq, GeneratingSum))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "In the integer polynomial ring with indeterminate q, sum q raised to the "
                    + "statistic over each ordered triple in P(n)."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("three-part-quotient-identity"),
                DeclarationHandle.Create(Owner + "composition_identity"),
                H("The cross-multiplied Gaussian identity"),
                StatementSource.FromAuthor(Identity()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "The identity holds in the integer polynomial ring for every natural n "
                        + "with n≥6 and 3 dividing n. Here G is the Gaussian binomial polynomial. "
                        + "The result answers the m=3, 3 dividing n subfamily "
                        + "of Thomas Prellberg’s Problem 2 in Section 5 of "
                        + "A positivity conjecture of Prellberg and Stanton, arXiv:2610.26878v1. "
                        + "The question for other noncoprime part counts remains open here.")),
                    Paragraph(Text(
                        "The inverse cut map is (x+1,y−x+1,n−2−y), so every triangle point "
                        + "represents exactly one original composition. The Gaussian rectangle "
                        + "identity gauss_rectangle enumerates these points by x+y using "
                        + "the decreasing pair (y,x).")),
                    Paragraph(Text(
                        "The axis (0,y) for 0≤y≤L and the three points (1,L),(2,L),(3,L) "
                        + "form a chain with one point of each weight from 0 through L+3. "
                        + "For any other point, u is the first coordinate in its positive block. "
                        + "If u+2≤y, the horizontal triple at height y has first coordinates "
                        + "u,u+1,u+2. If y≤u+1, the lower diagonal triple is "
                        + "(u,u),(u,u+1),(u+1,u+1). The boundary removes only the horizontal triple "
                        + "with u=1 and y=L. The classifier recovers each triple and the weight "
                        + "offset j in {0,1,2}, giving disjoint coverage. At n=6, the chain "
                        + "has seven points and the lower diagonal triple at u=1 supplies the other three.")),
                    Paragraph(Text(
                        "Put C=L+4=n+1 and write S(r,d) for the sum of q^(id) over 0≤i<r. "
                        + "The chain replaces S(C,1) by S(C,3), and "
                        + "S(3,1)S(C,3)=S(C,1)S(3,C). A triple with initial weight w "
                        + "replaces q^w S(3,1) by q^w S(3,C). Summing the cross-multiplied "
                        + "equalities gives the stated identity."))),
                DescribeRole.Theorem))));

    private static Formula Parenthesized(Formula value) => Seq(Open, value, Close);

    private static Formula Identity()
    {
        var c = Seq(N, Plus, D(1));
        var factor = Parenthesized(Seq(D(1), Plus, Q, Plus, new Formula.Power(Q, D(2))));
        var gaussian = new Formula.Apply(F.Id("G"), [Seq(N, Minus, D(1)), D(2)]);
        var stretched = Parenthesized(Seq(D(1), Plus, new Formula.Power(Q, c), Plus,
            new Formula.Power(Q, Seq(D(2), Parenthesized(c)))));
        return Disp(Seq(factor, Thin, Parenthesized(GeneratingSum), Eq, gaussian, Thin, stretched));
    }
}
