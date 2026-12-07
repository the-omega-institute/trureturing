using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Compositions;

internal sealed class PrellbergFourPartEvenDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Compositions/PrellbergFourPartEven.";
    private static readonly Formula N = F.Id("n");
    private static readonly Formula Q = F.Id("q");
    private static readonly Formula P = F.Id("p");
    private static readonly Formula Compositions = new Formula.Apply(F.Id("P"), [N]);
    private static readonly Formula Exponent = new Formula.Apply(F.Id("s"), [P]);
    private static readonly Formula GeneratingSum =
        Seq(new Formula.Subscript(Sum, Seq(P, InMacro, Sp, Compositions)), new Formula.Power(Q, Exponent));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An explicit cut statistic realizes the Gaussian quotient for positive ordered quadruples of every even total n≥8.",
        H("Prellberg’s four-part statistic for even totals"),
        Blocks(
            Describe.Lean(DescribeId.Create("even-four-part-statistic"),
                DeclarationHandle.Create(Owner + "statistic"),
                H("The exponent from the direct cut classifier"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For a positive ordered quadruple (a,b,c,d) with total n, set "
                        + "x=a−1, y=a+b−2, z=a+b+c−3, and L=n−4. The cuts satisfy "
                        + "0≤x≤y≤z≤L. The inverse composition is (x+1,y−x+1,z−y+1,L−z+1). "
                        + "The rank of a cut is x+y+z.")),
                    Paragraph(Text(
                        "Set h to the smaller of the two integers obtained by rounding down "
                        + "(z−y)/2 and (L−4)/2. Lower z by 2h and use the resulting width M=L−2h. "
                        + "At M=4, locate the lowered cut in the three correction chains and "
                        + "two four-vertex chains of the fixed base. At M>4, put t=y+z−2h "
                        + "and T=2M. A cut in row x=0 belongs to correction chain min(floor(t/2),M/2). "
                        + "A cut with 1≤x≤4 and t=T belongs to correction chain M/2.")),
                    Paragraph(Text(
                        "For every other cut in the strip, let a be the odd row in the pair "
                        + "containing x and let b=2a+3. If t<b, choose the first chain in that pair. "
                        + "If x≤4 and t≥T−3, choose the four rows at fixed t. "
                        + "In the remaining case, choose the four consecutive t-values in row x "
                        + "starting at b+4 floor((t−b)/4). Raise the selected residual chain by 2h in z.")),
                    Paragraph(Text(
                        "A cut of rank r in correction chain i has position j=r−2i and "
                        + "exponent 2i+4j. A cut at position j on a residual chain of "
                        + "initial rank r has exponent r+(L+5)j."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("even-four-part-generating-polynomial"),
                DeclarationHandle.Create(Owner + "compositionPolynomial"),
                H("The generating polynomial"),
                StatementSource.FromAuthor(Disp(Seq(new Formula.Apply(F.Id("A"), [N]), Eq, GeneratingSum))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Sum the monomial with this exponent over all original ordered positive "
                    + "quadruples of total n in the integer polynomial ring."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("even-four-part-quotient-identity"),
                DeclarationHandle.Create(Owner + "composition_identity"),
                H("The cross-multiplied Gaussian identity for even totals"),
                StatementSource.FromAuthor(Identity()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For every even n≥8, the direct statistic realizes the four-part "
                        + "Gaussian quotient in Problem 2 of Thomas Prellberg’s "
                        + "A positivity conjecture of Prellberg and Stanton, Section 5, "
                        + "arXiv:2610.26878v1. Here G denotes the Gaussian binomial polynomial. "
                        + "The pair n=6, m=4 is exceptional in the paper because m=n−2.")),
                    Paragraph(Text(
                        "The width-four lattice is partitioned by three saturated nine-vertex correction "
                        + "chains and two saturated four-vertex residual chains. Increasing the width from "
                        + "L−2 to L translates the smaller lattice by adding two to z. Its image consists "
                        + "of the cuts with z−y≥2. Prepend (0,i,i) and (0,i,i+1) to each translated "
                        + "correction chain i<L/2. Each chain still starts at rank 2i. The new chain "
                        + "starts at (0,L/2,L/2). In strip coordinates "
                        + "E(x,t)=(x,floor(t/2),floor((t+1)/2)), it follows row zero from t=L to 2L, "
                        + "then follows t=2L through rows 1 to 4. All correction chains have L+5 vertices.")),
                    Paragraph(Text(
                        "For each odd a from 1 to L−1, the first residual chain uses "
                        + "E(a,2a), E(a,2a+1), E(a,2a+2), and E(a+1,2a+2). "
                        + "At each of t=2L−3, 2L−2, and 2L−1, the four cuts in rows 1 to 4 form a chain. "
                        + "The intervals left in both rows of a pair start at 2a+3 and end at 2L−4 "
                        + "in rows 1 to 4 or 2L in later rows. Their lengths are nonnegative multiples "
                        + "of four, so consecutive blocks cover them exactly. Every vertex of a residual "
                        + "chain returns the same chain under the classifier. Its position is the rank "
                        + "difference from the first vertex. Together with the correction inverse, this "
                        + "gives a bijection between all cuts and the indexed chain positions.")),
                    Paragraph(Text(
                        "The Gaussian rectangle theorem enumerates the cuts by rank using the "
                        + "decreasing triple (z,y,x). Write S(k,d) for the sum of q^(jd) over "
                        + "0≤j<k and put C=L+5. The correction-chain contributions at index i "
                        + "are q^(2i)S(C,1) before transport and q^(2i)S(C,4) after transport. "
                        + "A residual chain with initial rank r contributes q^r S(4,1) before "
                        + "transport and q^r S(4,C) after transport. The geometric-series identity "
                        + "S(4,1)S(C,4)=S(C,1)S(4,C) makes the cross-multiplied contributions "
                        + "agree on every chain."))),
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
