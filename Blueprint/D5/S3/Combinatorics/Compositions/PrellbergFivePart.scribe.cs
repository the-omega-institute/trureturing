using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Compositions;

internal sealed class PrellbergFivePartDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Compositions/PrellbergFivePart.";
    private static readonly Formula N = F.Id("n");
    private static readonly Formula Q = F.Id("q");
    private static readonly Formula P = F.Id("p");
    private static readonly Formula Compositions = new Formula.Apply(F.Id("P"), [N]);
    private static readonly Formula Exponent = new Formula.Apply(F.Id("s"), [P]);
    private static readonly Formula GeneratingSum =
        Seq(new Formula.Subscript(Sum, Seq(P, InMacro, Sp, Compositions)), new Formula.Power(Q, Exponent));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A uniform block classifier realizes the Gaussian quotient for ordered positive quintuples of total n≥10 divisible by five.",
        H("Prellberg’s Gaussian quotient for five-part compositions"),
        Blocks(
            Describe.Lean(DescribeId.Create("positive-ordered-quintuples"),
                DeclarationHandle.Create(Owner + "Composition"),
                H("Positive ordered quintuples"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For a natural n, P(n) is the finite set of ordered quintuples (a,b,c,d,e) "
                    + "of positive natural numbers with a+b+c+d+e=n."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("five-part-statistic"),
                DeclarationHandle.Create(Owner + "statistic"),
                H("The exponent from the block classifier"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Set L=n−5 and C=L+6. The cuts of (a,b,c,d,e) are "
                        + "x=a−1, y=a+b−2, z=a+b+c−3 and w=a+b+c+d−4. They satisfy "
                        + "0≤x≤y≤z≤w≤L and have rank x+y+z+w. The inverse is "
                        + "(x+1,y−x+1,z−y+1,w−z+1,L−w+1).")),
                    Paragraph(Text(
                        "Divide the alphabet of cuts into the singleton zero and blocks "
                        + "B_b={5b−4,…,5b} for positive b≤L/5. For a nonzero cut, select "
                        + "its least occupied positive block. Encode each coordinate in that block "
                        + "by its value minus 5(b−1), and encode the other coordinates by zero. "
                        + "The positive digits are weakly increasing and belong to {1,…,5}. "
                        + "Look up the unique local five-vertex chain containing the digit tuple. "
                        + "Lift every vertex by translating the positive digits by 5(b−1) "
                        + "and retaining the original coordinates at inactive positions.")),
                    Paragraph(Text(
                        "The correction chain consists of (0,0,0,j) for 0≤j≤L followed by "
                        + "(0,0,j−L,L) for L<j<L+6. Give its vertex of rank j exponent 5j. "
                        + "Every other cut lies on a lifted five-vertex chain. If the first vertex "
                        + "has rank r and the cut has rank r+j, give it exponent r+Cj."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("five-part-generating-polynomial"),
                DeclarationHandle.Create(Owner + "compositionPolynomial"),
                H("The generating polynomial"),
                StatementSource.FromAuthor(Disp(Seq(new Formula.Apply(F.Id("A"), [N]), Eq, GeneratingSum))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Sum the monomial with the assigned exponent over every original ordered "
                    + "positive quintuple of total n in the integer polynomial ring."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("five-part-quotient-identity"),
                DeclarationHandle.Create(Owner + "composition_identity"),
                H("The cross-multiplied Gaussian identity for five parts"),
                StatementSource.FromAuthor(Identity()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For every n≥10 divisible by five, the identity realizes the m=5 case "
                        + "of Thomas Prellberg’s Problem 2 in Section 5 of A positivity conjecture "
                        + "of Prellberg and Stanton, arXiv:2610.26878v1. Here G denotes the "
                        + "Gaussian binomial polynomial. In this family the Möbius correction "
                        + "is the constant Q_5=G(n/5−1,0)=1. The factor 1+q+q²+q³+q⁴ "
                        + "has constant term one, so the displayed equality determines the "
                        + "quotient R_{n,5} as the generating sum.")),
                    Paragraph(Text(
                        "For k positive digits, subtract one from each to obtain L(k,4), "
                        + "the weakly increasing k-tuples in [0,4]. The local tilings for "
                        + "k=1,2,3,4 have respectively 1,3,7,14 chains of five points. "
                        + "The k=4 tiling divides according to whether the largest coordinate "
                        + "is at most two, equals three, or equals four. The first region is "
                        + "L(4,2), conjugate to L(2,4), and the remaining two are copies of "
                        + "L(3,3) and L(3,4) with the last coordinate fixed. The latter two "
                        + "are the a=5 slices of Drew Armstrong’s Lattice Points and Rational "
                        + "q-Catalan Numbers, Section 10, Definition 10.1 and the verified "
                        + "a=5 case of Conjecture 10.2 (DOI 10.1007/s00026-026-00819-9). "
                        + "The explicit finite tables cover each valid digit tuple, preserve "
                        + "the occupied positions, and give consecutive unit-rank covers. "
                        + "Every vertex of a local chain returns the same chain index.")),
                    Paragraph(Text(
                        "Lifting preserves the block of each coordinate and hence the selected "
                        + "positive block. The digits recover the local vertex, and the inactive "
                        + "coordinates stay fixed. Thus lifting preserves cut order, the unit "
                        + "rank increments, and the classifier along each chain. "
                        + "The zero point together with the complete chains where only w varies "
                        + "in B_b gives the initial segment of the correction chain. Its tail "
                        + "uses the complete block chain in z with w=L when L≥10. At L=5, "
                        + "it is the right-column chain of L(2,4), which fixes the last digit. "
                        + "Consequently the zero point and these complete local-chain lifts merge "
                        + "into one chain of C vertices. Every remaining cut belongs to a "
                        + "five-vertex chain and is identified uniquely by its start and rank offset.")),
                    Paragraph(Text(
                        "The Gaussian rectangle theorem "), 
                        Ref("D5/S3/Combinatorics/CylindricPartition/LiUncuRectangle.gauss_rectangle"),
                        Text(" enumerates all cuts by rank using the reversed tuple (w,z,y,x). "
                        + "Write S(r,d) for the sum of q^(jd) over 0≤j<r and let H be the "
                        + "sum of q^r over the starts of the remaining five-vertex chains. "
                        + "The rank polynomial is S(C,1)+S(5,1)H and the transported polynomial "
                        + "is S(C,5)+S(5,C)H. The geometric-series identity "
                        + "S(5,1)S(C,5)=S(C,1)S(5,C) proves the desired cross multiplication."))),
                DescribeRole.Theorem))));

    private static Formula Parenthesized(Formula value) => Seq(Open, value, Close);

    private static Formula Identity()
    {
        var c = Seq(N, Plus, D(1));
        var factor = Parenthesized(Seq(D(1), Plus, Q, Plus, new Formula.Power(Q, D(2)),
            Plus, new Formula.Power(Q, D(3)), Plus, new Formula.Power(Q, D(4))));
        var gaussian = new Formula.Apply(F.Id("G"), [Seq(N, Minus, D(1)), D(4)]);
        var stretched = Parenthesized(Seq(D(1), Plus, new Formula.Power(Q, c), Plus,
            new Formula.Power(Q, Seq(D(2), Parenthesized(c))), Plus,
            new Formula.Power(Q, Seq(D(3), Parenthesized(c))), Plus,
            new Formula.Power(Q, Seq(D(4), Parenthesized(c)))));
        return Disp(Seq(factor, Thin, Parenthesized(GeneratingSum), Eq, gaussian, Thin, stretched));
    }
}
