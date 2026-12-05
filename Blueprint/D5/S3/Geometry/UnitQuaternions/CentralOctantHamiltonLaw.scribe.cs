using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions;

internal sealed class CentralOctantHamiltonLawDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/UnitQuaternions/CentralOctantHamiltonLaw.";
    private const string Lab =
        "https://github.com/the-omega-institute/trureturing-books/blob/"
        + "6b00bf5edbd2b203630f1a3a782369e8b0c23cac/books/quantum-geometry/viz/"
        + "octant-lmax-three-prime-gap-throat-sandbox/main.js#L195";
    private const string ResearchNote =
        "https://github.com/the-omega-institute/trureturing-books/issues/6142#issuecomment-7392356016";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The repeated central child of the coordinate octant has exact integer Gram, "
            + "determinant and Hamilton product formulas at every depth.",
        H("The central octant Hamilton product"),
        Blocks(
            Paragraph(Text("Begin with the ordered coordinate unit vectors in three dimensions. "
                + "Replace an ordered triangle (a,b,c) by its central child (a+b,b+c,c+a) "
                + "using integer sums without dividing the coordinates. Section 30.11 of "
                + "Omega Unification contains the subdivision lab. The research note for "
                + "Appendix G.8 gives the all-depth phase calculation and its depth-three value. "
                + Lab + " " + ResearchNote)),
            Describe.Lean(
                DescribeId.Create("central-child-columns"),
                DeclarationHandle.Create(Module + "columns_centralChild"),
                H("The integer column update"),
                StatementSource.FromAuthor(Disp(Seq(Forall, Sp, F.Id("t"), Colon, Sp,
                    F.Id("Triangle"), Comma, Sp, Equal(
                        Call("V", Call("centralChild", F.Id("t"))),
                        Multiply(Call("V", F.Id("t")), F.Id("C")))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The equality holds for every ordered triangle of "
                    + "natural-coordinate vertices. V puts the three vertex vectors in columns "
                    + "of a three-by-three integer matrix. The matrix C is I+P, where P sends "
                    + "the first coordinate vector to the second, the second to the third and "
                    + "the third to the first."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("central-depth-columns"),
                DeclarationHandle.Create(Module + "columns_centralTriangle"),
                H("The columns at depth n"),
                StatementSource.FromAuthor(Disp(AtEveryDepth(Equal(
                    Call("V", Indexed("t")), Power(F.Id("C"), F.Id("n")))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The triangle t at depth zero is the ordered coordinate "
                    + "octant. At each successor depth take its central child. Its column matrix "
                    + "starts at the identity and is multiplied on the right by C at each step."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("central-gram-offset"),
                DeclarationHandle.Create(Module + "offset_spec"),
                H("The common Gram offset"),
                StatementSource.FromAuthor(Disp(AtEveryDepth(Seq(
                    Num(0), Sp, Le, Sp, Offset, Sp, Land, Sp,
                    Equal(Add(Num(1), Multiply(Num(3), Offset)), Power(Num(4), F.Id("n"))))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The integer offset h starts at zero and obeys "
                    + "the recurrence h at the next depth equals 4h+1."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("central-gram"),
                DeclarationHandle.Create(Module + "centralMatrix_gram"),
                H("The Gram matrix"),
                StatementSource.FromAuthor(Disp(AtEveryDepth(Equal(
                    Multiply(Power(Parenthesize(Power(F.Id("C"), F.Id("n"))), F.Id("T")),
                        Power(F.Id("C"), F.Id("n"))),
                    Add(F.Id("I"), Multiply(Offset, F.Id("J"))))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("J is the three-by-three all-ones matrix. "
                    + "The three squared vertex norms are s=1+h and the three pairwise "
                    + "dot products are h. The Gram step follows from "
                    + "C transpose times (I+hJ) times C equaling I+(4h+1)J."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("central-determinant"),
                DeclarationHandle.Create(Module + "centralMatrix_det"),
                H("The oriented determinant"),
                StatementSource.FromAuthor(Disp(AtEveryDepth(Equal(
                    Call("det", Power(F.Id("C"), F.Id("n"))), Power(Num(2), F.Id("n")))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The determinant of C is two. Multiplicativity "
                    + "gives the positive determinant 2 to the power n, so the three "
                    + "canonical integer columns are linearly independent at every depth."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("central-norms-and-dots"),
                DeclarationHandle.Create(Module + "centralTriangle_dots"),
                H("Squared norms and pairwise dots"),
                StatementSource.FromAuthor(Disp(new Formula.Aligned([
                    AtEveryDepth(Seq(NormOf("a"), Eq, NormOf("b"), Eq, NormOf("c"),
                        Eq, Add(Num(1), Offset), Sp, Land)),
                    Seq(PairDot("a", "b"), Eq, PairDot("b", "c"), Eq,
                        PairDot("c", "a"), Eq, Offset)
                ]))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Here a, b and c are the ordered vertices of the "
                    + "canonical triangle at depth n. These are equalities of integers "
                    + "obtained from the three diagonal and three off-diagonal entries "
                    + "of its column Gram matrix."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("central-integer-boundary"),
                DeclarationHandle.Create(Module + "integerBoundary_eq"),
                H("The integral Hamilton product and its scale"),
                StatementSource.FromAuthor(Disp(AtEveryDepth(Equal(Indexed("Q"),
                    Multiply(Multiply(Num(2), F.Id("s")), Parenthesize(Seq(
                        Multiply(F.Id("s"), Parenthesize(Add(Num(1), Multiply(Num(4), Offset)))),
                        Comma, Sp, Multiply(Power(Num(2), F.Id("n")), Indexed("a"))))))))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Write a, b and c for the ordered vertices at the chosen "
                        + "depth, with a the initial vertex. On the edge from x to y the "
                        + "quaternion has scalar part s+x·y and imaginary vector x×y. "
                        + "The product Q is the CA factor times the product of the BC factor "
                        + "and the AB factor. Thus the AB factor acts first, on the right.")),
                    Paragraph(Text("Each edge-norm product is s², with positive square root s "
                        + "because s=1+h is positive. All three pair square classes are therefore "
                        + "trivial, with no independence or strict edge-dot hypothesis. At depth "
                        + "zero the edge dots vanish. Substituting s, h and the oriented "
                        + "determinant into the directed triangle identity gives the displayed "
                        + "scalar and imaginary coordinates of the exact integer product.")),
                    Paragraph(Text("Dividing by the positive common factor 2s leaves a rational "
                        + "projective representative. A unit quaternion would require division "
                        + "by its Euclidean quaternion norm. At depth three, h=21 and s=22, "
                        + "the initial vertex is (2,3,3), and the canonical central boundary "
                        + "is 44 times (1870,16,24,24), or 88 times the primitive tuple (935,8,12,12)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("central-phase-square"),
                DeclarationHandle.Create(Module + "phaseSq_integerBoundary"),
                H("The projective phase square"),
                StatementSource.FromAuthor(Disp(AtEveryDepth(Seq(
                    Call("Re", Indexed("Q")), Sp, Gt, Sp, Num(0), Sp, Land, Sp,
                    Equal(Call("phaseSq", Indexed("Q")), PhaseFormula()))))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The phase square is the sum of the squares of the three "
                        + "imaginary coordinates divided in the rationals by the square of "
                        + "the scalar coordinate. Its scalar is positive at every depth. "
                        + "The common factor 2s cancels, and the squared imaginary length "
                        + "of the remaining representative is 4 to the power n times s.")),
                    Paragraph(Text("This ratio is the squared tangent of the quaternion phase. "
                        + "It equals one at the coordinate root and 32/79475 at depth three."))),
                DescribeRole.Theorem))));

    private static Formula NormOf(string vertex) =>
        Power(Seq(Vert, Sp, Indexed(vertex), Vert), Num(2));

    private static Formula PairDot(string first, string second) =>
        Seq(Indexed(first), Sp, Cdot, Sp, Indexed(second));

    private static Formula PhaseFormula() => Seq(Frac, Grp(Power(Num(4), F.Id("n"))),
        Grp(Multiply(Parenthesize(Add(Num(1), Offset)),
            Power(Parenthesize(Add(Num(1), Multiply(Num(4), Offset))), Num(2)))));

    private static Formula AtEveryDepth(Formula claim) =>
        Seq(Forall, Sp, F.Id("n"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Comma, Sp, claim);

    private static Formula Indexed(string symbol) => Seq(F.Id(symbol), Underscore, Grp(F.Id("n")));
    private static Formula Offset => Indexed("h");
    private static Formula Power(Formula value, Formula exponent) => Seq(value, Caret, Grp(exponent));
    private static Formula Parenthesize(Formula value) => Seq(Open, value, Close);
}
