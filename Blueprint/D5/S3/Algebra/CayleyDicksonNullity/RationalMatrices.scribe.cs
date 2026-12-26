using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Algebra.CayleyDicksonNullity;

internal sealed class RationalMatricesDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Algebra/CayleyDicksonNullity/RationalMatrices.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Ranks of the rational matrices of left multiplication by a sum of two basis vectors, at every "
        + "level and for every pair of indices.",
        H("Rational ranks at every level"),
        Blocks(
            Paragraph(
                Text("Let "),
                M(F.Id("F")),
                Text(" be a field and let "),
                M(F.Id("g"), Underscore, Grp(F.Id("t"))),
                Text(", for natural numbers "),
                M(F.Id("t")),
                Text(", be elements of "),
                M(F.Id("F")),
                Text(". The algebra "),
                M(F.Id("A"), Underscore, Grp(D(0))),
                Text(" is "),
                M(F.Id("F")),
                Text(" with the identity as conjugation. The algebra "),
                M(F.Id("A"), Underscore, Grp(F.Id("n"), Plus, D(1))),
                Text(" consists of the pairs of elements of "),
                M(F.Id("A"), Underscore, Grp(F.Id("n"))),
                Text(". Its product is "),
                M(
                    Open, F.Id("a"), Comma, Sp, F.Id("b"), Close, Open, F.Id("c"), Comma, Sp, F.Id("d"), Close, Sp,
                    Eq, Sp, Open, F.Id("a"), Sp, F.Id("c"), Sp, Plus, Sp, F.Id("g"), Underscore, Grp(F.Id("n")), Sp,
                    F.Id("d"), Caret, Grp(Star), Sp, F.Id("b"), Comma, Sp, F.Id("d"), Sp, F.Id("a"), Sp, Plus, Sp,
                    F.Id("b"), Sp, F.Id("c"), Caret, Grp(Star), Close),
                Text(" and its conjugation is "),
                M(
                    Open, F.Id("a"), Comma, Sp, F.Id("b"), Close, Caret, Grp(Star), Sp, Eq, Sp, Open, F.Id("a"),
                    Caret, Grp(Star), Comma, Sp, Minus, F.Id("b"), Close),
                Text(". The basis vectors of "),
                M(F.Id("A"), Underscore, Grp(F.Id("n"), Plus, D(1))),
                Text(" are "),
                M(Open, F.Id("e"), Underscore, Grp(F.Id("p")), Comma, Sp, D(0), Close),
                Text(" with index "),
                M(F.Id("p")),
                Text(" and "),
                M(Open, D(0), Comma, Sp, F.Id("e"), Underscore, Grp(F.Id("p")), Close),
                Text(" with index "),
                M(D(2), Caret, Grp(F.Id("n")), Sp, Plus, Sp, F.Id("p")),
                Text(", for "),
                M(F.Id("p"), Sp, Lt, Sp, D(2), Caret, Grp(F.Id("n"))),
                Text(". Thus "),
                M(F.Id("A"), Underscore, Grp(F.Id("n"))),
                Text(" has dimension "),
                M(D(2), Caret, Grp(F.Id("n"))),
                Text(". In the standard algebras every "),
                M(F.Id("g"), Underscore, Grp(F.Id("t"))),
                Text(" is "),
                M(Minus, D(1)),
                Text(". Over the real numbers they are the real numbers, the complex numbers, the "
                    + "quaternions, the octonions, the sedenions and so on.")),
            Paragraph(
                Text("Two indices are independent, written "),
                M(Op("I"), Open, F.Id("a"), Comma, Sp, F.Id("b"), Close),
                Text(", when they are distinct and both nonzero. The integer "),
                M(Nu, Underscore, Grp(F.Id("n")), Open, F.Id("a"), Comma, Sp, F.Id("b"), Close),
                Text(" is defined by halving. At level zero it is zero. At level "),
                M(F.Id("n"), Sp, Plus, Sp, D(1)),
                Text(" put "),
                M(F.Id("h"), Sp, Eq, Sp, D(2), Caret, Grp(F.Id("n"))),
                Text(" and reduce both indices modulo "),
                M(F.Id("h")),
                Text(". If the indices lie in the same half of the interval from "),
                M(D(0)),
                Text(" to "),
                M(D(2), Sp, F.Id("h"), Sp, Minus, Sp, D(1)),
                Text(", the value is twice the value of the residues at level "),
                M(F.Id("n")),
                Text(". If they lie in opposite halves and the residues are independent, it is "),
                M(F.Id("h"), Sp, Minus, Sp, D(4)),
                Text(" minus twice that value. It is zero in the remaining case.")),
            Paragraph(
                Text("Take "),
                M(F.Id("F"), Sp, Eq, Sp, Mathbb, Grp(F.Id("Q"))),
                Text(" and the standard algebras. Let "),
                M(F.Id("L"), Underscore, Grp(F.Id("n")), Open, F.Id("a"), Comma, Sp, F.Id("b"), Close),
                Text(" be the matrix of left multiplication by "),
                M(F.Id("e"), Underscore, Grp(F.Id("a")), Sp, Plus, Sp, F.Id("e"), Underscore, Grp(F.Id("b"))),
                Text(" in the ordered basis of "),
                M(F.Id("A"), Underscore, Grp(F.Id("n"))),
                Text(". For "),
                M(F.Id("a"), Sp, Neq, Sp, F.Id("b")),
                Text(" its entries are "),
                M(D(0)),
                Text(", "),
                M(D(1)),
                Text(" and "),
                M(Minus, D(1)),
                Text(". For "),
                M(F.Id("a"), Sp, Eq, Sp, F.Id("b")),
                Text(" it is twice a matrix with one entry "),
                M(D(1)),
                Text(" or "),
                M(Minus, D(1)),
                Text(" in each row and column and zeros elsewhere.")),
            Theorem("left_rank_add_nu", "The rank for every pair of indices", LeftRankAddNuFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("For "),
                    M(F.Id("a"), Sp, Eq, Sp, F.Id("b")),
                    Text(" the integer "),
                    M(Nu, Underscore, Grp(F.Id("n")), Open, F.Id("a"), Comma, Sp, F.Id("a"), Close),
                    Text(" is "),
                    M(D(0)),
                    Text(" and the matrix is invertible. For "),
                    M(F.Id("n"), Sp, Eq, Sp, D(3)),
                    Text(" the integer "),
                    M(Nu, Underscore, Grp(D(3)), Open, F.Id("a"), Comma, Sp, F.Id("b"), Close),
                    Text(" vanishes for all pairs, and the rank is "),
                    M(D(8)),
                    Text(". This contains "),
                    Ref("D5/S3/Algebra/CayleyDicksonLeftRank.octonion_rank"),
                    Text(", where one index is below "),
                    M(D(4)),
                    Text(" and the other is not. For "),
                    M(F.Id("n"), Sp, Eq, Sp, D(4)),
                    Text(", "),
                    M(F.Id("a"), Sp, Eq, Sp, F.Id("i")),
                    Text(" and "),
                    M(F.Id("b"), Sp, Eq, Sp, D(8), Sp, Plus, Sp, F.Id("j")),
                    Text(" with "),
                    M(F.Id("i"), Comma, Sp, F.Id("j"), Sp, Lt, Sp, D(8)),
                    Text(", the rank is "),
                    M(D(1, 2)),
                    Text(" when "),
                    M(F.Id("i"), Comma, Sp, F.Id("j")),
                    Text(" are distinct and nonzero and "),
                    M(D(1, 6)),
                    Text(" otherwise, which is "),
                    Ref("D5/S3/Algebra/CayleyDicksonLeftRank.sedenion_rank"),
                    Text(".")),
                Paragraph(
                    Text("For "),
                    M(F.Id("a"), Sp, Neq, Sp, F.Id("b")),
                    Text(" the nullity of the matrix is given by "),
                    Ref("D5/S3/Algebra/CayleyDicksonNullity/TwoTermRank.finrank_ker_standard"),
                    Text(", and rank plus nullity is the dimension. For "),
                    M(F.Id("a"), Sp, Eq, Sp, F.Id("b")),
                    Text(" the element is "),
                    M(D(2), Sp, F.Id("e"), Underscore, Grp(F.Id("a"))),
                    Text(", and multiplication by it only permutes the coordinates and multiplies them by "),
                    M(D(2)),
                    Text(" or "),
                    M(Minus, D(2)),
                    Text("."))),
            Theorem("card_nonsingular_blocks", "The number of nonsingular blocks", CardNonsingularBlocksFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("Left multiplication by "),
                    M(
                        F.Id("e"), Underscore, Grp(F.Id("i")), Sp, Plus, Sp, F.Id("e"), Underscore, Grp(D(2), Caret,
                        Grp(F.Id("n")), Sp, Plus, Sp, F.Id("j"))),
                    Text(" in the algebra with "),
                    M(D(2), Caret, Grp(F.Id("n"), Plus, D(1))),
                    Text(" basis vectors decomposes, after a permutation of rows and columns, into "),
                    M(D(2), Caret, Grp(F.Id("n"))),
                    Text(" blocks of size two, indexed by "),
                    M(F.Id("p"), Sp, Lt, Sp, D(2), Caret, Grp(F.Id("n"))),
                    Text(". The block of "),
                    M(F.Id("p")),
                    Text(" has the diagonal entries "),
                    M(
                        Pi, Open, F.Id("p"), Close, Sp, Eq, Sp, SigmaLower, Underscore, Grp(F.Id("n"), Plus, D(1)),
                        Open, F.Id("i"), Comma, Sp, F.Id("p"), Close),
                    Text(" and "),
                    M(
                        LambdaLower, Open, F.Id("p"), Close, Sp, Eq, Sp, SigmaLower, Underscore, Grp(F.Id("n"), Plus,
                        D(1)), Open, F.Id("i"), Comma, Sp, D(2), Caret, Grp(F.Id("n")), Sp, Plus, Sp, F.Id("p"), Apos,
                        Close),
                    Text(" and the other two entries "),
                    M(
                        Mu, Open, F.Id("p"), Close, Sp, Eq, Sp, SigmaLower, Underscore, Grp(F.Id("n"), Plus, D(1)),
                        Open, D(2), Caret, Grp(F.Id("n")), Sp, Plus, Sp, F.Id("j"), Comma, Sp, D(2), Caret,
                        Grp(F.Id("n")), Sp, Plus, Sp, F.Id("p"), Apos, Close),
                    Text(" and "),
                    M(
                        GammaLower, Open, F.Id("p"), Close, Sp, Eq, Sp, SigmaLower, Underscore, Grp(F.Id("n"), Plus,
                        D(1)), Open, D(2), Caret, Grp(F.Id("n")), Sp, Plus, Sp, F.Id("j"), Comma, Sp, F.Id("p"), Close),
                    Text(", where "),
                    M(
                        F.Id("p"), Apos, Sp, Eq, Sp, Op("xor"), Open, F.Id("p"), Comma, Sp, Op("xor"), Open,
                        F.Id("i"), Comma, Sp, F.Id("j"), Close, Close),
                    Text(" and "),
                    M(
                        SigmaLower, Underscore, Grp(F.Id("n"), Plus, D(1)), Open, F.Id("a"), Comma, Sp, F.Id("b"),
                        Close),
                    Text(" is the sign of the basis product "),
                    M(F.Id("e"), Underscore, Grp(F.Id("a")), Sp, F.Id("e"), Underscore, Grp(F.Id("b"))),
                    Text(".")),
                Paragraph(
                    Text("By "),
                    Ref("D5/S3/Algebra/CayleyDicksonCrossHalfRank.leftSum_rank"),
                    Text(" the rank of this matrix is "),
                    M(D(2), Caret, Grp(F.Id("n"))),
                    Text(" plus the number of blocks with nonzero determinant. Comparison with the rank "
                        + "formula above evaluates that number."))))));

    private static DocumentBlock Theorem(
        string name, string title, Formula formula, AssessedProvenance provenance, params DocumentBlock[] text) =>
        Describe.Lean(DescribeId.Create(Slug(name)), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.FromAuthor(Disp(formula)), provenance, Blocks(text), DescribeRole.Theorem);

    private static Inline M(params Formula[] items) => Math(In(Seq(items)));

    private static Formula Op(string name) => Seq(Operatorname, Grp(F.Id(name)));

    private static string Slug(string name) => "cd-rational-matrices-" + name.Replace('_', '-').ToLowerInvariant();

    private static Formula LeftRankAddNuFormula() => Seq(
            Forall, Sp, F.Id("n"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Comma, Sp, Quad, Sp, Forall, Sp,
            F.Id("a"), Comma, Sp, F.Id("b"), Sp, Lt, Sp, D(2), Caret, Grp(F.Id("n")), Comma, Sp, Quad, Sp, Op("rank"),
            Sp, F.Id("L"), Underscore, Grp(F.Id("n")), Open, F.Id("a"), Comma, Sp, F.Id("b"), Close, Sp, Plus, Sp, Nu,
            Underscore, Grp(F.Id("n")), Open, F.Id("a"), Comma, Sp, F.Id("b"), Close, Sp, Eq, Sp, D(2), Caret,
            Grp(F.Id("n")));

    private static Formula CardNonsingularBlocksFormula() => Seq(
            Forall, Sp, F.Id("n"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Comma, Sp, Quad, Sp, Forall, Sp,
            F.Id("i"), Comma, Sp, F.Id("j"), Sp, Lt, Sp, D(2), Caret, Grp(F.Id("n")), Comma, Sp, Quad, Sp, Lvert, Sp,
            OpenBrace, Sp, F.Id("p"), Sp, Lt, Sp, D(2), Caret, Grp(F.Id("n")), Sp, Mid, Sp, Pi, Open, F.Id("p"),
            Close, Sp, LambdaLower, Open, F.Id("p"), Close, Sp, Neq, Sp, Mu, Open, F.Id("p"), Close, Sp, GammaLower,
            Open, F.Id("p"), Close, Sp, CloseBrace, Sp, Rvert, Sp, Plus, Sp, Nu, Underscore, Grp(F.Id("n"), Plus,
            D(1)), Open, F.Id("i"), Comma, Sp, D(2), Caret, Grp(F.Id("n")), Sp, Plus, Sp, F.Id("j"), Close, Sp, Eq,
            Sp, D(2), Caret, Grp(F.Id("n")));
}
