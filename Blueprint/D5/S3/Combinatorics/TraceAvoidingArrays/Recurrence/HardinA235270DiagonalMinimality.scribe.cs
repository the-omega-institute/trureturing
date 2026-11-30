using F = StrataLint.Scribe.FormulaDsl;
using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence;

internal sealed class HardinA235270DiagonalMinimalityDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/TraceAvoidingArrays/Recurrence/HardinA235270DiagonalMinimality";
    private const string Source = "D5/L/Automata/hardin2014a235270";
    private static readonly Formula Naturals = Seq(Mathbb, Grp(F.Id("N")));
    private static readonly Formula Rationals = Seq(Mathbb, Grp(F.Id("Q")));
    private static readonly Formula P = F.Id("P");

    public DocumentDefinition Create()
    {
        var n = F.Id("n");
        var index = Seq(n, Plus, D(1));
        return DocumentDefinition.Create(ScribeNode.Create(
            "The rational annihilator ideal of the A235270 diagonal.",
            H("Minimality of the A235270 diagonal recurrence"),
            Blocks(
                Describe.Lean(DescribeId.Create("diagonal"), DeclarationHandle.Create(Owner + ".diagonal"),
                    H("The positive-index diagonal"),
                    StatementSource.FromAuthor(Disp(All(n, Naturals,
                        Seq(Call("F", n), Eq, D(2), Cdot, Sp,
                            new Formula.Apply(Seq(F.Id("L"), Underscore, Grp(D(3))), [index, index]))))),
                    AssessedProvenance.FromRepo(LibraryNoteRef.Create(Source)),
                    Blocks(Paragraph(Text("L₃(h,w) counts indexed grids of side lengths h+1 and w+1 "
                        + "with entries from zero through three and sum three in every contiguous 2×2 block. "
                        + "The count is cast to the rationals. The existing count_eq with M=4 and d=3 "
                        + "identifies F(n) with the constant-stress count C(4,5,n+1,n+1)."))),
                    DescribeRole.Definition),
                Describe.Lean(DescribeId.Create("diagonal-polynomial"),
                    DeclarationHandle.Create(Owner + ".diagonalPolynomial"), H("The annihilator polynomial"),
                    StatementSource.FromAuthor(Disp(Seq(P, Eq, Open, F.Id("X"), Minus, D(1), Close,
                        Quadratic(2), Quadratic(3), Quadratic(4), Quadratic(6), Quadratic(8)))),
                    AssessedProvenance.FromRepo(LibraryNoteRef.Create(Source)),
                    Blocks(Paragraph(Text("The indeterminate acts as forward shift on the diagonal, "
                        + "advancing both square indices by one."))),
                    DescribeRole.Definition),
                Describe.Lean(DescribeId.Create("a235270-annihilates-iff-dvd"),
                    DeclarationHandle.Create(Owner + ".a235270_annihilates_iff_dvd"),
                    H("All rational annihilators"),
                    StatementSource.FromAuthor(Disp(AnnihilatorLaw())),
                    AssessedProvenance.FromRepo(LibraryNoteRef.Create(Source)),
                    Blocks(
                        Paragraph(Text("For the source sequence f(n) = 2L₃(n,n) starting at index one, "
                            + "F(n) = f(n+1). OEIS A235270 records the signed recurrence empirically. "
                            + "The theorem a235270_order11 proves that P annihilates F.")),
                        Paragraph(Text("For each factor B of P, apply the complementary product P/B in the "
                            + "shift to obtain a sequence g. Any annihilator of F annihilates g, so its "
                            + "remainder modulo B also annihilates g. For X−1, g(0)=1680 rules out a "
                            + "nonzero constant remainder.")),
                        Paragraph(Text("For X²−r, a remainder a+bX yields two equations at indices zero "
                            + "and one, with g(2)=r g(0). The squareSequence_expansion gives a nonzero "
                            + "determinant r g(0)²−g(1)² for each r, including r=4. Thus both coefficients "
                            + "vanish. Pairwise coprimality combines the factor divisibilities.")),
                        Paragraph(Text("The law includes the zero polynomial. Every nonzero annihilator "
                            + "has degree at least eleven, and P is the unique monic annihilator of degree eleven."))),
                    DescribeRole.Theorem))));
    }

    private static Formula AnnihilatorLaw()
    {
        var q = F.Id("Q");
        var n = F.Id("n");
        var j = F.Id("j");
        var polynomials = Seq(Rationals, OpenBracket, F.Id("X"), CloseBracket);
        var sum = Seq(Sum, Underscore, Grp(j, Sp, InMacro, Sp, Call("supp", q)), Sp,
            Call("coeff", q, j), Cdot, Sp, Call("F", Seq(n, Plus, j)));
        return Seq(Call("Monic", P), Sp, Land, Sp, Call("natDegree", P), Eq, D(1, 1), Sp, Land, Sp,
            All(q, polynomials,
                Seq(Open, All(n, Naturals, Seq(sum, Eq, D(0))), Close, Sp, Iff, Sp, P, Sp, Mid, Sp, q)));
    }

    private static Formula All(Formula variable, Formula type, Formula body) =>
        Seq(Forall, Sp, variable, Colon, Sp, type, Comma, Sp, body);

    private static Formula Quadratic(byte r) =>
        Seq(Open, F.Id("X"), Caret, Grp(D(2)), Minus, D(r), Close);
}
