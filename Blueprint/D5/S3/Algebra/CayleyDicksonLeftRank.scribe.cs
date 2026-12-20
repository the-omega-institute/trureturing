using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Algebra;

internal sealed class CayleyDicksonLeftRankDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Algebra/CayleyDicksonLeftRank.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact ranks for two-term basis elements in the octonions and sedenions.",
        H("Two-Term Cayley–Dickson Multipliers"),
        Blocks(
            Paragraph(Text("Start over the rationals. At each doubling the first block of basis vectors "
                + "comes from the first summand. Multiply pairs (a, b) and (c, d) as "
                + "(ac minus conj(d)b, da plus b conj(c)). Conjugation fixes the real basis vector "
                + "and negates the remaining basis vectors. Indices start at zero. Let L denote the "
                + "matrix of left multiplication, and let L with subscripts n, i, j denote L for "
                + "the sum of basis vectors i and 2 to the power n−1 plus j in dimension 2 to the power n. "
                + "The condition E(i, j) means that i and j are both nonzero and i differs from j.")),
            Theorem("left_is_multiply", "The column convention represents left multiplication", Action(),
                "Apply the matrix to a vector and expand along the two basis terms on the left."),
            Theorem("octonion_rank", "All sixteen octonion matrices have rank eight", RankLaw(3),
                "Each column has two entries of magnitude one. The product of the four signs "
                + "in a paired block is negative: the two-bit exponent has zero polar term. "
                + "Each block therefore contributes both columns, giving eight in all."),
            Theorem("sedenion_rank", "Exact rank classification in dimension sixteen", RankLaw(4),
                "Column k can share nonzero rows only with its partner obtained by XOR with the "
                + "two left indices. Keep both columns in an orthogonal pair and one in a parallel "
                + "pair. The retained Gram matrix has diagonal entries two on exactly the retained "
                + "indices. It supplies a lower bound on rank. Reconstruction of every original "
                + "column from the retained columns supplies the upper bound. In three bits the "
                + "sign product is positive precisely when the determinant of the two low index "
                + "vectors and the low column vector is one over the field of two elements. "
                + "The determinant is zero everywhere for dependent index vectors. If the index "
                + "vectors are nonzero and distinct, the determinant is a nonzero linear functional "
                + "in the column vector. Translating by any vector where it is one interchanges "
                + "the two fibers, leaving four singular pairs and twelve independent columns."),
            Theorem("sedenion_statistics", "Nullity, counts, signed zero product and tensor rank", Statistics(),
                "Subtract the rank from sixteen to obtain the nullity. There are seven nonzero "
                + "indices, so the exceptional set has forty-nine pairs minus seven diagonal pairs. "
                + "The complement has sixty-four minus forty-two pairs. Column reconstruction gives a "
                + "kernel vector for every discarded column. For column fifteen of the specified matrix "
                + "the retained partner is four and the coefficient is one, giving the signed vector. "
                + "The tensor cube means the tensor product of L "
                + "with itself, tensored on the right by L once more. The image of a tensor product "
                + "of linear maps is the tensor product of the images via their split inclusions, "
                + "so the cube rank is twelve cubed in the exceptional cases and sixteen cubed "
                + "in the others. The cube's domain has dimension 4096, giving both nullities."))));

    private static DocumentBlock.Describe Theorem(string name, string title, Formula formula, string explanation) =>
        Describe.Lean(DescribeId.Create("cayley-dickson-" + name.Replace('_', '-')),
            DeclarationHandle.Create(Owner + name), H(title), StatementSource.FromAuthor(Disp(formula)),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(explanation))), DescribeRole.Theorem);

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [..args]);
    private static Formula Group(Formula f) => Seq(Open, f, Close);
    private static Formula Bind(Formula f, Formula type) => Group(Seq(f, Sp, Colon, Sp, type));
    private static Formula All(Formula b, Formula f) => Seq(Forall, Sp, b, Comma, Sp, f);
    private static Formula E(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula And(params Formula[] clauses) => clauses.Aggregate((a, b) => Seq(a, Sp, Land, Sp, b));
    private static Formula Index(Formula n) => Call("Fin", Seq(D(2), Caret, Grp(n)));
    private static Formula Axis(Formula j) => Seq(F.Id("e"), Underscore, Grp(j));
    private static Formula L(byte n, Formula i, Formula j) =>
        Seq(F.Id("L"), Underscore, Grp(D(n), Comma, i, Comma, j));
    private static Formula PlusOf(Formula a, Formula b) => Seq(a, Sp, Plus, Sp, b);
    private static Formula MinusOf(Formula a, Formula b) => Seq(a, Sp, Minus, Sp, b);
    private static Formula If(Formula p, Formula yes, Formula no) =>
        Seq(Call("if", p), Sp, Call("then", yes), Sp, Call("else", no));

    private static Formula Action()
    {
        var n = F.Id("n"); var a = F.Id("a"); var b = F.Id("b"); var y = F.Id("y");
        var naturals = Seq(Mathbb, Grp(F.Id("N")));
        var rationals = Seq(Mathbb, Grp(F.Id("Q")));
        return All(Bind(n, naturals), All(Bind(Seq(a, Comma, Sp, b), Index(n)),
            All(Bind(y, Seq(Index(n), Sp, To, Sp, rationals)),
                E(Call("mulVec", Call("left", a, b), y),
                    Call("multiply", PlusOf(Axis(a), Axis(b)), y)))));
    }

    private static Formula RankLaw(byte n)
    {
        var i = F.Id("i"); var j = F.Id("j");
        var rank = n == 3 ? D(8) : If(Call("E", i, j), D(1,2), D(1,6));
        return All(Bind(Seq(i, Comma, Sp, j), Index(D((byte)(n - 1)))),
            E(Call("rank", L(n, i, j)), rank));
    }

    private static Formula Statistics()
    {
        var i = F.Id("i"); var j = F.Id("j");
        var l = L(4, i, j); var condition = Call("E", i, j);
        var binder = Bind(Seq(i, Comma, Sp, j), Index(D(3)));
        var tensor = Call("tensorCube", l);
        var exact = Group(All(binder, And(
            E(Call("nullity", l), If(condition, D(4), D(0))),
            E(Call("rank", tensor), If(condition, D(1,7,2,8), D(4,0,9,6))),
            E(Call("nullity", tensor), If(condition, D(2,3,6,8), D(0))))));
        var pair = Group(Seq(i, Comma, Sp, j));
        var pairs = Seq(Index(D(3)), Sp, Times, Sp, Index(D(3)));
        var inPairs = Seq(pair, Sp, InMacro, Sp, pairs);
        var positives = E(Call("card", Group(Seq(OpenBrace, inPairs, Sp, Mid, Sp,
            condition, CloseBrace))), D(4,2));
        var negatives = E(Call("card", Group(Seq(OpenBrace, inPairs, Sp, Mid, Sp,
            Neg, Sp, condition, CloseBrace))), D(2,2));
        return And(exact, positives, negatives,
            E(Call("multiply", PlusOf(Axis(D(1)), Axis(D(1,0))),
                MinusOf(Axis(D(4)), Axis(D(1,5)))), D(0)));
    }
}
