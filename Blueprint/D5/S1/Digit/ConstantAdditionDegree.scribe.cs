using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Digit;

internal sealed class ConstantAdditionDegreeDocument : IScribeDocumentDefinition
{
    private static LibraryNoteRef Source =>
        LibraryNoteRef.Create("D5/L/Digit/braeken2005anfaddition");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "All higher XOR differences of order d plus one of adding a constant modulo two to the n vanish exactly for multiples of two to the n minus one minus d, bit i has order one plus the exponent excess, and its top cube along the unit vectors from the two-adic valuation up to i is identically one.",
        H("Higher Differences of Adding a Constant Modulo 2^n"),
        Blocks(
            Paragraph(Text(
                "For a map f on n-bit words and a word u put Delta_u f(x) = f(x xor u) xor f(x). The iterated "
                + "difference along a list u_1, ..., u_r applies these operators one after the other; the result does "
                + "not depend on the order. All (d+1)-fold differences of f vanish identically exactly when f has "
                + "algebraic degree at most d over F2, by the classical derivative criterion. The module states "
                + "everything in difference form and proves it without the algebraic normal form.")),
            Describe.Lean(
                DescribeId.Create("constant-addition-difference-order"),
                DeclarationHandle.Create("D5/S1/Digit/ConstantAdditionDegree.add_const_xorDiff_iff"),
                H("Exact vanishing order of the differences of x + c"),
                StatementSource.FromAuthor(OrderStatement()),
                AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text(
                        "Here c is an n-bit word, s_i(x) is bit i of x + c modulo 2^n, and exponents use natural-number "
                        + "subtraction, so 2^(n-1-d) means 2^max(n-1-d, 0). Part (a): for every d at least 1, all "
                        + "(d+1)-fold differences of x -> x + c vanish identically if and only if 2^(n-1-d) divides c. "
                        + "Part (b): for every bit i below n and every k, all (k+1)-fold differences of s_i vanish "
                        + "identically if and only if k is at least 1 and 2^(i-k) divides c. For d = 1, part (a) is the "
                        + "affinity criterion add_const_affine_iff of ConstantAdditionAffinity; it is contained here and "
                        + "not used. For d = 0 and n at least 1 the equivalence in (a) fails, at c = 0 and c = 2^(n-1).")),
                    Paragraph(Text(
                        "Upper bound. Write kappa_j(x) for the carry into bit j of x + c. Then s_i = x_i xor c_i xor kappa_i "
                        + "and kappa_(j+1) = x_j c_j xor x_j kappa_j xor c_j kappa_j. Say that f has order r when all "
                        + "(r+1)-fold differences vanish. Constants have order 0, orders are preserved by XOR, and the "
                        + "product rule Delta_u(x_j f)(x) = x_j Delta_u f(x) xor u_j f(x xor u) shows that multiplying "
                        + "by a coordinate bit raises the order by at most one. If 2^w divides c, the carries up to bit w "
                        + "vanish and induction gives order j - w for kappa_j, hence order max(1, i - w) for s_i.")),
                    Paragraph(Text(
                        "Lower bound. Bit i is never of order 0, since the difference along e_i is identically 1. If "
                        + "2^(i-k) does not divide c, write c = 2^v c' with c' odd; then v + k < i, and the top-cube "
                        + "computation below gives an (i-v)-fold difference of s_i that is identically 1, so s_i is not of "
                        + "order k. Part (a) follows from (b): the whole difference vanishes exactly when every bit does, "
                        + "and the strictest bit is i = n - 1. The algebraic normal form of Braeken and Semaev yields the "
                        + "degree; the difference form is not stated in that source."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("constant-addition-top-cube"),
                DeclarationHandle.Create("D5/S1/Digit/ConstantAdditionDegree.add_const_top_cube"),
                H("The top cube of a sum bit"),
                StatementSource.FromAuthor(CubeStatement()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let 2^v divide c while 2^(v+1) does not, so c is nonzero and v is its 2-adic valuation, and let "
                        + "v < i < n. The (i-v)-fold difference of s_i along the unit vectors e_v, ..., e_(i-1), taken in any "
                        + "order, is identically 1. If moreover i is at least v + 2, the difference along any other list of "
                        + "i - v unit vectors is identically 0; repeated entries and indices at least n are allowed. In the "
                        + "formula e_j is the word whose only set bit is bit j, and the zero word when j is at least n; "
                        + "map(e, J) is the list of the e_j for j in J, and rangeFrom(v, i - v) is the list v, v + 1, ..., "
                        + "i - 1.")),
                    Paragraph(Text(
                        "Since the low v bits of c vanish and bit v is set, kappa_(v+1) = x_v. Because kappa_j does not "
                        + "depend on bit j, the difference along e_j of kappa_(j+1) is c_j xor kappa_j; induction on j "
                        + "shows that the difference of kappa_(j+1) along e_v, ..., e_j is identically 1. In "
                        + "s_i = x_i xor c_i xor kappa_i the first two terms die after one difference along e_(i-1). For "
                        + "another list with a repeated index, two differences along the same word u cancel, since "
                        + "Delta_u Delta_u f = 0, and the whole difference vanishes. Otherwise the indices are distinct and, "
                        + "the length being i - v, some index j lies outside v, ..., i - 1. The carry kappa_i does not depend "
                        + "on bits below v or from i on, so one difference along e_j turns s_i into a constant (this covers "
                        + "j at least n, where e_j = 0), and the remaining i - v - 1 differences, at least one, annihilate it."))),
                DescribeRole.Theorem))));

    private static Formula Apply(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);

    private static Formula Sub(Formula a, Formula b) =>
        new Formula.Binary(a, FormulaBinaryOperator.Subtract, b);

    private static Formula Add(Formula a, Formula b) =>
        new Formula.Binary(a, FormulaBinaryOperator.Add, b);

    private static Formula Paren(Formula f) => Seq(Open, f, Close);

    private static Formula Pow2(Formula e) => new Formula.Power(D(2), Paren(e));

    private static Formula Divides(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.Divides, b);

    private static Formula OrderStatement()
    {
        var n = F.Id("n");
        var c = F.Id("c");
        var d = F.Id("d");
        var i = F.Id("i");
        var k = F.Id("k");
        var u = F.Id("u");
        var x = F.Id("x");
        var y = F.Id("y");
        var toNat = Apply("toNat", c);
        var len = Apply("length", u);
        var sumMap = Seq(y, Mapsto, Sp, Add(y, c));
        var bitMap = Seq(y, Mapsto, Sp, Apply("bit", Add(y, c), i));
        return Disp(new Formula.Aligned([
            Seq(Forall, Sp, n, Sp, InMacro, Sp, F.Id("N"), Comma, Sp, Forall, Sp, c, Sp, InMacro, Sp,
                Apply("BitVec", n), Comma),
            Seq(Open, Forall, Sp, d, Sp, Ge, Sp, D(1), Comma, Sp,
                Open, Forall, Sp, u, Comma, Sp, len, Eq, Add(d, D(1)), Sp, Rightarrow, Sp, Forall, Sp, x, Comma, Sp,
                Apply("xorDiff", sumMap, u, x), Eq, D(0), Close, Sp, Leftrightarrow, Sp,
                Divides(Pow2(Sub(Sub(n, D(1)), d)), toNat), Close, Sp, Land),
            Seq(Open, Forall, Sp, i, Sp, Sp, Lt, Sp, Sp, n, Comma, Sp, Forall, Sp, k, Comma, Sp,
                Open, Forall, Sp, u, Comma, Sp, len, Eq, Add(k, D(1)), Sp, Rightarrow, Sp, Forall, Sp, x, Comma, Sp,
                Apply("bitXorDiff", bitMap, u, x), Eq, F.Id("false"), Close, Sp, Leftrightarrow, Sp,
                D(1), Sp, Le, Sp, k, Sp, Land, Sp, Divides(Pow2(Sub(i, k)), toNat), Close),
        ]));
    }

    private static Formula CubeStatement()
    {
        var n = F.Id("n");
        var c = F.Id("c");
        var v = F.Id("v");
        var i = F.Id("i");
        var big = F.Id("J");
        var x = F.Id("x");
        var y = F.Id("y");
        var toNat = Apply("toNat", c);
        var bitMap = Seq(y, Mapsto, Sp, Apply("bit", Add(y, c), i));
        var range = Apply("rangeFrom", v, Sub(i, v));
        var dirs = Apply("map", F.Id("e"), big);
        return Disp(new Formula.Aligned([
            Seq(Divides(Pow2(v), toNat), Sp, Land, Sp, Neg, Divides(Pow2(Add(v, D(1))), toNat), Sp, Land, Sp,
                v, Sp, Lt, Sp, i, Sp, Lt, Sp, n, Sp, Rightarrow),
            Seq(Open, Forall, Sp, big, Comma, Sp, Apply("Perm", big, range), Sp, Rightarrow, Sp, Forall, Sp, x, Comma, Sp,
                Apply("bitXorDiff", bitMap, dirs, x), Eq, F.Id("true"), Close, Sp, Land),
            Seq(Open, Add(v, D(2)), Sp, Le, Sp, i, Sp, Rightarrow, Sp, Forall, Sp, big, Comma, Sp,
                Apply("length", big), Eq, Sub(i, v), Sp, Land, Sp,
                Neg, Apply("Perm", big, range), Sp, Rightarrow, Sp, Forall, Sp, x, Comma, Sp,
                Apply("bitXorDiff", bitMap, dirs, x), Eq, F.Id("false"), Close),
        ]));
    }
}
