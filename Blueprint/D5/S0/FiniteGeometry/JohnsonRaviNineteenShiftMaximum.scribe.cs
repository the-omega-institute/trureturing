using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.FiniteGeometry;

internal sealed class JohnsonRaviNineteenShiftMaximumDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/FiniteGeometry/JohnsonRaviNineteenShiftMaximum";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/johnsonravi2026additive");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The sharp ordered additive triple count for nineteen shifts at every residue.",
        H("Johnson–Ravi's nineteen-shift maximum"),
        Blocks(Describe.Lean(
            DescribeId.Create("johnson-ravi-nineteen-shift-maximum"),
            DeclarationHandle.Create(Module + ".result_nineteen"),
            H("The greatest attainable nineteen-shift count"),
            StatementSource.FromAuthor(Disp(ResultFormula())),
            AssessedProvenance.FromRepo(Source),
            Blocks(
                Paragraph(DefinitionDsl.Text(
                    "For n at least four and natural t below 3^n, CountTriples(A,B) counts "
                    + "ordered triples (a,b,b') in A times B times B with a+b=b'. The set A has "
                    + "nineteen shifts and B has t points. Write r for t modulo 27 and use "
                    + "truncated subtraction. The published case has positive t and nonzero r. "
                    + "At residue zero the formula gives 19t.")),
                Paragraph(DefinitionDsl.Text(
                    "For fixed B, use zero and nine opposite pairs selected in descending "
                    + "overlap order. The first eight pairs and zero obey the seventeen-shift "
                    + "bound. Both the deficit of the nineteen selected shifts and the target "
                    + "deficit are even. In a strict counterexample the ninth direction loses "
                    + "fewer than min(r,27-r,9) points.")),
                Paragraph(DefinitionDsl.Text(
                    "If all shifts lie in a three-dimensional span, bound the score by the "
                    + "eight omitted cube shifts and combine the deficits of its affine cosets "
                    + "by cyclic subadditivity. Otherwise split at the first departure from "
                    + "rank three. Its directional deficit q bounds the sum of the three-slice "
                    + "spreads. The leading s shifts have horizontal deficit at most (s-1)q. "
                    + "The joint occupancy bound then excludes a strict nineteen-shift deficit.")),
                Paragraph(DefinitionDsl.Text(
                    "For attainment, use the first nineteen cube shifts in base-three order. "
                    + "Each full cube coset contributes 19 times its occupancy. The first r "
                    + "points of a further coset attain the residual contribution."))),
            DescribeRole.Theorem))));

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. arguments]);

    private static Formula Parenthesized(Formula value) => Seq(Open, value, Close);

    private static Formula Nat => Seq(Mathbb, Grp(F.Id("N")));

    private static Formula ResultFormula()
    {
        Formula n = F.Id("n"), t = F.Id("t"), r = F.Id("r");
        Formula z = F.Id("z"), A = F.Id("A"), B = F.Id("B");
        Formula space = Seq(new Formula.Subscript(Seq(Mathbb, Grp(F.Id("F"))), D(3)), Caret, Grp(n));
        Formula sets = Call("Finset", space);
        Formula count = Call("CountTriples", A, B);
        Formula attainable = Seq(
            Exists, Sp, A, Colon, Sp, sets, Comma, Sp,
            Exists, Sp, B, Colon, Sp, sets, Comma, Sp,
            Call("card", A), Sp, Eq, Sp, D(1, 9), Sp, Land, Sp,
            Call("card", B), Sp, Eq, Sp, t, Sp, Land, Sp,
            count, Sp, Eq, Sp, z);
        Formula values = Seq(OpenBrace, z, Sp, Mid, Sp, attainable, CloseBrace);
        Formula scope = Seq(D(4), Sp, Leq, Sp, n, Sp, Land, Sp,
            t, Sp, Lt, Sp, D(3), Caret, n, Sp, Land, Sp,
            r, Sp, Eq, Sp, Call("mod", t, D(2, 7)));
        Formula maximum = Seq(D(1, 9), Parenthesized(Seq(t, Sp, Minus, Sp, r)), Sp,
            Plus, Sp, r, Caret, D(2), Sp, Minus, Sp, D(8),
            Call("max", D(0), Call("max", Seq(r, Sp, Minus, Sp, D(9)),
                Seq(D(2), r, Sp, Minus, Sp, D(2, 7)))));
        return Seq(Forall, Sp, n, Colon, Sp, Nat, Comma, Sp,
            Forall, Sp, t, Colon, Sp, Nat, Comma, Sp,
            Forall, Sp, r, Colon, Sp, Nat, Comma, Sp, scope, Sp, Implies, Sp,
            Call("IsGreatest", values, maximum));
    }
}
