using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.FiniteGeometry;

internal sealed class JohnsonRaviTwentyOneShiftMaximumDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/FiniteGeometry/JohnsonRaviTwentyOneShiftMaximum";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/johnsonravi2026additive");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The sharp ordered additive triple count for twenty-one shifts at every residue.",
        H("Johnson–Ravi's twenty-one-shift maximum"),
        Blocks(Describe.Lean(
            DescribeId.Create("johnson-ravi-twenty-one-cube-upper"),
            DeclarationHandle.Create(Module + ".cube_upper"),
            H("The upper bound on one cube"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(DefinitionDsl.Text(
                "For finite subsets D and C of the three-dimensional ternary cube with D of size 21, "
                + "the ordered additive triple count for D and C plus the twenty-one-shift deficit "
                + "at the residue of the size of C modulo 27 is at most 21 times the size of C. "
                + "The bound uses the six omitted cube shifts."))),
            DescribeRole.Theorem),
        Describe.Lean(
            DescribeId.Create("johnson-ravi-twenty-one-shift-maximum"),
            DeclarationHandle.Create(Module + ".result_twentyone"),
            H("The greatest attainable twenty-one-shift count"),
            StatementSource.FromAuthor(Disp(ResultFormula())),
            AssessedProvenance.FromRepo(Source),
            Blocks(
                Paragraph(DefinitionDsl.Text(
                    "For n at least four and natural t below 3^n, CountTriples(A,B) counts "
                    + "ordered triples (a,b,b') in A times B times B with a+b=b'. The set A has "
                    + "twenty-one shifts and B has t points. Write r for t modulo 27 and use "
                    + "truncated subtraction. The published case has positive t and nonzero r. "
                    + "At residue zero the formula gives 21t.")),
                Paragraph(DefinitionDsl.Text(
                    "For fixed B, choose zero, ten opposite pairs in "
                    + "descending order of overlap with B. Deleting any selected shift gives a "
                    + "twenty-shift instance. In a strict counterexample this bounds each "
                    + "directional loss by min(r,27-r,9) minus two.")),
                Paragraph(DefinitionDsl.Text(
                    "In rank three, the six omitted cube shifts bound the score. Cyclic "
                    + "subadditivity combines the losses across cosets. For a first transverse "
                    + "step after a nineteen-shift prefix, the corresponding deficit and spread "
                    + "bounds directly exclude a strict violation. For prefix sizes seven, nine, "
                    + "eleven, thirteen, fifteen and seventeen, the occupancy certificate forces "
                    + "one partial four-dimensional fiber. Every selected shift must preserve "
                    + "it. Bounds on horizontal pair mass and matches between slices exclude "
                    + "the remaining occupancy patterns.")),
                Paragraph(DefinitionDsl.Text(
                    "For attainment, use the first twenty-one cube shifts in base-three order. "
                    + "Each full cube coset contributes twenty-one times its occupancy. The first r "
                    + "points of a further coset attain the residual contribution."))),
            DescribeRole.Theorem))));

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. arguments]);

    private static Formula Parenthesized(Formula body) => Seq(Open, body, Close);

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
            Call("card", A), Sp, Eq, Sp, D(2, 1), Sp, Land, Sp,
            Call("card", B), Sp, Eq, Sp, t, Sp, Land, Sp,
            count, Sp, Eq, Sp, z);
        Formula values = Seq(OpenBrace, z, Sp, Mid, Sp, attainable, CloseBrace);
        Formula scope = Seq(D(4), Sp, Leq, Sp, n, Sp, Land, Sp,
            t, Sp, Lt, Sp, D(3), Caret, n, Sp, Land, Sp,
            r, Sp, Eq, Sp, Call("mod", t, D(2, 7)));
        Formula maximum = Seq(D(2, 1), Parenthesized(Seq(t, Sp, Minus, Sp, r)), Sp,
            Plus, Sp, r, Caret, D(2), Sp, Minus, Sp, D(6),
            Call("max", D(0), Call("max", Seq(r, Sp, Minus, Sp, D(9)),
                Seq(D(2), r, Sp, Minus, Sp, D(2, 7)))));
        return Seq(Forall, Sp, n, Colon, Sp, Nat, Comma, Sp,
            Forall, Sp, t, Colon, Sp, Nat, Comma, Sp,
            Forall, Sp, r, Colon, Sp, Nat, Comma, Sp, scope, Sp, Implies, Sp,
            Call("IsGreatest", values, maximum));
    }
}
