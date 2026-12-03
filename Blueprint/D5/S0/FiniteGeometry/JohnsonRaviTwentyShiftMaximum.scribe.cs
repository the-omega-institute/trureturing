using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.FiniteGeometry;

internal sealed class JohnsonRaviTwentyShiftMaximumDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/FiniteGeometry/JohnsonRaviTwentyShiftMaximum";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/johnsonravi2026additive");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The sharp ordered additive triple count for twenty shifts at every residue.",
        H("Johnson–Ravi's twenty-shift maximum"),
        Blocks(Describe.Lean(
            DescribeId.Create("johnson-ravi-twenty-shift-maximum"),
            DeclarationHandle.Create(Module + ".result_twenty"),
            H("The greatest attainable twenty-shift count"),
            StatementSource.FromAuthor(Disp(ResultFormula())),
            AssessedProvenance.FromRepo(Source),
            Blocks(
                Paragraph(DefinitionDsl.Text(
                    "For n at least four and natural t below 3^n, CountTriples(A,B) counts "
                    + "ordered triples (a,b,b') in A times B times B with a+b=b'. The set A has "
                    + "twenty shifts and B has t points. Write r for t modulo 27 and use "
                    + "truncated subtraction. The published case has positive t and nonzero r. "
                    + "At residue zero the formula gives 20t.")),
                Paragraph(DefinitionDsl.Text(
                    "For fixed B, choose zero, nine opposite pairs and a last shift in "
                    + "descending order of overlap with B. Deleting any selected shift gives a "
                    + "nineteen-shift instance. In a strict counterexample this bounds each "
                    + "directional loss by min(r,27-r,9) minus one.")),
                Paragraph(DefinitionDsl.Text(
                    "In rank three, the seven omitted cube shifts bound the score. Cyclic "
                    + "subadditivity combines the losses across cosets. For a first transverse "
                    + "step after a nineteen-shift prefix, the corresponding deficit and spread "
                    + "bounds directly exclude a strict violation. For prefix sizes seven, nine, "
                    + "eleven, thirteen, fifteen and seventeen, the occupancy certificate forces "
                    + "one partial four-dimensional fiber. Every selected shift must preserve "
                    + "it. Bounds on horizontal pair mass and matches between slices exclude "
                    + "the remaining occupancy patterns.")),
                Paragraph(DefinitionDsl.Text(
                    "For attainment, use the first twenty cube shifts in base-three order. "
                    + "Each full cube coset contributes twenty times its occupancy. The first r "
                    + "points of a further coset attain the residual contribution."))),
            DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("johnson-ravi-twenty-last-fiber"),
                DeclarationHandle.Create(Module + ".last_fiber"),
                H("Nineteen-prefix deficit in a four-dimensional fiber"),
                StatementSource.FromAuthor(Disp(LastFiberFormula())),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("SliceOccupancy is the cardinality of a cube slice as a finite index below twenty-eight. CubeHorizontal embeds the shift set with zero final coordinate."))),
                DescribeRole.Theorem))));

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. arguments]);

    private static Formula Nat => Seq(Mathbb, Grp(F.Id("N")));

    private static Formula LastFiberFormula()
    {
        Formula d = F.Id("D"), c = F.Id("C");
        Formula cube = F.Id("Cube"), field = F.Id("F");
        Formula O(long z) => Call("SliceOccupancy", c, Num(z));
        return Seq(Forall, Sp, d, Colon, Sp, Call("Finset", cube), Comma, Sp,
            Forall, Sp, c, Colon, Sp, Call("Finset", Seq(cube, Sp, Times, Sp, field)), Comma, Sp,
            Call("card", d), Sp, Eq, Sp, D(1,9), Sp, Implies, Sp,
            Call("LastLocal", O(0), O(1), O(2)), Sp, Leq, Sp, D(1,9), Sp, Cdot, Sp,
            Call("card", c), Sp, Minus, Sp, Call("CountTriples", Call("CubeHorizontal", d), c));
    }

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
            Call("card", A), Sp, Eq, Sp, D(2, 0), Sp, Land, Sp,
            Call("card", B), Sp, Eq, Sp, t, Sp, Land, Sp,
            count, Sp, Eq, Sp, z);
        Formula values = Seq(OpenBrace, z, Sp, Mid, Sp, attainable, CloseBrace);
        Formula scope = Seq(D(4), Sp, Leq, Sp, n, Sp, Land, Sp,
            t, Sp, Lt, Sp, D(3), Caret, n, Sp, Land, Sp,
            r, Sp, Eq, Sp, Call("mod", t, D(2, 7)));
        Formula maximum = Seq(D(2, 0), Open, t, Sp, Minus, Sp, r, Close, Sp,
            Plus, Sp, r, Caret, D(2), Sp, Minus, Sp, D(7),
            Call("max", D(0), Call("max", Seq(r, Sp, Minus, Sp, D(9)),
                Seq(D(2), r, Sp, Minus, Sp, D(2, 7)))));
        return Seq(Forall, Sp, n, Colon, Sp, Nat, Comma, Sp,
            Forall, Sp, t, Colon, Sp, Nat, Comma, Sp,
            Forall, Sp, r, Colon, Sp, Nat, Comma, Sp, scope, Sp, Implies, Sp,
            Call("IsGreatest", values, maximum));
    }
}
