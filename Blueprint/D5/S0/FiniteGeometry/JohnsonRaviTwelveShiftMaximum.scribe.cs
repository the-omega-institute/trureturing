using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.FiniteGeometry;

internal sealed class JohnsonRaviTwelveShiftMaximumDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/FiniteGeometry/JohnsonRaviTwelveShiftMaximum";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/johnsonravi2026additive");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The sharp ordered additive triple count for twelve shifts at every residue.",
        H("Johnson–Ravi's twelve-shift maximum"),
        Blocks(Describe.Lean(
            DescribeId.Create("johnson-ravi-twelve-shift-maximum"),
            DeclarationHandle.Create(Module + ".result_twelve"),
            H("The greatest attainable twelve-shift count"),
            StatementSource.FromAuthor(Disp(ResultFormula())),
            AssessedProvenance.FromRepo(Source),
            Blocks(
                Paragraph(DefinitionDsl.Text(
                    "For natural n at least four and natural t below 3^n, CountTriples(A,B) "
                    + "counts the ordered triples (a,b,b') in A times B times B with a+b=b'. "
                    + "The shift set A has twelve elements and B has t. Write r for t modulo "
                    + "twenty-seven, with all subtractions taken in the natural numbers. "
                    + "The bound and the attaining construction also cover t = 0 and r = 0.")),
                Paragraph(DefinitionDsl.Text(
                    "For fixed B, select five opposite pairs in decreasing order of overlap, "
                    + "starting with the zero shift. Each representative maximizes the score "
                    + "among original shifts still unselected. The sixth representative gives "
                    + "a threshold for comparing any twelve original shifts to the selected "
                    + "eleven together with that last representative.")),
                Paragraph(DefinitionDsl.Text(
                    "If the first four directions span a cube and the fifth is transverse, "
                    + "the last score is at most the fifth score. On each of three horizontal "
                    + "cube slices, the first nine shifts lose at least the larger of the "
                    + "nine-shift deficit and the deficit for three independent directions, "
                    + "counting both signs of each direction. "
                    + "Three times the fifth shift's deficit contributes at least three times "
                    + "the spread of the occupancies. A finite occupancy inequality gives a "
                    + "subadditive residue profile that meets the target outside residues "
                    + "2, 3, 24 and 25.")),
                Paragraph(DefinitionDsl.Text(
                    "At those four residues, the first eleven selected shifts have at least "
                    + "the known eleven-shift deficit. The sixth directional deficit is at "
                    + "least that deficit divided by ten and rounded up. If the first four "
                    + "directions are independent, twice their combined directional deficit "
                    + "and three copies of their rounded-up average give the required bound.")),
                Paragraph(DefinitionDsl.Text(
                    "If the first five directions span a cube, the final representative is "
                    + "either in that cube span or transverse to it. Within the span, each "
                    + "of the fifteen omitted shifts removes at least the common overlap "
                    + "lower bound. In the transverse case, use the eleven-shift deficit on "
                    + "each of three cube slices and add the spread of their occupancies. "
                    + "Subadditivity combines the local residue bounds across affine fibers.")),
                Paragraph(DefinitionDsl.Text(
                    "For attainment, add the sum of the first and third coordinate shifts "
                    + "to the eleven-shift cube construction. Fill whole cube cosets and "
                    + "one residual cube in plane-slice order. The residual score is checked "
                    + "at every residue modulo twenty-seven."))),
            DescribeRole.Theorem))));

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. arguments]);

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
            Call("card", A), Sp, Eq, Sp, D(1, 2), Sp, Land, Sp,
            Call("card", B), Sp, Eq, Sp, t, Sp, Land, Sp,
            count, Sp, Eq, Sp, z);
        Formula values = Seq(OpenBrace, z, Sp, Mid, Sp, attainable, CloseBrace);
        Formula scope = Seq(D(4), Sp, Leq, Sp, n, Sp, Land, Sp,
            t, Sp, Lt, Sp, D(3), Caret, n, Sp, Land, Sp,
            r, Sp, Eq, Sp, Call("mod", t, D(2, 7)));
        Formula maximum = Seq(D(1, 2), Open, t, Sp, Minus, Sp, r, Close, Sp,
            Plus, Sp, r, Caret, D(2), Sp, Minus, Sp, D(1, 5),
            Call("max", Seq(r, Sp, Minus, Sp, D(9)), Seq(D(2), r, Sp, Minus, Sp, D(2, 7))));
        return Seq(Forall, Sp, n, Colon, Sp, Nat, Comma, Sp,
            Forall, Sp, t, Colon, Sp, Nat, Comma, Sp,
            Forall, Sp, r, Colon, Sp, Nat, Comma, Sp, scope, Sp, Implies, Sp,
            Call("IsGreatest", values, maximum));
    }
}
