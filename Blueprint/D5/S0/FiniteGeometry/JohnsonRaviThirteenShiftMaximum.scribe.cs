using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.FiniteGeometry;

internal sealed class JohnsonRaviThirteenShiftMaximumDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/FiniteGeometry/JohnsonRaviThirteenShiftMaximum";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/johnsonravi2026additive");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The sharp ordered additive triple count for thirteen shifts at every residue.",
        H("Johnson–Ravi's thirteen-shift maximum"),
        Blocks(Describe.Lean(
            DescribeId.Create("johnson-ravi-thirteen-shift-maximum"),
            DeclarationHandle.Create(Module + ".result_thirteen"),
            H("The greatest attainable thirteen-shift count"),
            StatementSource.FromAuthor(Disp(ResultFormula())),
            AssessedProvenance.FromRepo(Source),
            Blocks(
                Paragraph(DefinitionDsl.Text(
                    "For natural n at least four and natural t below 3^n, CountTriples(A,B) "
                    + "counts the ordered triples (a,b,b') in A times B times B with a+b=b'. "
                    + "The shift set A has thirteen elements and B has t. Write r for t modulo "
                    + "twenty-seven, with all subtractions taken in the natural numbers. "
                    + "The bound and the attaining construction also cover t = 0 and r = 0.")),
                Paragraph(DefinitionDsl.Text(
                    "For fixed B, the overlap of a shift is the number of elements of B "
                    + "that it sends back into B. Opposite shifts have equal overlap. Starting "
                    + "with zero, select six opposite pairs by taking a highest-overlap original "
                    + "shift outside the pairs already selected. Comparing all original scores "
                    + "at the sixth representative's overlap shows that the thirteen selected "
                    + "shifts have at least the original score.")),
                Paragraph(DefinitionDsl.Text(
                    "The deficit of a direction is the number of elements of B minus its overlap. "
                    + "If the first four directions are independent, the four-direction bound "
                    + "controls their total deficit. Each later direction contributes at least "
                    + "the rounded-up average of those four deficits.")),
                Paragraph(DefinitionDsl.Text(
                    "If the first four pairs span a cube and the fifth direction is transverse, "
                    + "choose the first four representatives in decreasing overlap from their "
                    + "symmetric set. Their first two directions and one of the next two "
                    + "span the cube. The four-direction bound controls their deficits together "
                    + "with the fifth deficit, while the nine-shift bound controls the sum "
                    + "over the four cube pairs. These two lower bounds and the ordering of "
                    + "the deficits give the required residue bound.")),
                Paragraph(DefinitionDsl.Text(
                    "If the first five pairs span a cube, a sixth pair within the span leaves "
                    + "fourteen omitted cube shifts, each with a common lower bound on overlap. "
                    + "A transverse sixth pair loses twice the spread of three cube-slice "
                    + "occupancies in addition to the eleven-shift deficit on each slice. "
                    + "The occupancy inequality gives the thirteen-shift deficit locally, "
                    + "and subadditivity combines it across affine fibers.")),
                Paragraph(DefinitionDsl.Text(
                    "For attainment, add both signs of the sum of the first and third "
                    + "coordinate shifts to the eleven-shift cube construction. Fill whole "
                    + "cube cosets and one residual cube in plane-slice order. The initial "
                    + "segment in the residual cube gives the required score at each residue."))),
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
            Call("card", A), Sp, Eq, Sp, D(1, 3), Sp, Land, Sp,
            Call("card", B), Sp, Eq, Sp, t, Sp, Land, Sp,
            count, Sp, Eq, Sp, z);
        Formula values = Seq(OpenBrace, z, Sp, Mid, Sp, attainable, CloseBrace);
        Formula scope = Seq(D(4), Sp, Leq, Sp, n, Sp, Land, Sp,
            t, Sp, Lt, Sp, D(3), Caret, n, Sp, Land, Sp,
            r, Sp, Eq, Sp, Call("mod", t, D(2, 7)));
        Formula maximum = Seq(D(1, 3), Open, t, Sp, Minus, Sp, r, Close, Sp,
            Plus, Sp, r, Caret, D(2), Sp, Minus, Sp, D(1, 4),
            Call("max", Seq(r, Sp, Minus, Sp, D(9)), Seq(D(2), r, Sp, Minus, Sp, D(2, 7))));
        return Seq(Forall, Sp, n, Colon, Sp, Nat, Comma, Sp,
            Forall, Sp, t, Colon, Sp, Nat, Comma, Sp,
            Forall, Sp, r, Colon, Sp, Nat, Comma, Sp, scope, Sp, Implies, Sp,
            Call("IsGreatest", values, maximum));
    }
}
