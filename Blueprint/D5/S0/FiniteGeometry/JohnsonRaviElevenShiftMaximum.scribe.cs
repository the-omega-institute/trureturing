using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.FiniteGeometry;

internal sealed class JohnsonRaviElevenShiftMaximumDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/FiniteGeometry/JohnsonRaviElevenShiftMaximum";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/johnsonravi2026additive");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The sharp ordered additive triple count for eleven shifts at every residue.",
        H("Johnson–Ravi's eleven-shift maximum"),
        Blocks(Describe.Lean(
            DescribeId.Create("johnson-ravi-eleven-shift-maximum"),
            DeclarationHandle.Create(Module + ".result_eleven"),
            H("The greatest attainable eleven-shift count"),
            StatementSource.FromAuthor(Disp(ResultFormula())),
            AssessedProvenance.FromRepo(Source),
            Blocks(
                Paragraph(DefinitionDsl.Text(
                    "For natural n at least four and natural t below 3^n, maximize the number "
                    + "of ordered triples (a,b,b') in A times B times B with a+b=b', where A "
                    + "has eleven elements and B has t. Write r for t modulo twenty-seven. "
                    + "The displayed subtractions are natural-number subtractions. The result "
                    + "also includes t = 0 and t divisible by twenty-seven.")),
                Paragraph(DefinitionDsl.Text(
                    "For fixed B, bound the score by choosing zero and five opposite pairs, "
                    + "each time maximizing the overlap among the original shifts outside "
                    + "the pairs already chosen. A shift and its negative have the same score. "
                    + "The fifth overlap bounds every unchosen score and is at most each "
                    + "of the first four overlaps.")),
                Paragraph(DefinitionDsl.Text(
                    "When all five directions lie in a three-dimensional span, the sum of "
                    + "all twenty-seven shift scores in a cube of occupancy m is m squared. "
                    + "This includes the case where the first four pairs fill a plane, since "
                    + "the fifth direction then extends that plane to a cube. Each of the "
                    + "sixteen omitted shifts costs at least max(m−9, 2m−27). "
                    + "This follows by counting the union of two and of three translates "
                    + "of the occupied sites, whose pairwise intersections have equal size.")),
                Paragraph(DefinitionDsl.Text(
                    "When the first four pairs span three dimensions and the fifth direction "
                    + "is transverse, use the nine-shift bound in each parallel cube slice. "
                    + "The transverse pair loses at least twice the difference between the "
                    + "largest and smallest slice occupancies. A finite inequality for "
                    + "the three occupancies gives the eleven-shift deficit on that coset.")),
                Paragraph(DefinitionDsl.Text(
                    "When the first four directions are independent, the three independent "
                    + "directions in each cube slice provide their deficit profile. The fourth "
                    + "direction loses at least the spread of the slice occupancies. The "
                    + "resulting four-direction profile and the eleven-shift deficit are "
                    + "subadditive modulo twenty-seven, so their respective local bounds "
                    + "sum over cosets. The fifth directional deficit is at least the "
                    + "rounded-up average of the first four, which gives the required "
                    + "total deficit in the independent case.")),
                Paragraph(DefinitionDsl.Text(
                    "For attainment, take all nine plane shifts and both opposite shifts "
                    + "in a transverse direction. Fill whole cube cosets and use an initial "
                    + "segment in one residual cube, filling its plane slices in order. "
                    + "The residual score attains the displayed formula for every residue."))),
            DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("johnson-ravi-omitted-overlap"),
                DeclarationHandle.Create(Module + ".omittedOverlapMin_le_shiftCount"),
                H("The overlap lower bound for a finite ternary space"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(DefinitionDsl.Text(
                    "In a ternary space of size q, a set of size m meets each translate in at least "
                    + "max(m−q/3, 2m−q) sites. The union of two translates gives the second bound. "
                    + "The union of three translates with equal pairwise overlaps gives the first."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("johnson-ravi-omitted-shift-sum"),
                DeclarationHandle.Create(Module + ".shiftTripleCount_add_omittedOverlapMin_le"),
                H("Subtracting the overlap contributed by omitted shifts"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(DefinitionDsl.Text(
                    "The sum of all overlaps is m². Every omitted shift contributes at least the "
                    + "common overlap lower bound. In a cube, substitute q=27 to recover the bound "
                    + "used by the eleven-shift theorem."))),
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
            Call("card", A), Sp, Eq, Sp, D(1, 1), Sp, Land, Sp,
            Call("card", B), Sp, Eq, Sp, t, Sp, Land, Sp,
            count, Sp, Eq, Sp, z);
        Formula values = Seq(OpenBrace, z, Sp, Mid, Sp, attainable, CloseBrace);
        Formula scope = Seq(D(4), Sp, Leq, Sp, n, Sp, Land, Sp,
            t, Sp, Lt, Sp, D(3), Caret, n, Sp, Land, Sp,
            r, Sp, Eq, Sp, Call("mod", t, D(2, 7)));
        Formula maximum = Seq(D(1, 1), Open, t, Sp, Minus, Sp, r, Close, Sp,
            Plus, Sp, r, Caret, D(2), Sp, Minus, Sp, D(1, 6),
            Call("max", Seq(r, Sp, Minus, Sp, D(9)), Seq(D(2), r, Sp, Minus, Sp, D(2, 7))));
        return Seq(Forall, Sp, n, Colon, Sp, Nat, Comma, Sp,
            Forall, Sp, t, Colon, Sp, Nat, Comma, Sp,
            Forall, Sp, r, Colon, Sp, Nat, Comma, Sp, scope, Sp, Implies, Sp,
            Call("IsGreatest", values, maximum));
    }
}
