using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.FiniteGeometry;

internal sealed class JohnsonRaviFifteenShiftMaximumDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/FiniteGeometry/JohnsonRaviFifteenShiftMaximum";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/johnsonravi2026additive");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The sharp ordered additive triple count for fifteen shifts at every residue.",
        H("Johnson–Ravi's fifteen-shift maximum"),
        Blocks(Describe.Lean(
            DescribeId.Create("johnson-ravi-fifteen-shift-maximum"),
            DeclarationHandle.Create(Module + ".result_fifteen"),
            H("The greatest attainable fifteen-shift count"),
            StatementSource.FromAuthor(Disp(ResultFormula())),
            AssessedProvenance.FromRepo(Source),
            Blocks(
                Paragraph(DefinitionDsl.Text(
                    "For natural n at least four and natural t below 3^n, CountTriples(A,B) "
                    + "counts the ordered triples (a,b,b') in A times B times B with a+b=b'. "
                    + "The shift set A has fifteen elements and B has t. Write r for t modulo "
                    + "twenty-seven, with all subtractions taken in the natural numbers. "
                    + "Problem 7.1 asks for this value at positive t and nonzero r. The theorem "
                    + "also gives the maximum at residue zero, including t = 0.")),
                Paragraph(DefinitionDsl.Text(
                    "For fixed B, the overlap of a shift counts the elements of B that it sends "
                    + "back into B. Opposite shifts have equal overlap. Select zero and seven "
                    + "opposite pairs by greedy overlap. The threshold at the seventh pair "
                    + "bounds the score of every fifteen-element shift set.")),
                Paragraph(DefinitionDsl.Text(
                    "Write d for the cyclic distance of r from zero and D for the deficit "
                    + "of the asserted maximum from 15t. The deficit of a single shift is t "
                    + "minus its overlap. If the selected shifts reach rank four by the sixth "
                    + "pair and d is at most four, discard one sign of the seventh pair and "
                    + "apply the fourteen-shift theorem. The discarded sign has deficit at "
                    + "least d by the four-independent-direction small-distance bound, and "
                    + "D exceeds the fourteen-shift deficit by d.")),
                Paragraph(DefinitionDsl.Text(
                    "At distances at least five, let Q be the lower bound on the sum of "
                    + "deficits in four independent directions. If the fourth pair reaches "
                    + "rank four, the next three directions each cost at least the ceiling "
                    + "of Q divided by four. This gives a total deficit of at least twice Q "
                    + "plus six times that ceiling. If the fifth pair reaches rank four, "
                    + "reorder the four earlier pairs by overlap inside their cube. Write E "
                    + "for the sum of their directional deficits, e for the third deficit "
                    + "in this order and f for the fifth deficit. The proof gives E + f "
                    + "at least Q + e, e + f at least the ceiling of Q divided by two, and "
                    + "4f at least Q. The resulting lower bound on 2E + 6f is twice Q plus "
                    + "twice each ceiling. Both bounds meet D at every distance at least five.")),
                Paragraph(DefinitionDsl.Text(
                    "If all shifts lie in a cube, the omitted-shifts estimate supplies D on "
                    + "each affine cube. If the sixth or seventh direction leaves the cube "
                    + "of its predecessors, use the eleven- or thirteen-shift deficit in each "
                    + "of the three cube slices of a four-dimensional fiber. Each transverse "
                    + "score costs at least the difference between the largest and smallest "
                    + "slice occupancies. Charge four scores at the sixth pair, using the "
                    + "greedy ordering to bound the seventh pair, or two scores when only the "
                    + "seventh pair is transverse. Checking all occupancy triples gives D "
                    + "for the seventh pair. For the sixth pair it gives a reduced profile "
                    + "with values 24, 30 and 42 at cyclic distances 2, 3 and 4. Each profile "
                    + "is cyclically subadditive, so the fiber bounds sum to the bound at the "
                    + "global residue. The reduced profile agrees with D at distances at least five.")),
                Paragraph(DefinitionDsl.Text(
                    "For attainment, add both signs of the first-plus-third and "
                    + "second-plus-third coordinate shifts to the eleven-shift cube set. "
                    + "Take whole cube cosets and the initial segment of one residual cube "
                    + "in plane-slice order. Checking the 27 segment sizes verifies the "
                    + "attaining count before lifting the construction to the ambient space."))),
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
            Call("card", A), Sp, Eq, Sp, D(1, 5), Sp, Land, Sp,
            Call("card", B), Sp, Eq, Sp, t, Sp, Land, Sp,
            count, Sp, Eq, Sp, z);
        Formula values = Seq(OpenBrace, z, Sp, Mid, Sp, attainable, CloseBrace);
        Formula scope = Seq(D(4), Sp, Leq, Sp, n, Sp, Land, Sp,
            t, Sp, Lt, Sp, D(3), Caret, n, Sp, Land, Sp,
            r, Sp, Eq, Sp, Call("mod", t, D(2, 7)));
        Formula maximum = Seq(D(1, 5), Open, t, Sp, Minus, Sp, r, Close, Sp,
            Plus, Sp, r, Caret, D(2), Sp, Minus, Sp, D(1, 2),
            Call("max", Seq(r, Sp, Minus, Sp, D(9)), Seq(D(2), r, Sp, Minus, Sp, D(2, 7))));
        return Seq(Forall, Sp, n, Colon, Sp, Nat, Comma, Sp,
            Forall, Sp, t, Colon, Sp, Nat, Comma, Sp,
            Forall, Sp, r, Colon, Sp, Nat, Comma, Sp, scope, Sp, Implies, Sp,
            Call("IsGreatest", values, maximum));
    }
}
