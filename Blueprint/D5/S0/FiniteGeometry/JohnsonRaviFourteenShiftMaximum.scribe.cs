using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.FiniteGeometry;

internal sealed class JohnsonRaviFourteenShiftMaximumDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/FiniteGeometry/JohnsonRaviFourteenShiftMaximum";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/johnsonravi2026additive");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The sharp ordered additive triple count for fourteen shifts at every residue.",
        H("Johnson–Ravi's fourteen-shift maximum"),
        Blocks(Describe.Lean(
            DescribeId.Create("johnson-ravi-fourteen-shift-maximum"),
            DeclarationHandle.Create(Module + ".result_fourteen"),
            H("The greatest attainable fourteen-shift count"),
            StatementSource.FromAuthor(Disp(ResultFormula())),
            AssessedProvenance.FromRepo(Source),
            Blocks(
                Paragraph(DefinitionDsl.Text(
                    "For natural n at least four and natural t below 3^n, CountTriples(A,B) "
                    + "counts the ordered triples (a,b,b') in A times B times B with a+b=b'. "
                    + "The shift set A has fourteen elements and B has t. Write r for t modulo "
                    + "twenty-seven, with all subtractions taken in the natural numbers. "
                    + "Problem 7.1 asks for this value at positive t and nonzero r. The theorem "
                    + "also gives the maximum at residue zero, including t = 0.")),
                Paragraph(DefinitionDsl.Text(
                    "For fixed B, the overlap of a shift counts the elements of B that it sends "
                    + "back into B. Opposite shifts have equal overlap. Choose zero, six opposite "
                    + "pairs and one further shift by greedy overlap. The resulting fourteen "
                    + "shifts have at least the original score.")),
                Paragraph(DefinitionDsl.Text(
                    "The deficit of a direction is the cardinality of B minus its overlap. "
                    + "When the selected shifts span at least four dimensions and the residue "
                    + "is at cyclic distance at most four from zero, the thirteen-shift theorem "
                    + "bounds the first thirteen scores. The last shift has deficit at least "
                    + "that cyclic distance. At distance four, this uses a local bound on four "
                    + "independent directions. The displacements between four points span at "
                    + "most three dimensions, so one coordinate direction has zero overlap. "
                    + "The complement identity transfers the deficit to a seventy-seven-point "
                    + "subset of the same four-dimensional fiber.")),
                Paragraph(DefinitionDsl.Text(
                    "At cyclic distances of at least five, when the fourth or fifth pair first "
                    + "brings the span to rank four, the four-direction deficit bound and the "
                    + "greedy ordering of the overlaps give a lower bound on the total deficit, "
                    + "and a finite comparison at each such residue modulo twenty-seven shows "
                    + "that this meets the required deficit. If the first five pairs span a "
                    + "cube, a sixth transverse pair gives an eleven-shift slice bound plus "
                    + "three transverse scores. If only the last shift is transverse, the "
                    + "corresponding weights are thirteen and one. The occupancy inequalities "
                    + "combine across fibers by subadditivity. If all shifts lie in the cube, "
                    + "the omitted-shifts bound applies.")),
                Paragraph(DefinitionDsl.Text(
                    "For attainment, add the sum of the second and third coordinate shifts to "
                    + "the thirteen-shift cube construction. Take whole cube cosets and the "
                    + "initial segment of one residual cube in plane-slice order. This segment "
                    + "has the required score at every residue."))),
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
            Call("card", A), Sp, Eq, Sp, D(1, 4), Sp, Land, Sp,
            Call("card", B), Sp, Eq, Sp, t, Sp, Land, Sp,
            count, Sp, Eq, Sp, z);
        Formula values = Seq(OpenBrace, z, Sp, Mid, Sp, attainable, CloseBrace);
        Formula scope = Seq(D(4), Sp, Leq, Sp, n, Sp, Land, Sp,
            t, Sp, Lt, Sp, D(3), Caret, n, Sp, Land, Sp,
            r, Sp, Eq, Sp, Call("mod", t, D(2, 7)));
        Formula maximum = Seq(D(1, 4), Open, t, Sp, Minus, Sp, r, Close, Sp,
            Plus, Sp, r, Caret, D(2), Sp, Minus, Sp, D(1, 3),
            Call("max", Seq(r, Sp, Minus, Sp, D(9)), Seq(D(2), r, Sp, Minus, Sp, D(2, 7))));
        return Seq(Forall, Sp, n, Colon, Sp, Nat, Comma, Sp,
            Forall, Sp, t, Colon, Sp, Nat, Comma, Sp,
            Forall, Sp, r, Colon, Sp, Nat, Comma, Sp, scope, Sp, Implies, Sp,
            Call("IsGreatest", values, maximum));
    }
}
