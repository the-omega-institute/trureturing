using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.FiniteGeometry;

internal sealed class JohnsonRaviEighteenShiftMaximumDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/FiniteGeometry/JohnsonRaviEighteenShiftMaximum";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/johnsonravi2026additive");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The sharp ordered additive triple count for eighteen shifts at every residue.",
        H("Johnson–Ravi's eighteen-shift maximum"),
        Blocks(Describe.Lean(
            DescribeId.Create("johnson-ravi-eighteen-shift-maximum"),
            DeclarationHandle.Create(Module + ".result_eighteen"),
            H("The greatest attainable eighteen-shift count"),
            StatementSource.FromAuthor(Disp(ResultFormula())),
            AssessedProvenance.FromRepo(Source),
            Blocks(
                Paragraph(DefinitionDsl.Text(
                    "For n at least four and natural t below 3^n, CountTriples(A,B) counts "
                    + "ordered triples (a,b,b') in A times B times B with a+b=b'. The set A has "
                    + "eighteen shifts and B has t points. Write r for t modulo 27 and use "
                    + "truncated subtraction. The published case has positive t and nonzero r. "
                    + "At residue zero the formula gives 18t.")),
                Paragraph(DefinitionDsl.Text(
                    "For fixed B, use zero, eight greedy opposite pairs and one best remaining "
                    + "shift. The seventeen-shift bound shows that a strict counterexample must "
                    + "lose fewer than min(r,27-r,9) points in the last shift. A three-dimensional "
                    + "span is handled by the nine omitted cube shifts and cyclic subadditivity "
                    + "across its affine cosets.")),
                Paragraph(DefinitionDsl.Text(
                    "At the first departure from rank three, the preceding symmetric shift "
                    + "set has size 7, 9, 11, 13, 15 or 17. With q the departing shift deficit, "
                    + "the sum of the three-slice spreads is at most q, each horizontal "
                    + "direction in each fiber loses at most q points, and the total "
                    + "horizontal deficit is at most (s-1)q for prefix size s.")),
                Paragraph(DefinitionDsl.Text(
                    "The strengthened nine-shift cube bound uses either three directions "
                    + "in a plane or four independent triples of directions. The cap-three "
                    + "and cap-four seven-shift exceptions use the support of saturated "
                    + "three-point slices. In the cap-eight eleven-shift case, saturation "
                    + "forces the two singleton slices and the nine-point slice into a "
                    + "difference-set constraint incompatible with the spanning shift set "
                    + "and the directional caps. The joint occupancy inequalities then "
                    + "exclude every strict deficit at either sign of each residue.")),
                Paragraph(DefinitionDsl.Text(
                    "For attainment, the first eighteen cube shifts in base-three order "
                    + "give 18 times the occupancy on full cube cosets. The first r points "
                    + "of one further coset attain the residual contribution."))),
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
            Call("card", A), Sp, Eq, Sp, D(1, 8), Sp, Land, Sp,
            Call("card", B), Sp, Eq, Sp, t, Sp, Land, Sp,
            count, Sp, Eq, Sp, z);
        Formula values = Seq(OpenBrace, z, Sp, Mid, Sp, attainable, CloseBrace);
        Formula scope = Seq(D(4), Sp, Leq, Sp, n, Sp, Land, Sp,
            t, Sp, Lt, Sp, D(3), Caret, n, Sp, Land, Sp,
            r, Sp, Eq, Sp, Call("mod", t, D(2, 7)));
        Formula maximum = Seq(D(1, 8), Open, t, Sp, Minus, Sp, r, Close, Sp,
            Plus, Sp, r, Caret, D(2), Sp, Minus, Sp, D(9),
            Call("max", Seq(r, Sp, Minus, Sp, D(9)), Seq(D(2), r, Sp, Minus, Sp, D(2, 7))));
        return Seq(Forall, Sp, n, Colon, Sp, Nat, Comma, Sp,
            Forall, Sp, t, Colon, Sp, Nat, Comma, Sp,
            Forall, Sp, r, Colon, Sp, Nat, Comma, Sp, scope, Sp, Implies, Sp,
            Call("IsGreatest", values, maximum));
    }
}
