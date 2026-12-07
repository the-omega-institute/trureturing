using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.FiniteGeometry;

internal sealed class JohnsonRaviNineShiftMaximumDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/FiniteGeometry/JohnsonRaviNineShiftMaximum";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/johnsonravi2026additive");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The sharp ordered additive triple count for nine shifts in a ternary vector space.",
        H("Johnson–Ravi's nine-shift maximum"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("johnson-ravi-nine-shift-maximum"),
                DeclarationHandle.Create(Module + ".result_nine"),
                H("The greatest attainable nine-shift count"),
                StatementSource.FromAuthor(Disp(ResultFormula())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(DefinitionDsl.Text(
                        "For every n at least two and natural t < 3^n, the theorem gives the maximum "
                        + "ordered triple count with nine shifts, including t = 0 and t divisible by nine.")),
                    Paragraph(DefinitionDsl.Text(
                        "CountTriples counts the ordered triples (a,b,b') in A times B times B "
                        + "with a+b=b'. The greatest-element assertion includes an attaining pair of "
                        + "sets and the upper bound for every admissible pair.")),
                    Paragraph(DefinitionDsl.Text(
                        "The greedy score selection bounds the original count by zero and four "
                        + "complete opposite pairs. Write e(a) = t - |B ∩ (B-a)| and "
                        + "let E be the sum of e(a) for the four pair representatives. "
                        + "The selected nine shifts have score 9t - 2E.")),
                    Paragraph(DefinitionDsl.Text(
                        "Deleting each representative gives an admissible eight-shift set. "
                        + "The sharp eight-shift theorem bounds its deficit from below by "
                        + "D8(r) = 8r - r² + max(0, r-3, 2r-9), where r = t mod 9. "
                        + "Thus D8(r) + e(a) ≤ 2E for each of the four representatives. "
                        + "Summing yields 4D8(r) ≤ 7E. For every residue r modulo nine, "
                        + "twice the ceiling of 4D8(r)/7 equals r(9-r). "
                        + "This yields the nine-shift upper bound.")),
                    Paragraph(DefinitionDsl.Text(
                        "Take all nine shifts in a two-dimensional plane, whole plane cosets "
                        + "and an arbitrary r-point subset of a further coset. Each full coset "
                        + "contributes nine times its occupancy and the partial coset contributes "
                        + "r squared, giving exact attainment."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("johnson-ravi-nine-residue-deficit"),
                DeclarationHandle.Create(Module + ".deficitNine"),
                H("The nine-shift residue deficit"),
                StatementSource.FromAuthor(Disp(DeficitFormula())),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(DefinitionDsl.Text(
                    "The value of a residue is its least nonnegative representative. "
                    + "The subtraction and multiplication are in the natural numbers."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("johnson-ravi-nine-shift-deficit-bound"),
                DeclarationHandle.Create(Module + ".nine_orderedTriples_add_deficit_le"),
                H("The ordered triple count plus the residue deficit"),
                StatementSource.FromAuthor(Disp(DeficitBoundFormula())),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(DefinitionDsl.Text(
                    "The count is taken over ordered triples (a,b,b') in A times B times B "
                    + "with a+b=b'. The cast of t gives its residue modulo nine."))),
                DescribeRole.Theorem))));

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. arguments]);

    private static Formula Nat => Seq(Mathbb, Grp(F.Id("N")));

    private static Formula ResidueType => Call("ZMod", D(9));

    private static Formula DeficitFormula()
    {
        Formula r = F.Id("r");
        Formula value = Call("val", r);
        return Seq(Forall, Sp, r, Colon, Sp, ResidueType, Comma, Sp,
            Call("deficitNine", r), Sp, Eq, Sp,
            value, Sp, Cdot, Sp, Open, D(9), Sp, Minus, Sp, value, Close);
    }

    private static Formula DeficitBoundFormula()
    {
        Formula n = F.Id("n"), t = F.Id("t"), A = F.Id("A"), B = F.Id("B");
        Formula space = Seq(new Formula.Subscript(Seq(Mathbb, Grp(F.Id("F"))), D(3)), Caret, Grp(n));
        Formula sets = Call("Finset", space);
        Formula residue = Seq(Open, t, Colon, Sp, ResidueType, Close);
        return Seq(Forall, Sp, n, Colon, Sp, Nat, Comma, Sp,
            Forall, Sp, t, Colon, Sp, Nat, Comma, Sp,
            D(2), Sp, Leq, Sp, n, Sp, Implies, Sp,
            t, Sp, Lt, Sp, D(3), Caret, Grp(n), Sp, Implies, Sp,
            Forall, Sp, A, Colon, Sp, sets, Comma, Sp,
            Forall, Sp, B, Colon, Sp, sets, Comma, Sp,
            Call("card", A), Sp, Eq, Sp, D(9), Sp, Implies, Sp,
            Call("card", B), Sp, Eq, Sp, t, Sp, Implies, Sp,
            Call("shiftTripleCount", A, B), Sp, Plus, Sp, Call("deficitNine", residue),
            Sp, Leq, Sp, D(9), Sp, Cdot, Sp, t);
    }

    private static Formula ResultFormula()
    {
        Formula n = F.Id("n"), s = D(9), t = F.Id("t"), r = F.Id("r");
        Formula z = F.Id("z"), A = F.Id("A"), B = F.Id("B");
        Formula space = Seq(new Formula.Subscript(Seq(Mathbb, Grp(F.Id("F"))), D(3)), Caret, Grp(n));
        Formula sets = Call("Finset", space);
        Formula count = Call("CountTriples", A, B);
        Formula attainable = Seq(
            Exists, Sp, A, Colon, Sp, sets, Comma, Sp,
            Exists, Sp, B, Colon, Sp, sets, Comma, Sp,
            Call("card", A), Sp, Eq, Sp, s, Sp, Land, Sp,
            Call("card", B), Sp, Eq, Sp, t, Sp, Land, Sp,
            count, Sp, Eq, Sp, z);
        Formula values = Seq(
            OpenBrace, z, Sp, Mid, Sp, attainable, CloseBrace);
        Formula greatest = Call(
            "IsGreatest", values, Seq(
                s, Sp, Open, t, Sp, Minus, Sp, r, Close, Sp,
                Plus, Sp, r, Caret, D(2)));
        Formula sizeScope = Seq(t, Sp, Lt, Sp, D(3), Caret, n, Sp, Land, Sp,
            r, Sp, Eq, Sp, Call("mod", t, D(9)));
        Formula scope = Seq(D(2), Sp, Leq, Sp, n, Sp, Land, Sp, sizeScope);
        Formula conclusion = Seq(Forall, Sp, t, Colon, Sp, Nat, Comma, Sp,
            Forall, Sp, r, Colon, Sp, Nat, Comma, Sp, scope, Sp, Implies, Sp, greatest);
        return Seq(Forall, Sp, n, Colon, Sp, Nat, Comma, Sp, conclusion);
    }
}
