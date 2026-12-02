using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.FiniteGeometry;

internal sealed class JohnsonRaviSevenShiftMaximumDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/FiniteGeometry/JohnsonRaviSevenShiftMaximum";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/johnsonravi2026additive");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The sharp ordered additive triple count for seven shifts in a ternary vector space.",
        H("Johnson–Ravi's seven-shift maximum"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("johnson-ravi-seven-shift-maximum"),
                DeclarationHandle.Create(Module + ".result_seven"),
                H("The greatest attainable seven-shift count"),
                StatementSource.FromAuthor(Disp(ResultFormula())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(DefinitionDsl.Text(
                        "For every n at least two and natural t < 3^n, the theorem gives the maximum "
                        + "ordered triple count with seven shifts, including t = 0 and t divisible by nine.")),
                    Paragraph(DefinitionDsl.Text(
                        "CountTriples counts the ordered triples (a,b,b') in A times B times B "
                        + "with a+b=b'. The greatest-element assertion includes an attaining pair of "
                        + "sets and the upper bound for every admissible pair.")),
                    Paragraph(DefinitionDsl.Text(
                        "The shift scores allow zero and three opposite pairs to dominate any seven "
                        + "shifts. In rank two the nine shift scores sum to the square of the plane "
                        + "occupancy m. Each of the two omitted shifts scores at least max(0,m-3,2m-9).")),
                    Paragraph(DefinitionDsl.Text(
                        "In rank three the five-shift bound applies in each of the three horizontal "
                        + "planes. The two opposite vertical shifts contribute at most twice the sum "
                        + "of the three pairwise minima of the slice occupancies. An inequality on "
                        + "occupancies from zero through nine combines these bounds into the seven-shift "
                        + "deficit.")),
                    Paragraph(DefinitionDsl.Text(
                        "Cyclic subadditivity combines the coset deficits. Complete plane cosets and a "
                        + "partial coset formed from consecutive full rows and one partial row attain "
                        + "the bound. The attaining shifts omit the two opposite vertical shifts, "
                        + "which have equal scores and both attain the minimum omitted score."))),
                DescribeRole.Theorem))));

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. arguments]);

    private static Formula Nat => Seq(Mathbb, Grp(F.Id("N")));

    private static Formula ResultFormula()
    {
        Formula n = F.Id("n"), s = D(7), t = F.Id("t"), r = F.Id("r");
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
                Plus, Sp, r, Caret, D(2), Sp, Minus, Sp,
                D(2), Sp, Times, Sp,
                Max, Sp, Open, D(0), Comma, Sp, r, Sp, Minus, Sp,
                D(3), Comma, Sp, D(2), Sp, Times, Sp, r, Sp, Minus, Sp,
                D(9), Close));
        Formula sizeScope = Seq(t, Sp, Lt, Sp, D(3), Caret, n, Sp, Land, Sp,
            r, Sp, Eq, Sp, Call("mod", t, D(9)));
        Formula scope = Seq(D(2), Sp, Leq, Sp, n, Sp, Land, Sp, sizeScope);
        Formula conclusion = Seq(Forall, Sp, t, Colon, Sp, Nat, Comma, Sp,
            Forall, Sp, r, Colon, Sp, Nat, Comma, Sp, scope, Sp, Implies, Sp, greatest);
        return Seq(Forall, Sp, n, Colon, Sp, Nat, Comma, Sp, conclusion);
    }
}
