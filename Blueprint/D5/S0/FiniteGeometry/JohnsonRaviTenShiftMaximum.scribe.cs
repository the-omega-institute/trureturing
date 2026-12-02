using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.FiniteGeometry;

internal sealed class JohnsonRaviTenShiftMaximumDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/FiniteGeometry/JohnsonRaviTenShiftMaximum";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/johnsonravi2026additive");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The sharp ordered additive triple count for ten shifts at residues four and twenty-three.",
        H("Johnson–Ravi's ten-shift maximum at two residues"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("johnson-ravi-ten-shift-maximum"),
                DeclarationHandle.Create(Module + ".result_ten"),
                H("The greatest attainable ten-shift count"),
                StatementSource.FromAuthor(Disp(ResultFormula())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(DefinitionDsl.Text(
                        "For every n at least four and natural t with 0 < t < 3^n and t modulo "
                        + "twenty-seven equal to four or twenty-three, the maximum is 10t − 24. "
                        + "CountTriples counts the ordered triples (a,b,b') in A times B times B "
                        + "with a+b=b'. The greatest-element assertion includes attainment "
                        + "and the upper bound for every admissible pair.")),
                    Paragraph(DefinitionDsl.Text(
                        "Greedy score selection bounds the original count by zero, four opposite "
                        + "pairs, and a fifth signed direction. Each directional deficit is t minus "
                        + "its translation overlap. Deleting the final shift gives nine shifts "
                        + "with deficit at least twenty, by the sharp nine-shift bound at residues "
                        + "four and five modulo nine. If the ten-shift deficit were at most "
                        + "twenty-three, the first two directional deficits would sum to four and "
                        + "the last three would each equal three.")),
                    Paragraph(DefinitionDsl.Text(
                        "For independent directions, the ternary cube bound follows from the "
                        + "two-direction plane profile and the overlaps of consecutive slices. "
                        + "Residue subadditivity combines the cube deficits across cosets. At the "
                        + "two target residues the three directional deficits sum to at least eight. "
                        + "Each triple through the first two greedy directions would have deficit "
                        + "seven, so all ten shifts would lie in their nine-point plane.")),
                    Paragraph(DefinitionDsl.Text(
                        "Use all nine shifts of a plane and one transverse shift in a cube. Fill "
                        + "whole cube cosets and a single partial coset, with four points in the "
                        + "plane or their cube complement. Full cosets contribute ten times their "
                        + "occupancy and the partial coset loses twenty-four. The other residues "
                        + "are outside the scope of this theorem."))),
                DescribeRole.Theorem))));

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. arguments]);

    private static Formula Nat => Seq(Mathbb, Grp(F.Id("N")));

    private static Formula ResultFormula()
    {
        Formula n = F.Id("n"), t = F.Id("t"), r = Call("mod", t, D(2, 7));
        Formula z = F.Id("z"), A = F.Id("A"), B = F.Id("B");
        Formula space = Seq(new Formula.Subscript(Seq(Mathbb, Grp(F.Id("F"))), D(3)), Caret, Grp(n));
        Formula sets = Call("Finset", space);
        Formula count = Call("CountTriples", A, B);
        Formula attainable = Seq(
            Exists, Sp, A, Colon, Sp, sets, Comma, Sp,
            Exists, Sp, B, Colon, Sp, sets, Comma, Sp,
            Call("card", A), Sp, Eq, Sp, D(1, 0), Sp, Land, Sp,
            Call("card", B), Sp, Eq, Sp, t, Sp, Land, Sp,
            count, Sp, Eq, Sp, z);
        Formula values = Seq(OpenBrace, z, Sp, Mid, Sp, attainable, CloseBrace);
        Formula greatest = Call("IsGreatest", values, Seq(D(1, 0), Sp, t, Sp, Minus, Sp, D(2, 4)));
        Formula scope = Seq(
            D(4), Sp, Leq, Sp, n, Sp, Land, Sp,
            D(0), Sp, Lt, Sp, t, Sp, Lt, Sp, D(3), Caret, n, Sp, Land, Sp,
            Open, r, Sp, Eq, Sp, D(4), Sp, Lor, Sp, r, Sp, Eq, Sp, D(2, 3), Close);
        return Seq(Forall, Sp, n, Colon, Sp, Nat, Comma, Sp,
            Forall, Sp, t, Colon, Sp, Nat, Comma, Sp, scope, Sp, Implies, Sp, greatest);
    }
}
