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
        "The sharp ordered additive triple count for ten shifts at every residue.",
        H("Johnson–Ravi's ten-shift maximum"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("johnson-ravi-ten-shift-maximum-all"),
                DeclarationHandle.Create(Module + ".result_ten_all"),
                H("The greatest attainable ten-shift count"),
                StatementSource.FromAuthor(Disp(ResultFormula(allResidues: true))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(DefinitionDsl.Text(
                        "For every n at least four and natural t < 3^n, the theorem gives the "
                        + "maximum ordered triple count with ten shifts. It includes t = 0 and "
                        + "t divisible by twenty-seven. CountTriples counts the ordered triples "
                        + "(a,b,b') in A times B times B with a+b=b'.")),
                    Paragraph(DefinitionDsl.Text(
                        "Choose zero, four opposite pairs in decreasing order of overlap, and a "
                        + "last shift outside those pairs. If E is the sum of the four paired "
                        + "directional deficits and f is the deficit of the last shift, the "
                        + "selected score is 10t − 2E − f and bounds the original score.")),
                    Paragraph(DefinitionDsl.Text(
                        "The nine-shift theorem bounds 2E below by the residue deficit modulo nine. "
                        + "Together with the greedy order, any strict exceedance would force the "
                        + "triples formed by the first two directions and either of the next two "
                        + "to fall below the independent-direction cube profile. The four pairs "
                        + "and zero therefore fill the plane spanned by the first two directions. "
                        + "The final shift is transverse to that plane.")),
                    Paragraph(DefinitionDsl.Text(
                        "Within each affine cube, the nine horizontal shifts contribute the sum "
                        + "of the three slice occupancies squared. The transverse shift contributes "
                        + "at most the sum of the three pairwise minima. The finite occupancy "
                        + "inequality and cyclic subadditivity give the global bound.")),
                    Paragraph(DefinitionDsl.Text(
                        "For attainment, use the nine plane shifts and one transverse shift. "
                        + "Fill whole cube cosets and a residual cube in slice order, taking an "
                        + "initial segment in the last slice. The residual counts attain the "
                        + "formula for each of the twenty-seven residues."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("johnson-ravi-ten-shift-maximum"),
                DeclarationHandle.Create(Module + ".result_ten"),
                H("Residues four and twenty-three"),
                StatementSource.FromAuthor(Disp(ResultFormula(allResidues: false))),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(DefinitionDsl.Text(
                    "At residues four and twenty-three the exact formula simplifies to 10t − 24."))),
                DescribeRole.Theorem))));

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. arguments]);

    private static Formula Nat => Seq(Mathbb, Grp(F.Id("N")));

    private static Formula ResultFormula(bool allResidues)
    {
        Formula n = F.Id("n"), t = F.Id("t"), r = F.Id("r");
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
        Formula residue = Seq(r, Sp, Eq, Sp, Call("mod", t, D(2, 7)));
        Formula dimension = Seq(D(4), Sp, Leq, Sp, n);
        Formula capacity = Seq(t, Sp, Lt, Sp, D(3), Caret, n);
        Formula maximum;
        Formula scope;
        if (allResidues)
        {
            maximum = Seq(D(1, 0), Open, t, Sp, Minus, Sp, r, Close, Sp,
                Plus, Sp, r, Caret, D(2), Sp, Minus, Sp, D(1, 7),
                Call("max", D(0), Seq(r, Sp, Minus, Sp, D(9)), Seq(D(2), r, Sp, Minus, Sp, D(2, 7))));
            scope = Seq(dimension, Sp, Land, Sp, capacity, Sp, Land, Sp, residue);
        }
        else
        {
            maximum = Seq(D(1, 0), Sp, t, Sp, Minus, Sp, D(2, 4));
            scope = Seq(dimension, Sp, Land, Sp, D(0), Sp, Lt, Sp, t, Sp, Land, Sp, capacity,
                Sp, Land, Sp, residue, Sp, Land, Sp,
                Open, r, Sp, Eq, Sp, D(4), Sp, Lor, Sp, r, Sp, Eq, Sp, D(2, 3), Close);
        }
        return Seq(Forall, Sp, n, Colon, Sp, Nat, Comma, Sp,
            Forall, Sp, t, Colon, Sp, Nat, Comma, Sp,
            Forall, Sp, r, Colon, Sp, Nat, Comma, Sp, scope, Sp, Implies, Sp,
            Call("IsGreatest", values, maximum));
    }
}
