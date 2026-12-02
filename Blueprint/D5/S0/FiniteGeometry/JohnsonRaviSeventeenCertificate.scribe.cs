using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.FiniteGeometry;

internal sealed class JohnsonRaviSeventeenCertificateDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/FiniteGeometry/JohnsonRaviSeventeenCertificate";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A joint bound on horizontal deficit and transverse spread for seventeen shifts.",
        H("The transverse occupancy bound for seventeen shifts"),
        Blocks(Describe.Lean(
            DescribeId.Create("johnson-ravi-seventeen-transverse-occupancy"),
            DeclarationHandle.Create(Module + ".strict_deficit_forces_exceptional"),
            H("A strict deficit forces an exceptional fiber"),
            StatementSource.FromAuthor(Disp(ResultFormula())),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Each fiber has three parallel cubes with occupancies between zero and "
                    + "twenty-seven. Its residue is their sum modulo twenty-seven. Its "
                    + "spread is the maximum occupancy minus the minimum occupancy. Its "
                    + "horizontal bound is the sum of the three cube deficit bounds for "
                    + "the chosen horizontal shift count. The finite index set I may lie "
                    + "in any type. The three occupancy functions are a, b and c. Write R "
                    + "for the sum of the fiber residues, H for the sum of their horizontal "
                    + "bounds and G for the sum of their spreads. Write h for the total "
                    + "horizontal deficit and f for the spread budget. Write d for cyclic "
                    + "distance and Deficit for the seventeen-shift target deficit, "
                    + "17 times the residue representative plus ten times its omitted-shift "
                    + "bound minus its square. Subtraction of natural numbers truncates at "
                    + "zero. Exceptional means that the occupancies form one of the two "
                    + "multisets specified below.")),
                Paragraph(Text(
                    "For each horizontal count, a table gives a lower potential by residue "
                    + "and exact spread up to seven. The local inequalities compare the "
                    + "table with each occupancy triple. The composition inequalities "
                    + "compare an entry at the sum of two residues and spreads with the sum "
                    + "of their entries. Induction on the finite family then bounds its "
                    + "total horizontal deficit from below by the potential at its total "
                    + "residue and spread.")),
                Paragraph(Text(
                    "Apply both budgets and the strict upper threshold to the table "
                    + "entries for both signs of each residue. Only horizontal count seven, "
                    + "cyclic distance six and transverse budget four survive. For the "
                    + "two residues at distance six, the ordinary seven-shift table has "
                    + "potential at most twenty-four among spreads zero through four "
                    + "only at spread three, where it equals twenty-four. The horizontal "
                    + "cap then gives h = 24, and the total spread is G = 3. A second "
                    + "seven-shift table applies when both occupancy multisets {0,3,3} and "
                    + "{24,24,27} are absent. At distance six and spread at most four "
                    + "it gives a horizontal deficit greater than twenty-four. That "
                    + "exceeds the horizontal budget, so some fiber must have one of the "
                    + "two exceptional multisets."))),
            DescribeRole.Theorem))));

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. arguments]);

    private static Formula ResultFormula()
    {
        Formula s = F.Id("s"), q = F.Id("q"), h = F.Id("h"), f = F.Id("f");
        Formula r = F.Id("r"), i = F.Id("i"), indices = F.Id("I");
        Formula distance = Call("d", r);
        Formula profileSizes = Seq(OpenBrace, D(7), Comma, D(9), Comma, D(1, 1),
            Comma, D(1, 3), Comma, D(1, 5), CloseBrace);
        Formula hypotheses = Seq(
            s, Sp, InMacro, Sp, profileSizes, Sp, Land, Sp, F.Id("R"), Sp, Eq, Sp, r, Sp, Land, Sp,
            F.Id("H"), Sp, Leq, Sp, h, Sp, Land, Sp, F.Id("G"), Sp, Leq, Sp, f, Sp, Land, Sp,
            Open, s, Sp, Eq, Sp, D(9), Sp, Implies, Sp, distance, Sp, Leq, Sp, D(6), Close, Sp, Land, Sp,
            q, Sp, Leq, Sp, Call("min", distance, D(9)), Sp, Minus, Sp, D(2), Sp, Land, Sp,
            h, Sp, Leq, Sp, Open, s, Sp, Minus, Sp, D(1), Close, q, Sp, Land, Sp,
            f, Sp, Leq, Sp, q, Sp, Land, Sp,
            h, Sp, Plus, Sp, Open, D(1, 7), Sp, Minus, Sp, s, Close, q,
            Sp, Lt, Sp, Call("Deficit", r));
        Formula conclusion = Seq(
            s, Sp, Eq, Sp, D(7), Sp, Land, Sp, distance, Sp, Eq, Sp, D(6), Sp, Land, Sp,
            q, Sp, Eq, Sp, D(4), Sp, Land, Sp, h, Sp, Eq, Sp, D(2, 4), Sp, Land, Sp,
            F.Id("G"), Sp, Eq, Sp, D(3), Sp, Land, Sp, Exists, Sp, i, Sp, InMacro, Sp, indices, Comma, Sp,
            Call("Exceptional", Call("a", i), Call("b", i), Call("c", i)));
        return Seq(hypotheses, Sp, Implies, Sp, conclusion);
    }
}
