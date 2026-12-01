using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.FiniteGeometry;

internal sealed class JohnsonRaviEightShiftMaximumDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/FiniteGeometry/JohnsonRaviEightShiftMaximum";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/johnsonravi2026additive");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The sharp ordered additive triple count for eight shifts in a ternary vector space.",
        H("Johnson–Ravi's eight-shift maximum"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("johnson-ravi-eight-shift-maximum"),
                DeclarationHandle.Create(Module + ".result_eight"),
                H("The greatest attainable eight-shift count"),
                StatementSource.FromAuthor(Disp(ResultFormula())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(DefinitionDsl.Text(
                        "For every n at least two and natural t < 3^n, the theorem gives the maximum "
                        + "ordered triple count with eight shifts, including t = 0 and t divisible by nine.")),
                    Paragraph(DefinitionDsl.Text(
                        "CountTriples counts the ordered triples (a,b,b') in A times B times B "
                        + "with a+b=b'. The greatest-element assertion includes an attaining pair of "
                        + "sets and the upper bound for every admissible pair.")),
                    Paragraph(DefinitionDsl.Text(
                        "Zero, three opposite pairs and one additional signed shift bound the "
                        + "score. In rank two the nine shift scores sum to the square of the plane "
                        + "occupancy. The single omitted shift scores at least "
                        + "max(0,m-3,2m-9) at occupancy m.")),
                    Paragraph(DefinitionDsl.Text(
                        "In a mixed rank-three coset, two paired directions preserve three plane "
                        + "slices. The paired transverse shift and the distinct signed shift give "
                        + "weight two to one advancing translation and weight one to another. "
                        + "If adjacent slices both have size one or both have size eight, the two "
                        + "translations cannot both match the entire slice. Otherwise their "
                        + "difference would preserve a singleton or its singleton complement. "
                        + "The resulting penalty of at least one combines with the five-shift "
                        + "slice deficits in the occupancy bound.")),
                    Paragraph(DefinitionDsl.Text(
                        "In rank four, three opposite pairs act within cube slices and the single "
                        + "remaining shift cycles them. The sharp seven-shift theorem bounds each "
                        + "cube. Matching across slices contributes at most the sum of their "
                        + "pairwise minimum occupancies. The resulting deficit is at least the "
                        + "sum of the seven-shift deficits plus the largest occupancy minus the "
                        + "smallest, which dominates the required eight-shift residue deficit.")),
                    Paragraph(DefinitionDsl.Text(
                        "Cyclic subadditivity combines the coset deficits for the upper bound. "
                        + "Full plane cosets and a partial coset of consecutive full rows and one "
                        + "partial row attain it by omitting one vertical shift."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("johnson-ravi-cube-coordinates"),
                DeclarationHandle.Create(Module + ".exists_cube_eight_coordinates"),
                H("Coordinates for three independent shifts"),
                StatementSource.FromAuthor(Disp(CubeCoordinatesFormula())),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(DefinitionDsl.Text(
                    "Ambient(n) is the ternary vector space F^n. Cube is ((F × F) × F), "
                    + "and cubeFirst, cubeSecond and cubeThird are its three unit vectors."))),
                DescribeRole.Theorem))));

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. arguments]);

    private static Formula Nat => Seq(Mathbb, Grp(F.Id("N")));

    private static Formula CubeCoordinatesFormula()
    {
        Formula n = F.Id("n"), field = F.Id("F"), W = F.Id("W"), e = F.Id("e");
        Formula u = F.Id("u"), v = F.Id("v"), w = F.Id("w");
        Formula ambient = Call("Ambient", n);
        Formula directions = Seq(OpenBracket, u, Comma, Sp, v, Comma, Sp, w, CloseBracket);
        Formula independent = Call("LinearIndependent", field, directions);
        Formula cube = Seq(Operatorname, Grp(F.Id("Cube")));
        Formula target = Seq(cube, Sp, Times, Sp, W);
        Formula AxisEquality(Formula vector, string axis) => Seq(
            e, Open, vector, Close, Sp, Eq, Sp, Open,
            Operatorname, Grp(F.Id(axis)), Comma, Sp, D(0), Close);

        return Seq(
            Forall, Sp, n, Colon, Sp, Nat, Comma, Sp,
            Forall, Sp, u, Comma, Sp, v, Comma, Sp, w, Colon, Sp, ambient, Comma, Sp,
            independent, Sp, Implies, Sp,
            Exists, Sp, W, Colon, Sp, Call("Submodule", field, ambient), Comma, Sp,
            Exists, Sp, e, Colon, Sp, Call("LinearEquiv", field, ambient, target), Comma, Sp,
            AxisEquality(u, "cubeFirst"), Sp, Land, Sp,
            AxisEquality(v, "cubeSecond"), Sp, Land, Sp,
            AxisEquality(w, "cubeThird"));
    }

    private static Formula ResultFormula()
    {
        Formula n = F.Id("n"), s = D(8), t = F.Id("t"), r = F.Id("r");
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
