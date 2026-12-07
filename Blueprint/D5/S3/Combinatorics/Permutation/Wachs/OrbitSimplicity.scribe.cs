using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutation.Wachs;

internal sealed class OrbitSimplicityDocument : IScribeDocumentDefinition
{
    private const string Root = "D5/S3/Combinatorics/Permutation/Wachs/OrbitSimplicity.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/PermutationPatterns/brentisentinelli2024wachs");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Coordinate charts at permutation orbit and cube vertices enumerate the incident one-dimensional faces.",
        H("Incident faces from vertex coordinates"),
        Blocks(
            Paragraph(Text("At the increasing orbit point, suffix sums determine the coefficients "
                + "of the adjacent-swap directions. In the signed orbit the coefficient of the "
                + "smallest-coordinate flip comes from the full sum. The rearrangement inequality "
                + "gives nonnegativity on the hull. The cube chart uses coordinate flips, and "
                + "the product chart joins the two direction families. A chart consists of directions and a linear coordinate map. Each direction is realized by a feasible step from the base point, maps to its standard coordinate vector, and every hull displacement has nonnegative coordinates and expands in those directions. The ordinary chart has one axis for each adjacent swap, the signed chart has one additional axis for the sign flip, and the cube has one per coordinate.")),
            Describe.Lean(DescribeId.Create("vertex-chart-incident-edge-count"),
                DeclarationHandle.Create(Root + "card_edges"), H("Incident edge count"),
                StatementSource.FromAuthor(Disp(CardFormula())), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A SimplicialAt chart C at v in P gives nonnegative coordinates "
                    + "on differences from v and a point along each direction. Setting all but one "
                    + "coordinate to zero gives an incident one-dimensional face. Every incident "
                    + "one-dimensional face lies along one of these axes. Convexity and the face "
                    + "condition force the full axis intersection with P, giving the bijection."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("vertex-chart-affine-dimension"),
                DeclarationHandle.Create(Root + "finrank_direction"), H("Intrinsic dimension of a chart"),
                StatementSource.FromAuthor(Disp(DimensionFormula())), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The chart directions are linearly independent by their coordinate images. "
                    + "The affine-span direction is precisely their linear span, since every hull displacement "
                    + "expands in the directions and each direction is realized by a feasible step."))),
                DescribeRole.Theorem))));

    private static Formula CardFormula() => ChartFormula(false);

    private static Formula DimensionFormula() => ChartFormula(true);

    private static Formula ChartFormula(bool dimension)
    {
        var e = F.Id("E");
        var i = F.Id("I");
        var p = F.Id("P");
        var v = F.Id("v");
        var edge = Call("EdgeAt", p, v);
        var real = Seq(Mathbb, Grp(F.Id("R")));
        var type = F.Id("Type");
        Formula conclusion = dimension
            ? Equal(Call("affdim", p), Call("FintypeCard", i))
            : new Formula.Logic(Call("Finite", edge), FormulaLogicOperator.And,
                Equal(Call("NatCard", edge), Call("FintypeCard", i)));
        Formula implication = dimension ? conclusion :
            new Formula.Logic(Call("Convex", p), FormulaLogicOperator.Implies, conclusion);
        return All("E", type, Seq(
            OpenBracket, Call("AddCommGroup", e), CloseBracket, Sp,
            OpenBracket, Call("Module", real, e), CloseBracket, Sp,
            All("I", type, Seq(
                OpenBracket, Call("Fintype", i), CloseBracket, Sp,
                OpenBracket, Call("DecidableEq", i), CloseBracket, Sp,
                All("P", Call("Set", e), All("v", e,
                    new Formula.Logic(Call("SimplicialAt", p, v, i),
                        FormulaLogicOperator.Implies, Seq(Open, implication, Close))))))));
    }

    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);
}
