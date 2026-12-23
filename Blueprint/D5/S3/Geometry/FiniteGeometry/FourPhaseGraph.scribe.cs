using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.FiniteGeometry;

internal sealed class FourPhaseGraphDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/FiniteGeometry/FourPhaseGraph.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The cyclic phase graph with one four-cycle in each coordinate.",
        H("The Four-Phase Coordinate Graph"),
        Blocks(
            Paragraph(Text("Let I be a type of coordinates with decidable equality. "
                + "The vertex space is the set of functions from I to the integers modulo four.")),
            Node("step", "Signed unit step", StepFormula(),
                "A step is supported at its named coordinate. The Boolean sign chooses one or negative one.",
                DescribeRole.Definition),
            Node("graph", "Adjacency by one coordinate step", GraphFormula(),
                "At each vertex the edges change one coordinate by a single signed phase step.",
                DescribeRole.Definition),
            Node("neighbor_count", "The local degree", DegreeFormula(),
                "For this theorem I is finite. Each ordered pair of a coordinate and a sign "
                + "gives a distinct neighbor. "
                + "There are six neighbors when the index type has three elements.",
                DescribeRole.Theorem),
            Node("coordinateSymmetry", "Coordinate symmetry from its three parameters",
                CoordinateSymmetryFormula(),
                "Permute the input coordinates, apply the specified independent reflections, "
                + "then add the translation vector.", DescribeRole.Definition),
            Node("coordinate_symmetry_count", "The three-coordinate symmetry count",
                SymmetryCountFormula(),
                "Evaluate each map at the zero vertex and the positive unit steps to recover its "
                + "translation, permutation and reflections. The count is for these coordinate "
                + "symmetries.", DescribeRole.Theorem),
            Node("ordered_edge_transitive", "Coordinate symmetries act transitively on ordered edges",
                TransitivityFormula(),
                "Permute the changed coordinates to align the two edges. Reflect the signs when "
                + "the directions differ and translate to align the first endpoints. This bijection "
                + "preserves adjacency in both directions.",
                DescribeRole.Theorem))));

    private static DocumentBlock.Describe Node(string name, string title, Formula statement,
        string prose, DescribeRole role) =>
        Describe.Lean(DescribeId.Create("four-phase-" + name.ToLowerInvariant().Replace('_', '-')),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.FromAuthor(Disp(statement)),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(prose))), role);

    private static Formula Index => F.Id("I");
    private static Formula Phase => Seq(F.Id("Z"), Slash, D(4), F.Id("Z"));
    private static Formula Vertices => new Formula.Power(Par(Phase), Index);
    private static Formula Par(Formula t) => Seq(Open, t, Close);
    private static Formula Call(string head, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(head))), [.. args]);
    private static Formula App(Formula fn, params Formula[] args) => new Formula.Apply(fn, [.. args]);
    private static Formula EqTo(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula And(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.And, b);
    private static Formula Iff(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Iff, b);
    private static Formula PlusOf(Formula a, Formula b) => Seq(a, Sp, Plus, Sp, b);
    private static Formula Coord(Formula v, Formula i) => new Formula.Subscript(v, i);
    private static Formula Adj(Formula x, Formula y) => Call("Adj", x, y);
    private static Formula Step(Formula i, Formula sign) => Call("step", i, sign);
    private static Formula Quant(Formula q, Formula v, Formula type, Formula body) =>
        Seq(q, Sp, Par(Seq(v, Sp, Colon, Sp, type)), Comma, Sp, body);

    private static Formula StepFormula()
    {
        Formula i = F.Id("i"), j = F.Id("j"), s = F.Id("s");
        Formula sign = Seq(Call("if", s), Sp, Call("then", D(1)), Sp, Call("else", Seq(Minus, D(1))));
        Formula value = Seq(Call("if", Par(EqTo(i, j))), Sp, Call("then", Par(sign)), Sp,
            Call("else", D(0)));
        return Quant(Forall, i, Index, Quant(Forall, s, F.Id("Bool"), Quant(Forall, j, Index,
            EqTo(App(Step(i, s), j), value))));
    }

    private static Formula GraphFormula()
    {
        Formula x = F.Id("x"), y = F.Id("y"), i = F.Id("i"), s = F.Id("s");
        return Quant(Forall, x, Vertices, Quant(Forall, y, Vertices,
            Iff(Adj(x, y), Par(Quant(Exists, i, Index, Quant(Exists, s, F.Id("Bool"),
                EqTo(y, PlusOf(x, Step(i, s)))))))));
    }

    private static Formula DegreeFormula()
    {
        Formula x = F.Id("x"), y = F.Id("y");
        Formula neighbors = Seq(OpenBrace, y, Sp, Mid, Sp, Adj(x, y), CloseBrace);
        return Quant(Forall, x, Vertices,
            EqTo(Call("card", neighbors), Seq(D(2), Sp, Times, Sp, Call("card", Index))));
    }

    private static Formula CoordinateSymmetryFormula()
    {
        Formula z = F.Id("z"), j = F.Id("j"), t = F.Id("t"), sigma = SigmaLower, flip = F.Id("r");
        Formula map = Call("coordinateSymmetry", sigma, flip, t);
        Formula value = EqTo(Coord(App(map, z), j), CoordinateValue(sigma, flip, t, z, j));
        return Quant(Forall, sigma, Call("Perm", Index),
            Quant(Forall, flip, new Formula.Power(F.Id("Bool"), Index),
                Quant(Forall, t, Vertices, Quant(Forall, z, Vertices, Quant(Forall, j, Index, value)))));
    }

    private static Formula SymmetryCountFormula()
    {
        Formula f = F.Id("f"), t = F.Id("t"), sigma = SigmaLower, flip = F.Id("r");
        Formula threeIndices = Call("Fin", D(3));
        Formula threeVertices = new Formula.Power(Par(Phase), threeIndices);
        Formula witness = Quant(Exists, sigma, Call("Perm", threeIndices),
            Quant(Exists, flip, new Formula.Power(F.Id("Bool"), threeIndices),
            Quant(Exists, t, threeVertices, EqTo(f, Call("coordinateSymmetry", sigma, flip, t)))));
        Formula maps = Seq(OpenBrace, f, Sp, Mid, Sp, witness, CloseBrace);
        return EqTo(Call("card", maps), D(3, 0, 7, 2));
    }

    private static Formula CoordinateValue(Formula sigma, Formula flip, Formula t, Formula z, Formula j)
    {
        Formula coordinate = Coord(z, App(new Formula.Power(sigma, Seq(Minus, D(1))), j));
        Formula reflected = Seq(Call("if", Coord(flip, j)), Sp,
            Call("then", Seq(Minus, coordinate)), Sp, Call("else", coordinate));
        return PlusOf(Coord(t, j), Par(reflected));
    }

    private static Formula TransitivityFormula()
    {
        Formula x = F.Id("x"), y = F.Id("y"), u = F.Id("u"), v = F.Id("v");
        Formula a = F.Id("a"), b = F.Id("b"), z = F.Id("z"), j = F.Id("j");
        Formula f = F.Id("f"), t = F.Id("t"), sigma = SigmaLower, flip = F.Id("r");
        Formula coordinateRule = Quant(Forall, z, Vertices, Quant(Forall, j, Index,
            EqTo(Coord(App(f, z), j), CoordinateValue(sigma, flip, t, z, j))));
        Formula edgeRule = Quant(Forall, a, Vertices, Quant(Forall, b, Vertices,
            Iff(Adj(App(f, a), App(f, b)), Adj(a, b))));
        Formula conclusion = Quant(Exists, sigma, Call("Perm", Index),
            Quant(Exists, flip, new Formula.Power(F.Id("Bool"), Index),
                Quant(Exists, t, Vertices, Quant(Exists, f, Call("Equiv", Vertices, Vertices),
                    And(Par(coordinateRule), And(Par(edgeRule), And(EqTo(App(f, x), u), EqTo(App(f, y), v))))))));
        return Quant(Forall, x, Vertices, Quant(Forall, y, Vertices, Quant(Forall, u, Vertices,
            Quant(Forall, v, Vertices, new Formula.Logic(And(Adj(x, y), Adj(u, v)),
                FormulaLogicOperator.Implies, Par(conclusion))))));
    }
}
