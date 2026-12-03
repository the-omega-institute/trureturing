using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.PowerGraphs;

internal sealed class SilveiraContrerasCompletePowerGraphDocument : IScribeDocumentDefinition
{
    private const string Prefix =
        "D5/S3/Combinatorics/Graph/PowerGraphs/SilveiraContrerasCompletePowerGraph.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGroups/silveiracontreras2026powergraph");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Completeness of the full generalized power graph is equivalent to totality of the normal-subgroup lattice.",
        H("Silveira–Contreras Rojas Problem 3.14"),
        Blocks(
            Describe.Lean(DescribeId.Create("full-power-graph"),
                DeclarationHandle.Create(Prefix + "fullPowerGraph"), H("The full generalized power graph"),
                StatementSource.FromAuthor(Disp(GraphFormula())),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "Every element, including the identity, is a vertex. An edge joins distinct elements when either is an ordered nonempty product of conjugates of the other. The conjugation convention is g⁻¹xg."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("complete-iff-normal-chain"),
                DeclarationHandle.Create(Prefix + "result"), H("Completeness and a chain of normal subgroups"),
                StatementSource.FromAuthor(Disp(ResultFormula())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Problem 3.14 on page 8 asks for all finite groups whose full generalized power graph is complete. For an element x, its singleton normal closure consists exactly of the nonempty ordered products of conjugates of x. Finite order expresses the inverse of each conjugate as a nonnegative power. If a list witness is empty, its product is the identity and a list of orderOf(x) copies of x supplies a nonempty witness, including when x is the identity.")),
                    Paragraph(Text(
                        "A product of conjugates of x gives y exactly when the singleton normal closure of y is contained in that of x. If the normal subgroups form a chain, the singleton closures of any distinct pair are comparable, so the pair is adjacent. If two normal subgroups are incomparable, choose an element from each set difference. The singleton closures are contained in their respective normal subgroups, which excludes both edge directions."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("silveira-contreras-2026-complete-powergraph"),
                    ResolutionKind.Proved)))));

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula ExistsIn(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), type, body);
    private static Formula Rel(Formula left, FormulaRelationOperator op, Formula right) =>
        new Formula.Relation(left, op, right);
    private static Formula Logic(Formula left, FormulaLogicOperator op, Formula right) =>
        new Formula.Logic(left, op, right);
    private static Formula Par(Formula body) => Seq(Open, body, Close);
    private static Formula GroupInstance(Formula g) => Seq(OpenBracket, Call("Group", g), CloseBracket);

    private static Formula Product(Formula carrier, Formula x, Formula y)
    {
        Formula list = F.Id("l"), z = F.Id("z"), g = F.Id("g");
        Formula conjugate = Seq(g, Caret, Grp(Minus, D(1)), Sp, x, Sp, g);
        Formula factor = ExistsIn("g", carrier, Rel(conjugate, FormulaRelationOperator.Equal, z));
        Formula factors = All("z", carrier, Logic(Seq(z, Sp, InMacro, Sp, list),
            FormulaLogicOperator.Implies, factor));
        Formula nonempty = Rel(list, FormulaRelationOperator.NotEqual, Seq(OpenBracket, CloseBracket));
        Formula product = Rel(Call("prod", list), FormulaRelationOperator.Equal, y);
        return ExistsIn("l", Call("List", carrier), Logic(nonempty, FormulaLogicOperator.And,
            Logic(Par(factors), FormulaLogicOperator.And, product)));
    }

    private static Formula GraphFormula()
    {
        Formula g = F.Id("G"), x = F.Id("x"), y = F.Id("y");
        Formula distinct = Rel(x, FormulaRelationOperator.NotEqual, y);
        Formula directions = Logic(Par(Product(g, x, y)), FormulaLogicOperator.Or, Par(Product(g, y, x)));
        Formula adj = Seq(Call("fullPowerGraph", g), Dot, Call("Adj", x, y));
        return All("G", F.Id("Type"), Seq(GroupInstance(g), Sp,
            All("x", g, All("y", g, Logic(adj, FormulaLogicOperator.Iff,
                Logic(distinct, FormulaLogicOperator.And, Par(directions)))))));
    }

    private static Formula ResultFormula()
    {
        Formula g = F.Id("G"), n = F.Id("N"), m = F.Id("M");
        Formula subgroup = Call("Subgroup", g);
        Formula comparable = Logic(Seq(n, Sp, Subseteq, Sp, m), FormulaLogicOperator.Or,
            Seq(m, Sp, Subseteq, Sp, n));
        Formula chain = All("N", subgroup, All("M", subgroup,
            Logic(Call("Normal", n), FormulaLogicOperator.Implies,
                Logic(Call("Normal", m), FormulaLogicOperator.Implies, Par(comparable)))));
        Formula complete = Rel(Call("fullPowerGraph", g), FormulaRelationOperator.Equal,
            Call("completeGraph", g));
        return All("G", F.Id("Type"), Seq(GroupInstance(g), Sp,
            OpenBracket, Call("Finite", g), CloseBracket, Sp,
            Logic(complete, FormulaLogicOperator.Iff, Par(chain))));
    }
}
