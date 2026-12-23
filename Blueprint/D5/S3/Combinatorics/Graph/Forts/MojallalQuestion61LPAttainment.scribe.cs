using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Forts;

internal sealed class MojallalQuestion61LPAttainmentDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/mojallal2026two");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The all-fort fractional zero forcing infimum is an attained minimum on every finite simple graph.",
        H("Attainment of the fractional fort-cover objective"),
        Blocks(
            Describe.Lean(DescribeId.Create("fractional-zero-forcing-attained"),
                DeclarationHandle.Create(
                    "D5/S3/Combinatorics/Graph/Forts/MojallalQuestion61LPAttainment.fractionalZeroForcing_attained"),
                H("A feasible weighting attains the infimum"), StatementSource.FromAuthor(Disp(Attainment())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For a finite simple graph with decidable vertex equality and adjacency, "
                        + "feasibility requires nonnegative real weights and total weight at least one on "
                        + "every fort. All-one weights are feasible because forts are nonempty. The feasible "
                        + "sublevel at the all-one cost N, the number of vertices, is closed by continuity "
                        + "of the coordinates and sums. Nonnegativity places it in the compact cube "
                        + "with each coordinate between zero and N.")),
                    Paragraph(Text("The continuous total weight has a minimum on that nonempty sublevel. "
                        + "Every feasible weight outside it has greater cost. The resulting global optimum "
                        + "is the infimum in Lean and the minimum in Equation (2.1)."))),
                DescribeRole.Theorem)),
        []));

    private static Formula Attainment()
    {
        Formula vertices = F.Id("V"), graph = F.Id("G"), weight = F.Id("w"), vertex = F.Id("v");
        Formula real = Seq(Mathbb, Grp(F.Id("R")));
        Formula cost = Seq(Sum, Underscore, Grp(Seq(vertex, Sp, Colon, Sp, vertices)), Sp, Call("w", vertex));
        Formula optimum = new Formula.Relation(cost, FormulaRelationOperator.Equal,
            Call("fractionalZeroForcing", graph));
        Formula result = new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create("w"),
            new Formula.TypeArrow(vertices, real),
            new Formula.Logic(Call("FeasibleWeight", graph, weight), FormulaLogicOperator.And, optimum));
        return All("V", F.Id("Type"), Instance(Call("Fintype", vertices),
            Instance(Call("DecidableEq", vertices), All("G", Call("SimpleGraph", vertices),
                Instance(Call("DecidableRel", Call("Adj", graph)), result)))));
    }

    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);

    private static Formula Instance(Formula type, Formula body) =>
        Seq(OpenBracket, type, CloseBracket, Comma, Sp, body);
}
