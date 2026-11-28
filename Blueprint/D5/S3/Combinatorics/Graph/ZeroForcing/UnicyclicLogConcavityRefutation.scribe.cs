using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.ZeroForcing;

internal sealed class UnicyclicLogConcavityRefutationDocument : IScribeDocumentDefinition
{
    private const string Owner =
        "D5/S3/Combinatorics/Graph/ZeroForcing/UnicyclicLogConcavityRefutation.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Rewriting/mukherjeeray2026connectedv2");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The connected zero forcing polynomial can fail log-concavity on a graph with one cycle.",
        H("Connected zero forcing on a unicyclic graph"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("unicyclic-log-concavity-claim"),
                DeclarationHandle.Create(Owner + "claim"),
                H("Log-concavity for every unicyclic graph"),
                StatementSource.FromAuthor(ClaimFormula()),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "Problem 6.2 of Mukherjee and Ray, arXiv:2611.10985v2, asks whether the connected zero forcing polynomial of a unicyclic graph is always log-concave. Unicyclic means connected and admitting a simple cycle whose undirected edge set equals that of every simple cycle of the graph. The equality identifies rotations and reversals. The coefficient counts initial vertex subsets of the specified size that induce a connected graph and force the entire graph under ordinary zero forcing. The index i represents the center degree i + 1."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("unicyclic-log-concavity-result"),
                DeclarationHandle.Create(Owner + "result"),
                H("A six-cycle with three leaves gives a counterexample"),
                StatementSource.FromAuthor(Disp(new Formula.Not(F.Id("claim")))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Use the cycle 0, 1, 2, 3, 4, 5, 0 and leaves 6 and 7 at vertex 0 and leaf 8 at vertex 3. Every vertex connects to the cycle. Every simple cycle has the same six undirected edges because a leaf cannot lie on a cycle and the remaining graph is exactly the six-cycle.")),
                    Paragraph(Text(
                        "The seven minimal forts are {6,7}, {1,2,4,5}, {1,2,6,8}, {1,2,7,8}, {1,3,5,8}, {4,5,6,8}, and {4,5,7,8}. A fort is a nonempty set in which each outside vertex has zero or at least two neighbors. No legal force can enter a disjoint fort. When the forcing closure is proper, its complement is a disjoint fort by ContingentThreshold.closure_complement_fort. Checking the seven forts and the induced connectivity of the starting subsets gives coefficients 4, 7, and 18 at degrees 4, 5, and 6. At degree 5 the required inequality fails because 49 is less than 72.")),
                    Paragraph(Text(
                        "This resolves the second sentence of Problem 6.2. The general coefficient formula and the fixed-order, fixed-leaf-count extrema are separate questions."))),
                DescribeRole.Theorem)), []));

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);

    private static Formula Par(Formula body) => Seq(Open, body, Close);

    private static Formula All(string name, Formula type, Formula body) =>
        Seq(Forall, Sp, Par(Seq(F.Id(name), Sp, Colon, Sp, type)), Comma, Sp, body);

    private static Formula ClaimFormula()
    {
        Formula vertexType = F.Id("V");
        Formula graph = F.Id("G");
        Formula index = F.Id("i");
        Formula next = new Formula.Binary(index, FormulaBinaryOperator.Add, D(1));
        Formula after = new Formula.Binary(index, FormulaBinaryOperator.Add, D(2));
        Formula left = new Formula.Binary(
            Call("coefficient", graph, index), FormulaBinaryOperator.Multiply,
            Call("coefficient", graph, Par(after)));
        Formula right = new Formula.Power(Call("coefficient", graph, Par(next)), D(2));
        Formula inequality = new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
        Formula body = new Formula.Logic(
            Call("unicyclic", graph), FormulaLogicOperator.Implies,
            Par(All("i", Seq(Mathbb, Grp(F.Id("N"))), inequality)));
        return Disp(All("V", F.Id("Type"),
            Seq(OpenBracket, Call("Fintype", vertexType), CloseBracket, Comma, Sp,
                All("G", Call("SimpleGraph", vertexType), body))));
    }
}
