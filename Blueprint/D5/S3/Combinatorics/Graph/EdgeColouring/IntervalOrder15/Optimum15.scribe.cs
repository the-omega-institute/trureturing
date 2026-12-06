using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.EdgeColouring.IntervalOrder15;

internal sealed class Optimum15Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Optimum15.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/lin2026takagi");
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The attainable spans of interval edge colorings on 15 vertices have greatest element 23.",
        H("The maximum span at order fifteen"),
        Blocks(
            Node("witness23", "An attaining coloring", "The checker’s endpoint bounds identify every original endpoint with its representative in Fin 15. The pair map preserves all edges and colors, and transports the proven interval spectra to Coloring 23.", DescribeRole.Definition, AssessedProvenance.FromRepo(Source)),
            Node("witness23_edge_count", "The attaining graph has 92 edges", "Distinct endpoint pairs map injectively to the finite typed edge set. Taking the finite set of the mapped list therefore preserves the count of 92.", DescribeRole.Theorem, AssessedProvenance.FromRepo(Source)),
            Node("exactOptimum15", "The exact order-15 optimum", "Lin’s §11, printed page 31, states: “Characterizing which odd orders satisfy M(n) = W*(n) (beginning at n = 15), and determining the remaining non-divisible cases of Mᵣ(n), are natural directions for further work.” The result settles the indicated case n = 15. Every finite simple graph of order 15 can be labeled by Fin 15; sorting each edge’s endpoints gives the formal representation and preserves its color. The witness attains 23 and the checked upper bound applies to every natural span. The classification over odd orders remains open.", DescribeRole.Theorem, AssessedProvenance.FromRepo(Source)))));

    private static DocumentBlock Node(string name, string title, string explanation, DescribeRole role,
        AssessedProvenance provenance) =>
        Describe.Lean(DescribeId.Create("interval-order15-optimum15-" + name.Replace('_', '-').Replace('.', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Prefix + name[(name.LastIndexOf('.') + 1)..]), H(title),
            Statement(name),
            provenance, Blocks(Paragraph(Text(explanation))), role);

    private static Formula ExactStatement()
    {
        var span = FormulaDsl.Id("s");
        var attainable = Seq(OpenBrace, span, Sp, Colon, Sp, Call("Nat"), Sp, Mid, Sp,
            Call("Nonempty", Call("Coloring", span)), CloseBrace);
        return Call("IsGreatest", attainable, D(2, 3));
    }


    private static StatementSource Statement(string name) => name switch
    {
        "witness23" => StatementSource.FromAuthor(Disp(Call("Coloring", D(2, 3)))),
        "witness23_edge_count" => StatementSource.FromAuthor(Disp(Eqn(Call("card", Call("edges", V("witness23"))), D(9, 2)))),
        "exactOptimum15" => StatementSource.FromAuthor(Disp(ExactStatement())),
        _ => StatementSource.WithoutFormula(),
    };

    private static Formula V(string name) => FormulaDsl.Id(name);
    private static Formula Call(string name, params Formula[] arguments) =>
        arguments.Length == 0 ? new Formula.NamedConstant(FormulaIdentifier.Create(name))
            : new Formula.Apply(new Formula.NamedConstant(FormulaIdentifier.Create(name)), [.. arguments]);
    private static Formula Rel(Formula a, FormulaRelationOperator op, Formula b) => new Formula.Relation(a, op, b);
    private static Formula Eqn(Formula a, Formula b) => Rel(a, FormulaRelationOperator.Equal, b);
}
