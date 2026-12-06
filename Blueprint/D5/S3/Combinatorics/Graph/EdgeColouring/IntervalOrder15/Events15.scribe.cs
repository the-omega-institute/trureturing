using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.EdgeColouring.IntervalOrder15;

internal sealed class Events15Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Events15.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/lin2026takagi");
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The matching-capacity inequalities exclude 24 colors. Truncation extends the bound to every larger palette.",
        H("Event cuts and the upper bound"),
        Blocks(
            Node("noColoring24", "No coloring of span 24", "Each nonempty spectrum contributes an entry and an exit. An empty spectrum contributes two dummy events after the palette, giving 30 ordered events in total. Each even cut 2x has 2b active vertices with b ≤ x and x + b ≤ 15. Between two cuts each change of vertex membership consumes a distinct event. These facts give the triangular constraints on the 24 color coordinates.", DescribeRole.Theorem, AssessedProvenance.FromLiterature(Source)),
            Node("span_le23", "A universal upper bound at order 15", "If an interval edge coloring used at least 24 colors, its truncation to the first 24 colors would give a span-24 coloring on the same vertex carrier.", DescribeRole.Theorem, AssessedProvenance.FromLiterature(Source)))));

    private static DocumentBlock Node(string name, string title, string explanation, DescribeRole role,
        AssessedProvenance provenance) =>
        Describe.Lean(DescribeId.Create("interval-order15-events15-" + name.Replace('_', '-').Replace('.', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Prefix + name[(name.LastIndexOf('.') + 1)..]), H(title),
            Statement(name),
            provenance, Blocks(Paragraph(Text(explanation))), role);

    private static StatementSource Statement(string name) => name switch
    {
        "noColoring24" => StatementSource.FromAuthor(Disp(Call("IsEmpty", Call("Coloring", D(2, 4))))),
        "span_le23" => StatementSource.FromAuthor(Disp(All("s", N, All("G", Call("Coloring", V("s")), Le(V("s"), D(2, 3)))))),
        _ => StatementSource.WithoutFormula(),
    };

    private static Formula V(string name) => FormulaDsl.Id(name);
    private static Formula Call(string name, params Formula[] arguments) =>
        arguments.Length == 0 ? new Formula.NamedConstant(FormulaIdentifier.Create(name))
            : new Formula.Apply(new Formula.NamedConstant(FormulaIdentifier.Create(name)), [.. arguments]);
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Rel(Formula a, FormulaRelationOperator op, Formula b) => new Formula.Relation(a, op, b);
    private static Formula Le(Formula a, Formula b) => Rel(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula N => Call("Nat");
}
