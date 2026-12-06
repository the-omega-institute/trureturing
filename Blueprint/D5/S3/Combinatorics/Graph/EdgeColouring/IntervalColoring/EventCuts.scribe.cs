using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.EdgeColouring.IntervalColoring;

internal sealed class EventCutsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/EventCuts.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/EdgeLabeling/lin2026takagi");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Entry and exit events of the vertex spectra give a cut profile of the same order and span.",
        H("Even event cuts and triangular profiles"),
        Blocks(
            Describe.Lean(DescribeId.Create("intervalcoloring-eventcuts-exists-cut-profile"),
                DeclarationHandle.Create(Prefix + "exists_cut_profile"), H("A cut profile for every interval coloring"),
                StatementSource.FromAuthor(Disp(ExistsCutProfileStatement())), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("Rank two events per vertex by time and then by vertex and event kind. Empty spectra have entry and exit times span + 1 and span + 2. Every color prefix includes all events at that time. Its length is even because the active vertices are matching endpoints. Between two even cuts, every changed vertex uses a distinct intervening event. This gives the symmetric-difference bound for the matching capacity inequality. The zero-active cut has no color coordinate."))), DescribeRole.Theorem))));

    private static Formula ExistsCutProfileStatement() =>
        All("n", V("Nat"), All("s", V("Nat"), All("G", Call("Coloring", V("n"), V("s")),
            Ex("coord", Arrow(Call("Fin", V("s")), V("Nat")), Call("IsCutProfile",
            V("n"), V("coord"))))));

    private static Formula V(string name) => FormulaDsl.Id(name);
    private static Formula App(Formula f, params Formula[] args) => new Formula.Apply(f, [.. args]);
    private static Formula Call(string name, params Formula[] args) => App(new Formula.NamedConstant(FormulaIdentifier.Create(name)), args);
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Ex(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), type, body);
    private static Formula Arrow(Formula a, Formula b) => new Formula.TypeArrow(a, b);
}
