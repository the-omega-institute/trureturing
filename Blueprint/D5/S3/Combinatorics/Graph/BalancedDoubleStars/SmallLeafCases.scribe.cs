using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.BalancedDoubleStars;

internal sealed class SmallLeafCasesDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/BalancedDoubleStars/SmallLeafCases.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/GraphInvariants/khamsehsafareh2026doublestars");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Spanning color-omitting balanced double stars on four and six vertices.",
        H("One and two leaves at each center"),
        Blocks(
            Case("balanced-double-star-one-leaf", "has_spanning_copy_one", "The four-vertex path",
                D(1), "In an avoiding coloring every color has positive degree at every vertex. "
                + "On four vertices the three degrees sum to three, so each color is a perfect matching. "
                + "Two vertices from different edges of a matching satisfy the criterion for omitting it."),
            Case("balanced-double-star-two-leaves", "has_spanning_copy_two", "Two leaves at each center",
                D(2), "A color of degree one at a vertex forces all vertices of degree at most two "
                + "in that color into the closed neighborhood of its sole neighbor. At most three vertices "
                + "can have degree at most two there. A vertex of degree at least three in this color has "
                + "degree one in both other colors. The resulting three disjoint sets of vertices with "
                + "degree at least three would require at least nine vertices in the six-vertex host."))));

    private static DocumentBlock Case(string id, string declaration, string title, Formula leaves, string prose)
    {
        var chi = F.Id("chi");
        return Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration), H(title),
            StatementSource.FromAuthor(Disp(new Formula.Bind(FormulaQuantifier.ForAll,
                FormulaIdentifier.Create("chi"), Call("Coloring", leaves), Call("HasSpanningCopy", chi)))),
            AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
    }

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);
}
