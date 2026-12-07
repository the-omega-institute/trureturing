using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.EdgeColouring.IntervalOrder21;

internal sealed class Witness21Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder21/Witness21.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/EdgeLabeling/lin2026takagi");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A checked list of 157 colored edges attains span 34 on 21 vertices.",
        H("A span-34 coloring at order 21"),
        Blocks(
            Describe.Lean(DescribeId.Create("intervalorder21-witness19-edges"),
                DeclarationHandle.Create(Prefix + "edges"), H("The concrete edge list"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The order-19 list has all colors increased by three. The five added edges complete a four-clique on vertices 0, 1, 19 and 20 whose shared edge has color 4."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("intervalorder21-witness19-lowerendpoint"),
                DeclarationHandle.Create(Prefix + "lowerEndpoint"), H("The vertex spectrum starts"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The start list is indexed by vertex labels 0 through 20."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("intervalorder21-witness19-certificateaccepted-edges"),
                DeclarationHandle.Create(Prefix + "certificateAccepted_edges"), H("Acceptance of the attaining list"),
                StatementSource.FromAuthor(Disp(CertificateacceptedEdgesStatement())), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The shared checker returns true on the given edges and starts for order 21, span 34 and count 157."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("intervalorder21-witness19-witness34"),
                DeclarationHandle.Create(Prefix + "witness34"), H("The attaining coloring"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Soundness and the typed builder give a coloring on Fin 21 using all 34 colors. The builder’s subtype certifies that its edge set has cardinality 157."))), DescribeRole.Definition))));

    private static Formula CertificateacceptedEdgesStatement() =>
        Eq(Call("certificateAccepted", Num(21), Num(34), Num(157), V("edges"), V("lowerEndpoint")),
            V("true"));

    private static Formula V(string name) => FormulaDsl.Id(name);
    private static Formula Num(long value) => new Formula.Number(value);
    private static Formula App(Formula f, params Formula[] args) => new Formula.Apply(f, [.. args]);
    private static Formula Call(string name, params Formula[] args) => App(new Formula.NamedConstant(FormulaIdentifier.Create(name)), args);
    private static Formula Eq(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.Equal, b);
}
