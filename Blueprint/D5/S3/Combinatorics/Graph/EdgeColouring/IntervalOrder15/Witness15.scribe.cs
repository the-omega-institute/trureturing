using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.EdgeColouring.IntervalOrder15;

internal sealed class Witness15Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Witness15.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/EdgeLabeling/lin2026takagi");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A checked list of 92 colored edges attains span 23 on 15 vertices.",
        H("A span-23 coloring at order 15"),
        Blocks(
            Describe.Lean(DescribeId.Create("intervalorder15-witness15-edges"),
                DeclarationHandle.Create(Prefix + "edges"), H("The concrete edge list"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The list supplies 92 ordered endpoint pairs and their colors."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("intervalorder15-witness15-lowerendpoint"),
                DeclarationHandle.Create(Prefix + "lowerEndpoint"), H("The vertex spectrum starts"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The start list is indexed by vertex labels 0 through 14."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("intervalorder15-witness15-certificateaccepted-edges"),
                DeclarationHandle.Create(Prefix + "certificateAccepted_edges"), H("Acceptance of the attaining list"),
                StatementSource.FromAuthor(Disp(CertificateacceptedEdgesStatement())), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The shared checker returns true on the given edges and starts for order 15, span 23 and count 92."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("intervalorder15-witness15-witness23"),
                DeclarationHandle.Create(Prefix + "witness23"), H("The attaining coloring"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Soundness and the typed builder give a coloring on Fin 15 using all 23 colors. The builder’s subtype certifies that its edge set has cardinality 92."))), DescribeRole.Definition))));

    private static Formula CertificateacceptedEdgesStatement() =>
        Eq(Call("certificateAccepted", Num(15), Num(23), Num(92), V("edges"), V("lowerEndpoint")),
            V("true"));

    private static Formula V(string name) => FormulaDsl.Id(name);
    private static Formula Num(long value) => new Formula.Number(value);
    private static Formula App(Formula f, params Formula[] args) => new Formula.Apply(f, [.. args]);
    private static Formula Call(string name, params Formula[] args) => App(new Formula.NamedConstant(FormulaIdentifier.Create(name)), args);
    private static Formula Eq(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.Equal, b);
}
