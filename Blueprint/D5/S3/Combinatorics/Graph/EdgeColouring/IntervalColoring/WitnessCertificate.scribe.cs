using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.EdgeColouring.IntervalColoring;

internal sealed class WitnessCertificateDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/WitnessCertificate.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/EdgeLabeling/lin2026takagi");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A Boolean certificate checker constructs an interval coloring with a specified edge count.",
        H("Checking and interpreting colored edge lists"),
        Blocks(
            Describe.Lean(DescribeId.Create("intervalcoloring-witnesscertificate-witnessedge"),
                DeclarationHandle.Create(Prefix + "WitnessEdge"), H("A colored endpoint triple"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The endpoints and the color are natural numbers."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("intervalcoloring-witnesscertificate-certificateaccepted"),
                DeclarationHandle.Create(Prefix + "certificateAccepted"), H("The Boolean checker"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Check strictly ordered bounded endpoints, palette bounds, distinct endpoint pairs, use of every color, a permutation of the incident colors with the interval determined by each start and list length, and the specified list count."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("intervalcoloring-witnesscertificate-certificate"),
                DeclarationHandle.Create(Prefix + "Certificate"), H("The semantic certificate"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The fields record endpoint and palette bounds, distinct endpoint pairs, color coverage, properness, exact vertex spectra at every natural color and list length."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("intervalcoloring-witnesscertificate-certificate-sound"),
                DeclarationHandle.Create(Prefix + "certificate_sound"), H("Soundness for all lists and starts"),
                StatementSource.FromAuthor(Disp(CertificateSoundStatement())), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Checking all vertices and colors in the finite ranges gives coverage and every incident-list permutation. The target interval is duplicate-free and has exactly the colors specified by its endpoints."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("intervalcoloring-witnesscertificate-tocoloring"),
                DeclarationHandle.Create(Prefix + "toColoring"), H("The typed coloring and its edge count"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The endpoint bounds put each raw pair in Fin n × Fin n. Distinct endpoint pairs make this map injective on the certified list. The corresponding finite set has the checked size, and its color map transports properness and the vertex spectra."))), DescribeRole.Definition))));

    private static Formula CertificateSoundStatement() =>
        All("n", V("Nat"), All("s", V("Nat"), All("count", V("Nat"), All("data", Call("List",
            V("WitnessEdge")), All("starts", Call("List", V("Nat")), Imp(Eq(Call("certificateAccepted",
            V("n"), V("s"), V("count"), V("data"), V("starts")), V("true")), Call("Certificate",
            V("n"), V("s"), V("count"), V("data"), V("starts"))))))));

    private static Formula V(string name) => FormulaDsl.Id(name);
    private static Formula App(Formula f, params Formula[] args) => new Formula.Apply(f, [.. args]);
    private static Formula Call(string name, params Formula[] args) => App(new Formula.NamedConstant(FormulaIdentifier.Create(name)), args);
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Eq(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula Imp(Formula a, Formula b) =>
        new Formula.Logic(Seq(Open, a, Close), FormulaLogicOperator.Implies, Seq(Open, b, Close));
}
