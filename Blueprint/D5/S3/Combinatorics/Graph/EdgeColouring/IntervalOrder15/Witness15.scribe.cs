using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.EdgeColouring.IntervalOrder15;

internal sealed class Witness15Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Witness15.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/lin2026takagi");
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The checker certifies a proposed list of ordered pairs colored with all 23 colors.",
        H("Checking the 92-edge witness"),
        Blocks(
            Node("Edge", "A raw edge triple", "The three natural-number fields give the first endpoint, the second endpoint and the color.", DescribeRole.Definition, AssessedProvenance.FromRepo(Source)),
            Node("edges", "The concrete witness triples", "The list consists of 92 triples. The values agree with the certificate whose CSV has SHA-256 8e2b5e66180933839574f51cb997f9678264c2b9dad3cbe7555ef5a33cc004fe.", DescribeRole.Definition, AssessedProvenance.FromRepo(Source)),
            Node("incidentColors", "Raw incident colors", "Filter the list by equality of either endpoint to the vertex and map the retained triples to their colors.", DescribeRole.Definition, AssessedProvenance.FromRepo(Source)),
            Node("lowerEndpoint", "First colors of the witness spectra", "In vertex order 0 through 14 the first colors are 1, 1, 2, 2, 4, 4, 5, 5, 7, 7, 9, 9, 10, 10, 21.", DescribeRole.Definition, AssessedProvenance.FromRepo(Source)),
            Node("certificateAccepted", "The Boolean checker", "For the supplied triples and interval starts, check the ordered endpoint and palette bounds, absence of duplicate endpoint pairs, all 23 colors, permutation of each incident color list with its consecutive interval, and length 92.", DescribeRole.Definition, AssessedProvenance.FromRepo(Source)),
            Node("Certificate", "The meaning of acceptance", "The fields give endpoint and palette bounds, unique endpoint pairs, palette coverage, distinct incident colors, an exact interval spectrum at each of the fifteen vertices, and list length 92.", DescribeRole.Definition, AssessedProvenance.FromRepo(Source)),
            Node("certificate_sound", "Soundness for supplied lists", "The lists of vertices and colors exhaust their respective finite ranges. Permutation against the corresponding range list proves both properness and exact interval membership.", DescribeRole.Theorem, AssessedProvenance.FromRepo(Source)),
            Node("certificateAccepted_edges", "Acceptance of the concrete edge list", "Kernel reduction checks the supplied witness against the Boolean specification.", DescribeRole.Theorem, AssessedProvenance.FromRepo(Source)))));

    private static DocumentBlock Node(string name, string title, string explanation, DescribeRole role,
        AssessedProvenance provenance) =>
        Describe.Lean(DescribeId.Create("interval-order15-witness15-" + name.Replace('_', '-').Replace('.', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Prefix + name[(name.LastIndexOf('.') + 1)..]), H(title),
            Statement(name),
            provenance, Blocks(Paragraph(Text(explanation))), role);

    private static StatementSource Statement(string name) => name switch
    {
        "certificate_sound" => StatementSource.FromAuthor(Disp(All("data", Call("List", V("Edge")), All("starts", Call("List", N), Imp(Eqn(Call("certificateAccepted", V("data"), V("starts")), V("true")), Call("Certificate", V("data"))))))),
        "certificateAccepted_edges" => StatementSource.FromAuthor(Disp(Eqn(Call("certificateAccepted", V("edges"), V("lowerEndpoint")), V("true")))),
        _ => StatementSource.WithoutFormula(),
    };

    private static Formula V(string name) => FormulaDsl.Id(name);
    private static Formula Call(string name, params Formula[] arguments) =>
        arguments.Length == 0 ? new Formula.NamedConstant(FormulaIdentifier.Create(name))
            : new Formula.Apply(new Formula.NamedConstant(FormulaIdentifier.Create(name)), [.. arguments]);
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Rel(Formula a, FormulaRelationOperator op, Formula b) => new Formula.Relation(a, op, b);
    private static Formula Eqn(Formula a, Formula b) => Rel(a, FormulaRelationOperator.Equal, b);
    private static Formula Par(Formula a) => Seq(Open, a, Close);
    private static Formula Logic(Formula a, FormulaLogicOperator op, Formula b) => new Formula.Logic(Par(a), op, Par(b));
    private static Formula Imp(Formula a, Formula b) => Logic(a, FormulaLogicOperator.Implies, b);
    private static Formula N => Call("Nat");
}
