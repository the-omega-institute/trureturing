using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Forts;

internal sealed class MojallalQuestion61ApexDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/Forts/MojallalQuestion61Apex.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/mojallal2026two");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The seventeen-vertex seed carries ten indexed fort inequalities of incidence load at most three.",
        H("The seed graph and its fort certificate"),
        Blocks(
            Node("seed-graph", "D", "Two rooted branches", DescribeRole.Definition,
                "Take two copies of the rooted graph in Section 3.1 and identify their roots. "
                + "Each copy has two arms. In an arm the edges are a–p, a–b, b–c, root–a and root–c. "
                + "The two a vertices within one rooted branch are adjacent. There are seventeen vertices."),
            Node("local-certificate-weight", "local_certificate_weight_lower", "Weight required by the certificate",
                DescribeRole.Theorem,
                "Each entry is a fort of D with at least two vertices. The certificate indexes the four "
                + "U forts of size four, the four V forts of size five and two occurrences of the same "
                + "five-vertex root-and-b fort from Proposition 3.7. A fort is nonempty, and no outside "
                + "vertex has exactly one neighbor in it. "
                + "For a nonnegative real weighting of D that gives each indexed support weight at least one, "
                + "the sum of the ten support weights is at least ten. Interchanging sums counts each vertex at most "
                + "three times. By nonnegativity, the sum is at most three times the total vertex weight."),
            Node("fractional-zero-forcing", "fractionalZeroForcing", "The all-fort objective",
                DescribeRole.Definition,
                "On a finite simple graph take the infimum of total nonnegative real vertex weight among "
                + "weightings that give every fort weight at least one, as in Equation (2.1). The ten indexed "
                + "supports are used to bound this objective on each copy.")),
        []));

    private static DocumentBlock Node(string id, string declaration, string title, DescribeRole role, string prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + declaration), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), role);
}
