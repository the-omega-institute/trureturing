using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Reliability;

internal sealed class ColumnShellingDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/Reliability/ColumnShelling.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/wuliluolai2026reliability");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Order the spanning independent column sets by colexicographic order. Each independent set lies in the interval belonging to the first basis that contains it.",
        H("Colex shelling of cographic faces"),
        Blocks(
            Node("restriction_subset", "Restriction face",
                "The restriction face of a basis consists of elements whose removal leaves a face in an earlier basis. It is a subset of that basis."),
            Node("first_basis_iff", "First containing basis",
                "For a fixed column basis B, a subset S of B is contained in no earlier basis exactly when it contains the restriction face of B."),
            Node("mem_columnFacets", "Column bases as facets",
                "Membership in the finite set of column facets is equivalent to being an independent spanning set."),
            Node("reliabilityH_coeff_eq_card_restrictions", "Counting normalized coefficients",
                "For a binary basis of simple cycles in a connected finite multigraph, the coefficient of degree n is the number of column bases whose restriction face has size n. Summation over each Boolean face interval leaves the monomial of its restriction face.")),
        []));

    private static DocumentBlock Node(string name, string title, string prose) =>
        Describe.Lean(DescribeId.Create(name.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Owner + name),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
