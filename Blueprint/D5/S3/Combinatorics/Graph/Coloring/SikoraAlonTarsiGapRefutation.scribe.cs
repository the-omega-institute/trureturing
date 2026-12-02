using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Coloring;

internal sealed class SikoraAlonTarsiGapRefutationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Coloring/SikoraAlonTarsiGapRefutation.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/Algebra/sikora2026alon");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The clipped collapse has unbounded error at chromatic number two.",
        H("Sikora's Question 9.2"),
        Blocks(
            Describe.Lean(DescribeId.Create("claim"), DeclarationHandle.Create(Prefix + "claim"),
                H("A uniform gap bound at chromatic number two"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text(
                        "There is a single natural number B such that, for every finite simple graph of " +
                        "chromatic number two, the absolute value of f minus the maximum of (AT(M) minus two) " +
                        "over all optimal two-colourings is at most B. For each colouring, M is its clipped " +
                        "collapse and AT(M) is the Alon–Tarsi number of that collapse.")),
                    Paragraph(Text(
                        "Every edge is represented by one oriented pair. Its factor is the difference of the " +
                        "two vertex variables. The join polynomial adds one factor for each edge from an " +
                        "original vertex to a clique vertex and one for each edge of the clique.")),
                    Paragraph(Text(
                        "An Alon–Tarsi number is the least threshold d for which the polynomial has a nonzero " +
                        "coefficient with every exponent less than d. The join threshold f is attained at the " +
                        "least k for which the joined graph has Alon–Tarsi number 2 + k. Theorem 1.1 gives " +
                        "existence of f. Surjective proper colourings by two labels give exactly the " +
                        "partitions under consideration, up to exchanging labels. The sole collapse " +
                        "multiplicity is the cross-edge count minus the sum of the class sizes plus two, " +
                        "clipped below at one."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("result"), DeclarationHandle.Create(Prefix + "result"),
                H("A family with zero collapse gap and unbounded join threshold"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "No single natural number B bounds the absolute value of f minus the maximum of " +
                        "(AT(M) minus two) over all optimal two-colourings for every finite simple graph of " +
                        "chromatic number two.")),
                    Paragraph(Text(
                        "Given a bound B, put m = 2B + 4. Take the complete bipartite graph with two " +
                        "parts of size m and add m² isolated vertices. Its edges force both colours, " +
                        "and the two parts give a proper colouring. Every two-colouring puts all m² " +
                        "edges across classes whose sizes sum to 2m + m². The clipped multiplicity is " +
                        "therefore one, and the collapse has Alon–Tarsi number two.")),
                    Paragraph(Text(
                        "For k ≤ B, the polynomial of the complete bipartite core joined with the k-clique " +
                        "is homogeneous of degree m² + 2mk + binom(k, 2). That exceeds " +
                        "(2m + k)(k + 1), the greatest total degree with every exponent at most k + 1 " +
                        "on the core and clique. Relabelling embeds its variables in the full join. " +
                        "The remaining factors join isolated vertices to the clique. In a product " +
                        "coefficient, each contributing exponent vector is a sum of nonnegative vectors. " +
                        "A bounded vector in the full join would therefore require a bounded vector " +
                        "from the core factor. The attained least successful k lies above B."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("sikora-2026-alon-tarsi-gap"),
                    ResolutionKind.Refuted)))));
}
