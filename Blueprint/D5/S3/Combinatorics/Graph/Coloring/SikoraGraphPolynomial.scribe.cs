using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Coloring;

internal sealed class SikoraGraphPolynomialDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Coloring/SikoraGraphPolynomial.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/Algebra/sikora2026alon");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The bounded coefficient test expresses Alon–Tarsi equality for the clique join.",
        H("Graph polynomials and clique joins"),
        Blocks(
            Describe.Lean(DescribeId.Create("multipartite-coefficient-transfer"),
                DeclarationHandle.Create(Prefix + "hasBoundedCoefficient_completeMultipartite_iff_collapsed"),
                H("Complete multipartite coefficients"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "For positive part sizes, the rational graph polynomial of the complete multipartite graph has a " +
                    "nonzero coefficient at the chromatic cap exactly when the collapsed polynomial does."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("clique-join-success"),
                DeclarationHandle.Create(Prefix + "joinSuccess_iff_alonTarsiNumber_eq_of_nonempty"),
                H("Success for the clique join"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "For a nonempty finite graph of chromatic number r, success at clique size k is equivalent to the " +
                    "joined graph having Alon–Tarsi number r + k. Success tests for a nonzero integer graph polynomial " +
                    "coefficient with each exponent at most r + k − 1."))),
                DescribeRole.Theorem))));
}
