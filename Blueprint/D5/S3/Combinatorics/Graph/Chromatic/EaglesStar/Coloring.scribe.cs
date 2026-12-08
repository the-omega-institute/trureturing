using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Chromatic.EaglesStar;

internal sealed class ColoringDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/Chromatic/EaglesStar/Coloring";
    private static readonly LibraryNoteRef Eagles = LibraryNoteRef.Create("D5/L/Algebra/eagles2022hchromatic");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Labeled star homomorphism sums lift through ordinary monomials to unique rational power-sum coordinates.",
        H("Labeled star colorings and power-sum coefficients"),
        Blocks(
            Describe.Lean(DescribeId.Create("chromatic-at-target"),
                DeclarationHandle.Create(Owner + ".chromatic_at_target"),
                H("The finite labeling sum"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Eagles),
                Blocks(Paragraph(Text("The sum ranges over graph homomorphisms and all permutations of the star vertices. Its ordinary monomial coordinates lift to an alphabet of arbitrary cardinality, and specialization back to the target recovers the original sum."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("starpowercoeff-expansion"),
                DeclarationHandle.Create(Owner + ".starPowerCoeff_expansion"),
                H("Rational power-sum expansion"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Eagles),
                Blocks(Paragraph(Text("For an N-vertex source, evaluating on an N-variable alphabet exhibits the coefficient of every degree-N partition, including the empty partition at N = 0."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("starpowercoeff-unique"),
                DeclarationHandle.Create(Owner + ".starPowerCoeff_unique"),
                H("Uniqueness of the coefficients"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Eagles),
                Blocks(Paragraph(Text("The length-triangular change of basis has positive diagonal and determines the rational power-sum expansion uniquely."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("chromatic-zero-of-no-bipartition"),
                DeclarationHandle.Create(Owner + ".chromatic_zero_of_no_bipartition"),
                H("The nonbipartite case"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Eagles),
                Blocks(Paragraph(Text("A homomorphism to a star induces a two-coloring by the preimage of its center. Without a bipartition the labeling sum vanishes in every alphabet."))),
                DescribeRole.Theorem))));
}
