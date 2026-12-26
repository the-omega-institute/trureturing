using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Polynomials;

internal sealed class AllMapMatchingPolynomialDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Polynomials/AllMapMatchingPolynomial.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For a positive label count the all-map determinant average is monic, has degree equal to the vertex count, and has only real zeros.",
        H("Finite label averages"),
        Blocks(
            Describe.Lean(DescribeId.Create("finite-label-degree"),
                DeclarationHandle.Create(Prefix + "allMapPoly_monic_natDegree"),
                H("Degree and normalization"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Normalize the sum of monic characteristic polynomials by the number of all vertex-to-label maps. Each characteristic polynomial has degree equal to the vertex count, so the average has leading coefficient one at that degree."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("finite-label-roots"),
                DeclarationHandle.Create(Prefix + "allMapPoly_real_rooted"),
                H("Real zeros of the finite label average"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("On the product of vertices and labels, form the Hermitian matrix of imaginary edge signs. A principal minor retaining one index per vertex is the determinant for the corresponding labelling, with ties contributing zero off the diagonal. Extraction of the coefficient whose block exponents are each one less than the label count gives the sum over all maps. Upper-half-plane nonvanishing follows from the grouped determinant lemma. Conjugation invariance excludes lower-half-plane zeros."))),
                DescribeRole.Theorem))));
}
