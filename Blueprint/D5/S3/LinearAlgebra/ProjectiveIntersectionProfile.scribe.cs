using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra;

internal sealed class ProjectiveIntersectionProfileDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/LinearAlgebra/ProjectiveIntersectionProfile";
    private const string Digest = "Invertible coordinate changes preserve the projective intersection profile.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module, Digest, "evidence-not-specified-by-formal-manifest"),
        H("Projective intersection profiles"),
        Blocks(
            Paragraph(Text("For a subspace U over the base field, the pairs (x,y) in U × U satisfying "
                + "r y = s x form a subspace. Its dimension describes the multiplier domain for the "
                + "slope with homogeneous coordinates (r,s).")),
            Describe.Lean(
                DescribeId.Create("finrank-slope-pairs-mix"),
                DeclarationHandle.Create(Module + ".finrank_slopePairs_mix"),
                H("Projective invariance"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("An invertible matrix over the base field acts on the pair and on "
                        + "the slope coordinates by the same linear transformation. The determinant of "
                        + "the two transformed columns equals the original determinant multiplied by the "
                        + "matrix determinant. The two spaces of constrained pairs are linearly equivalent.")),
                    Paragraph(Text("In a cyclic orbit code, a nonzero finite slope gives a scalar "
                        + "intersection. For a multiplier outside the base field, every point of its "
                        + "fractional-linear orbit is again a nonzero finite slope. A search for the "
                        + "largest scalar intersection can therefore use one representative per such orbit. "
                        + "The homogeneous profile also has a vertical chart for the pole."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("slope-pairs-equiv-domain"),
                DeclarationHandle.Create(Module + ".slopePairs_equiv_domain"),
                H("Finite slope"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("When r is nonzero, projection to the first coordinate recovers "
                    + "the elements of U whose images under multiplication by s/r also lie in U."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("slope-pairs-equiv-vertical"),
                DeclarationHandle.Create(Module + ".slopePairs_equiv_vertical"),
                H("Vertical slope"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("When r is zero and s is nonzero, the first coordinate is zero, "
                    + "and projection to the second coordinate gives a linear equivalence with U."))),
                DescribeRole.Definition))));
}
