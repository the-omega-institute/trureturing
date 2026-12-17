using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analysis;

internal sealed class SphereAxialLawDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Analysis/marsaglia1972spheresampling");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The axial marginal of the normalized Euclidean surface measure in dimension three.",
        H("Axial projection of Euclidean surface measure"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("sphere-axial-law"),
                DeclarationHandle.Create("D5/S3/Analysis/SphereAxialLaw.axialLaw_eq"),
                H("Axial projection gives constant interval density"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text("Use the real Euclidean three-space given by the two-norm product of the real line and the complex plane. Normalize the unit sphere's Euclidean surface measure by dividing by four pi. For any nonzero spatial vector q, the inner product with q pushes this probability law to Lebesgue measure on the open interval from minus the norm of q to its norm, with density one divided by twice that norm. The endpoints have zero measure.")),
                    Paragraph(Text("Integrate the test of the normalized axial coordinate over the unit ball. Polar coordinates in the perpendicular plane and two one-dimensional substitutions give a constant multiple of the interval integral. The spherical disintegration of the same ball integral identifies the surface measure. An orthogonal reflection handles every unit axis, and a real dilation gives the stated density.")),
                    Paragraph(Text("The measure identity supplies the angular integration factor in the spacelike Fourier norm of the light-ray transform. [Fourier cone complementarity experiment](https://github.com/the-omega-institute/trureturing-experiments/pull/3402)"))),
                DescribeRole.Theorem)), []));
}
