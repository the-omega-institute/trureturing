using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Lorentz;

internal sealed class SpatialDoubleCurlPolarizationDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Geometry/Lorentz/SpatialDoubleCurlPolarization";
    private const string Digest = "Spatial double curl classifies the transverse traceless response.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Gid, Digest, "evidence-not-specified-by-formal-manifest"),
        H("Spatial double curl and transverse traceless polarization"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("spatial-double-curl-polarization"),
                DeclarationHandle.Create(Gid + ".spatial_double_curl_polarization"),
                H("The response depends on trace-free transverse compression"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Take a real three-component spatial wave covector and a real spatial matrix. "
                        + "Applying the cross-product matrix on both indices yields the complement "
                        + "of the transposed transverse compression in the transverse plane. "
                        + "The denominator-free identity also holds at zero wave number.")),
                    Paragraph(Text(
                        "At nonzero wave number the existing normalized transverse traceless "
                        + "projector reads that response as the transverse traceless part of the "
                        + "transposed input multiplied by minus the squared wave number. For "
                        + "a symmetric input the transpose has no effect.")),
                    Paragraph(Text(
                        "This readout is zero exactly when the transverse compression is a scalar "
                        + "multiple of the transverse projector. The nonzero wave number is needed "
                        + "to normalize the direction and cancel the readout scale. The statement "
                        + "is algebraic and applies to flat spatial derivative symbols."))),
                DescribeRole.Theorem))));
}
