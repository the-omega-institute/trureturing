using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Asymptotics;

internal sealed class SpectralPairEdgeMaximumDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Analytic/Asymptotics/SpectralPairEdgeMaximum";
    private const string Digest = "A linear kernel envelope gives an attained two-edge spectral maximum.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Gid, Digest, "evidence-not-specified-by-formal-manifest"),
        H("Maximum of a pair-spectrum kernel under a linear envelope"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("spectral-pair-edge-maximum"),
                DeclarationHandle.Create(Gid + ".spectral_pair_edge_maximum"),
                H("Equal endpoint masses maximize the pair expectation"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Suppose K(0)=0, K(1)≥0 and K(d)≤d K(1) for 0≤d≤1. "
                        + "Draw X and X′ independently from the same finite probability "
                        + "spectrum on [0,1] with mean m. Then E[K(|X−X′|)]≤2m(1−m)K(1)≤K(1)/2. "
                        + "The spectrum with weight 1/2 at each endpoint attains the bound. "
                        + "When K(1)>0, every maximizing law has precisely that distribution.")),
                    Paragraph(Text(
                        "The pointwise bound |x−x′|≤x+x′−2xx′ gives "
                        + "E|X−X′|≤2m(1−m)≤1/2, where m=E[X]. "
                        + "The linear envelope transfers the estimate to the kernel. "
                        + "Equality forces m=1/2 and zero weighted slack. At an occupied "
                        + "frequency x, the diagonal pair would have positive slack "
                        + "2x(1−x) if 0<x<1. With endpoint support and mean 1/2, "
                        + "the two endpoints carry equal mass."))),
                DescribeRole.Theorem))));
}
