using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.VertexAlgebra.Characters;

internal sealed class ThetaTorsionInterpolationDocument : IScribeDocumentDefinition
{
    private const string Source = "D5/S3/VertexAlgebra/Characters/ThetaTorsionInterpolation.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Finite two-torsion interpolation for the genus-two theta quadrics.",
        H("Finite two-torsion interpolation"),
        Blocks(
            Paragraph(Text("Let V = F₂² with its coordinate dot product. For four coordinates x indexed by V over a field K, the shift T₍ₑ,ᵈ₎x at s is (−1)^(s·d) x(s+e). The quadric Q₍ₐ,ᵦ₎(x) is the sum over s in V of (−1)^(s·b) x(s)x(s+a). The phase of c = (a,b) at t = (e,d) is χc(t) = (−1)^(a·d+b·e). All exponents are binary.")),
            Theorem("theta-even-count", "even_card", "Ten even characteristics",
                "There are ten pairs c = (a,b) in V × V with a·b = 0."),
            Theorem("theta-odd-zero", "quad_odd_zero", "Odd quadrics vanish",
                "In characteristic zero, Q₍ₐ,ᵦ₎(x) = 0 for every x when a·b = 1. Reindexing by s ↦ s+a swaps the two coordinates and negates the sum."),
            Theorem("theta-quad-translate", "quad_translate", "Covariance under signed shifts",
                "Over any field K, Qc(Tt x) = χc(t) Qc(x) for every x, c and t. The two d-signs in the product contribute (−1)^(a·d), and reindexing by s ↦ s+e contributes (−1)^(b·e)."),
            Paragraph(Text("For the sampling statements, take K of characteristic zero and a coefficient function w on the even characteristics. The sixteen samples S(t) are the sums of w(r) Qr(Tt x) over the even r. In a theta application these samples correspond to torsion values after normalization by the square of the common translation scalar. That identification and the quadratic expansion on the Kummer variety are analytic inputs to the application.")),
            Theorem("theta-sample-sum", "sample_sum", "Unnormalized diagonal equation",
                "For each even c, the sum over t of χc(t) S(t) equals 16 w(c) Qc(x). The products χc χr sum to sixteen for r = c and to zero otherwise."),
            Theorem("theta-sample-average", "sample_average", "Weighted coefficient recovery",
                "For each even c, the sum of χc(t) S(t) divided by sixteen equals w(c) Qc(x), including when Qc(x) = 0."),
            Theorem("theta-recover-coefficient", "recover_coefficient", "Coefficient recovery at a nonzero quadric",
                "For each even c with Qc(x) ≠ 0, dividing that average by Qc(x) recovers w(c)."),
            Theorem("theta-sample-injectivity", "samples_injective_iff", "Criterion for unique reconstruction",
                "For a fixed x, the map from the ten coefficients to the sixteen samples is injective exactly when every even Qc(x) is nonzero. A zero quadric makes a coefficient supported at its characteristic invisible in all samples."))));

    private static DocumentBlock Theorem(string id, string name, string title, string prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Source + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
