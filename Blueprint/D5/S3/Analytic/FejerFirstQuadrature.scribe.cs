using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic;

internal sealed class FejerFirstQuadratureDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Analytic/FejerFirstQuadrature.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Fejér's first rule integrates low-degree real polynomials against Lebesgue measure on the unit dyadic block.",
        H("Positive Fejér First Quadrature"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("fejer-first-exact"),
                DeclarationHandle.Create(Prefix + "fejer_first_exact"),
                H("Positive exactness on the midpoint cosine nodes"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For every positive natural node count m, index the nodes by i in Fin m. "
                        + "The angle is αᵢ = π(i + 1/2)/m and the node is 3/2 + cos(αᵢ)/2. "
                        + "With q = floor((m−1)/2), the weight is "
                        + "(1 − Σ from r = 1 to q of 2 cos(2rαᵢ)/(4r²−1))/m. "
                        + "Every weight is strictly positive, their sum is one, and their weighted "
                        + "evaluation sum equals the interval integral from 1 to 2 for every real "
                        + "polynomial of degree less than m, including the zero polynomial.")),
                    Paragraph(Text("Apply Mathlib's Chebyshev–Gauss identity to products of modes below m "
                        + "to obtain discrete orthogonality at the midpoint cosine nodes. Substitution by "
                        + "cosine gives the Lebesgue moments, which after dividing by two are zero at odd "
                        + "modes and 1/(1−k²) at even modes. The chosen weights reproduce these moments. "
                        + "Their positivity follows from the telescoping bound "
                        + "Σ from r = 1 to q of 2/(4r²−1) = 1 − 1/(2q+1). "
                        + "The Chebyshev basis and the affine substitution x = 3/2 + u/2 give "
                        + "exactness on [1,2]. The constant polynomial gives normalization.")),
                    Paragraph(Text("This is the affine form of the rule in Jörg Waldvogel, "
                        + "Fast Construction of the Fejér and Clenshaw–Curtis Quadrature Rules, "
                        + "Section 2 and equation (2.3). For an even node count the last cosine term "
                        + "in that formula vanishes at every midpoint node. The affine factor halves "
                        + "the original weights and gives the nodes required by request #961. https://people.math.ethz.ch/~joergw/Papers/fejer.pdf"))),
                DescribeRole.Theorem))));
}
