using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Nijenhuis;

internal sealed class SimpleWallRegularizationDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/Nijenhuis/SimpleWallRegularization";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The simple zero-eigenvalue wall of the Bolsinov–Konyaev–Matveev companion Hamiltonian.",
        H("Canonical regularization at a simple zero-eigenvalue wall"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("simple-wall-potential"),
                DeclarationHandle.Create(Module + ".potential_eq"),
                H("The evaluated companion potential"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The companion matrix of Bolsinov–Konyaev–Matveev, arXiv:2611.39065v1, §4.1 and §4.3, has characteristic polynomial (s−x)(s−y) in the coordinates w=−x−y and z=xy. For distinct nonzero x and y, multiplying the degree-one interpolant of c(s)/s by s agrees with c at both roots. Cayley–Hamilton then gives the original matrix potential c(M)M⁻¹ for every real polynomial c."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("simple-wall-separated-integrals"),
                DeclarationHandle.Create(Module + ".separated_integrals"),
                H("The two separated integrals"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Write A=p²/2+c(x)/x and B=r²/2+c(y)/y. In the cotangent coordinates, the paper's Hamiltonian is (A−B)/(x−y) and its first integral is xH−A=yH−B. The latter comes from f₀−g₂."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("simple-wall-canonical-regularization"),
                DeclarationHandle.Create(Module + ".canonical_regularization"),
                H("The canonical square-root lift"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Set y=−u² and P=−2ur. Off u=0 the pullback of the original tautological covector is p dx+P du. The rescaled Hamiltonian is K=[u²(A−E(x+u²))+c(−u²)−P²/8]/(x+u²). The exact identity u²(F−(xE−A))=xK identifies the second integral on the zero set of K."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("simple-wall-folded-levels"),
                DeclarationHandle.Create(Module + ".folded_levels"),
                H("The two common levels in the lift"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Off u=0, the original equations H=E and F=J are equivalent to xE−A=J and P²=8(c(−u²)−Ju²−Eu⁴). Both prescribed levels are arbitrary reals."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("simple-wall-analytic-extension"),
                DeclarationHandle.Create(Module + ".analytic_liftedHamiltonian"),
                H("Analytic extension of the Hamiltonian"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The two denominators in K are nonzero throughout x>0. Polynomial evaluation and rational composition give a real-analytic Hamiltonian on this chart, including u=0."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("simple-wall-crossing-data"),
                DeclarationHandle.Create(Module + ".wall_data"),
                H("Finite wall data and the normal Hamiltonian derivative"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "At x=a>0 and u=0 the level equations are P²=8c(0) and A=aE−J. If c(0)>0, the normal velocity in signed root coordinates is −P/(4a) and is nonzero on K=0. The tangential momentum can vanish."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("simple-wall-lifted-ode"),
                DeclarationHandle.Create(Module + ".exists_transverse_lifted_curve"),
                H("A transverse lifted Hamiltonian curve"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "The lifted Hamiltonian field admits a local integral curve through the finite wall data. It lies on K=0 near the wall and its signed root coordinate divided by lifted time tends to −P/(4a).")),
                    Paragraph(Text(
                        "In the real stationary Camassa–Holm setting, Gesztesy–Holden, arXiv:nlin/0208021v1, Theorem 5.11 and equations (5.81)–(5.92), use a signed square root and a cubic spatial clock to derive the cusp at a zero spectral endpoint."))),
                DescribeRole.Theorem))));
}
