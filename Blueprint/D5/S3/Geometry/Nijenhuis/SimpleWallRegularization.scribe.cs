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
                    "Set y=−u² and P=−2ur. For x≠0, u≠0, and x+u²≠0, the pullback of the original tautological covector is p dx+P du. The rescaled Hamiltonian is K=[u²(A−E(x+u²))+c(−u²)−P²/8]/(x+u²). The exact identity u²(F−(xE−A))=xK identifies the second integral on the zero set of K."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("simple-wall-folded-levels"),
                DeclarationHandle.Create(Module + ".folded_levels"),
                H("The two common levels in the lift"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For x≠0, u≠0, and x+u²≠0, the original equations H=E and F=J are equivalent to xE−A=J and P²=8(c(−u²)−Ju²−Eu⁴). Both prescribed levels are arbitrary reals."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("simple-wall-analytic-extension"),
                DeclarationHandle.Create(Module + ".analytic_liftedHamiltonian"),
                H("Analytic extension of the Hamiltonian"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Polynomial evaluation and rational composition give a real-analytic Hamiltonian wherever x≠0 and x+u²≠0. This includes the lifted wall u=0 at any nonzero x."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("simple-wall-crossing-data"),
                DeclarationHandle.Create(Module + ".wall_data"),
                H("Finite wall data and the normal Hamiltonian derivative"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "At x=a≠0 and u=0 the common level equations K=0 and xE−A=J are equivalent to P²=8c(0) and A=aE−J. The signed root velocity is −P/(4a). It is nonzero exactly when P≠0, or equivalently when c(0)>0 on K=0."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("simple-wall-lifted-ode"),
                DeclarationHandle.Create(Module + ".exists_transverse_lifted_curve"),
                H("A transverse lifted Hamiltonian curve"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "At a>0 with c(0)>0 and P²=8c(0), the lifted Hamiltonian field has a local integral curve through ((a,0),(p,P)) for every real p. The curve stays in x>0 and on K=0. Its signed root coordinate has nonzero derivative −P/(4a) at zero and its punctured slope tends to that value.")),
                    Paragraph(Text(
                        "In the real stationary Camassa–Holm setting, Gesztesy–Holden, arXiv:nlin/0208021v1, Theorem 5.11 and equations (5.81)–(5.92), use a signed square root and a cubic spatial clock to derive the cusp at a zero spectral endpoint."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("simple-wall-second-level-derivative"),
                DeclarationHandle.Create(Module + ".liftedIntegral_field_derivative"),
                H("Derivative of the second level"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "On x≠0 and x+u²≠0, the Fréchet derivative of L=xE−A in the canonical K-field direction is −pK/(x+u²). In the chain rule, the Lₓ terms from Kₚ and Kₓ cancel. The identity includes u=0 and p=0."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("simple-wall-conservation"),
                DeclarationHandle.Create(Module + ".liftedIntegral_constant"),
                H("Conservation through the lifted wall"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Along an integral curve of the lifted field on a connected open time interval in the rational chart, K=0 forces the time derivative of L to vanish. Hence L has the same value at any two times in the interval, including a wall time."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("simple-wall-common-level-curve"),
                DeclarationHandle.Create(Module + ".exists_common_level_lifted_curve"),
                H("Transverse curves at the two prescribed levels"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "At a>0 with c(0)>0, P²=8c(0) and A(a,p)=aE−J, a local lifted curve has x>0, K=0 and L=J throughout. Its signed root velocity at zero is −P/(4a)≠0. Along the curve P²=8(c(−u²)−Ju²−Eu⁴). At each point where u≠0, projection into the original cotangent chart gives H=E and F=J. Both signs of P and vanishing p are allowed."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("simple-wall-clock"),
                DeclarationHandle.Create(Module + ".exists_physicalClock_inverse"),
                H("Physical time through a simple zero"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For a continuous signed root path with u(0)=0 and a nonzero punctured slope at zero, define T(τ) as the integral of u(v)² from 0 to τ. On a smaller interval T is strictly increasing, has derivative u(τ)², and has derivative zero at the wall. The continuous inverse sends 0 to 0 and has derivative 1/u² at the corresponding lifted time at every nonzero time in its domain."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("simple-wall-original-field"),
                DeclarationHandle.Create(Module + ".original_field_transport"),
                H("Transport to the original Hamiltonian field"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "On x≠0, u≠0, x+u²≠0 and K=0, the derivative of the fold followed by the companion cotangent map sends X_K to u² times X_H. Both chart derivatives preserve the canonical symplectic pairing. Differentiating K=u²(H−E) after pulling back H leaves the factor u² on the zero-energy surface."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("simple-wall-original-branches"),
                DeclarationHandle.Create(Module + ".exists_original_physical_branches"),
                H("Original Hamiltonian trajectories on both open sides"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "At a>0 with c(0)>0, P²=8c(0) and A(a,p)=aE−J, a lifted trajectory through ((a,0),(p,P)) stays on K=0 and L=J. Its signed root velocity at zero equals −P/(4a)≠0. Integrating u² defines a strictly increasing time map on a smaller interval about zero. Its continuous inverse S sends zero to zero. At each nonzero time in the range, projecting the state at lifted time S(t) solves the original companion Hamilton equations with H=E and F=J. As physical time tends to zero through either side, (w,z,πw) tends to (−a,0,−p), and uπz tends to −P/(2a)."))),
                DescribeRole.Theorem))));
}
