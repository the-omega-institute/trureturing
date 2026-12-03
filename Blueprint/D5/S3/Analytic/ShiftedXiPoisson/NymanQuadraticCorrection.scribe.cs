using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson;

internal sealed class NymanQuadraticCorrectionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Quadratic correction for singular Nyman grids",
        H("A fixed upper block at the confluent threshold"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("singular-grid-quadratic-correction"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/NymanQuadraticCorrection.singular_grid_quadratic_correction"),
                H("Uniform cubic remainder and the deficit profile limit"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Estimation/deboor2005divideddifferences")),
                Blocks(
                    Paragraph(Text(
                        "Fix a finite upper block B in (0, 1], a positive integer k with |B| + k even, "
                        + "and z in (0, 1) strictly below every point of B. Let g be the existing "
                        + "Nyman residual after removal of B, and assume g⁽ᵏ⁾(z) = 0. For z < a < 1 "
                        + "strictly below B and a set T of k distinct free depths in (0, a), let D(T) "
                        + "be the degree-|B| + k coefficient of the kernel interpolant on B ∪ {a} ∪ T. "
                        + "The grid is singular when D(T) = 0.")),
                    Paragraph(Text(
                        "Write h = a − z, S = Σ(a − t), q(t) = (a − t)/h, "
                        + "c = g⁽ᵏ⁺¹⁾(z)/(k + 1)! and d = g⁽ᵏ⁺²⁾(z)/(k + 2)!. "
                        + "There are K, δ > 0 depending only on B, k and z such that for every "
                        + "singular grid with h < δ, the absolute difference between S − (k + 1)h "
                        + "and d(1 + Σ(1 − q(t))²)h²/(2c) is at most Kh³. If a tends to z "
                        + "and the decreasingly sorted normalized deficits tend to y, then "
                        + "(S − (k + 1)h)/h² tends to d(1 + Σ(1 − yᵢ)²)/(2c). "
                        + "The upper block may contain 1, and y may have ties and zero coordinates.")),
                    Paragraph(Text(
                        "Coalescence gives A = (k + 1)h − S = O(h²), where A is the sum of "
                        + "the centered local knots. Every positive deficit is at most S, so "
                        + "the anchor and all free knots lie within O(h) of z. Write Q for the "
                        + "sum of the squared centered knots. For the monic centered nodal "
                        + "product N, the remainder of Xᵏ⁺² is Xᵏ⁺² − (X + A)N. Its degree-k "
                        + "coefficient is (A² + Q)/2 by the second elementary symmetric sum. "
                        + "The degree-k coefficient of the interpolant of Xᵏ⁺¹ is A. "
                        + "Translation preserves these coefficients.")),
                    Paragraph(Text(
                        "The coefficient mean-value theorem applied to the difference between g "
                        + "and its degree-(k + 2) Taylor model reduces the error to the "
                        + "quadratic Taylor remainder of g⁽ᵏ⁾/k!. Its third derivative is bounded "
                        + "on a fixed closed neighborhood of z lying in (0, 1) below B. "
                        + "This gives D(T) = cA + d(A² + Q)/2 + O(h³) uniformly, with "
                        + "no lower bound on distances between the knots. The odd derivative bound "
                        + "gives c ≤ −2. Singularity and A² = O(h⁴) yield the claimed correction, "
                        + "since Q = (1 + Σ(1 − q(t))²)h². Division by h² and continuity of "
                        + "the finite sum give the stated limit.")),
                    Paragraph(Text(
                        "For one free node the limiting profile is (2), giving d/c. "
                        + "For two free nodes the attainable profiles (2, 1) and (3/2, 3/2) "
                        + "have the same total and factors 2 and 3/2, respectively, in the "
                        + "quadratic limit. When d = 0 the correction vanishes for every profile."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanCoalescence")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanPrescribedUpperBlock")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/Interpolation/UniformCoefficientBudget")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/PositiveMultiplicitySamples"))
        ]));
}
