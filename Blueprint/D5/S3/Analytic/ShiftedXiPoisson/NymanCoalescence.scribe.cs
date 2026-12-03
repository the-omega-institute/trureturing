using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson;

internal sealed class NymanCoalescenceDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Coalescence of singular Nyman grids",
        H("A fixed upper block at the confluent threshold"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("singular-grid-coalescence"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/NymanCoalescence.singular_grid_coalescence"),
                H("Uniform tangent estimate and exact limiting shapes"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Estimation/deboor2005divideddifferences")),
                Blocks(
                    Paragraph(Text(
                        "Fix a finite upper block B of depths in (0, 1], a positive integer k "
                        + "with |B| + k even, and an interior depth z strictly below every point "
                        + "of B. Let g be the interpolation residual of the Nyman kernel after "
                        + "removing B, and assume its k-th derivative at z is zero. For z < a < 1 "
                        + "below B, a grid consists of a and k distinct free depths in (0, a), "
                        + "together with B. It is singular when the coefficient of degree |B| + k "
                        + "of the kernel interpolant is zero.")),
                    Paragraph(Text(
                        "Write h = a − z and S for the sum of the free-node deficits a − t. "
                        + "There are positive K and δ depending only on B, k and z such that every "
                        + "singular grid with h < δ satisfies |S − (k + 1)h| ≤ Kh². As a decreases "
                        + "strictly to z through singular grids, the sequential limits of the "
                        + "decreasingly sorted deficits divided by h are exactly the weakly "
                        + "decreasing nonnegative k-tuples with sum k + 1.")),
                    Paragraph(Text(
                        "Subtracting the monic nodal product times the leading coefficient from "
                        + "a polynomial of degree k + 1 preserves its nodal values. Thus the "
                        + "degree-k interpolation coefficient of A xᵏ + c xᵏ⁺¹ is A plus c times "
                        + "the sum of the lower knots. Apply the coefficient mean-value theorem "
                        + "to the residual minus this polynomial. The uniform negative slope "
                        + "bound for the normalized k-th derivative yields D ≥ C(a) + 2S, where "
                        + "D is the grid coefficient and C = g⁽ᵏ⁾/k!. For D = 0 this puts every "
                        + "free node within a constant times h of z, without a spacing bound.")),
                    Paragraph(Text(
                        "Use the same polynomial comparison with the tangent to C at z. The "
                        + "bounded second derivative gives a quadratic error in the cluster "
                        + "radius. The linear term is c times ((k + 1)h − S), with "
                        + "c = C′(z)/(k + 1) ≤ −2. Hence the normalized sum tends to k + 1, "
                        + "and order and nonnegativity pass to the limit.")),
                    Paragraph(Text(
                        "To attain a prescribed shape, blend it by a weight h with a strictly "
                        + "decreasing positive tuple of the same sum. Set the free-node deficits "
                        + "to h times this blend times a common positive scale. The coefficient "
                        + "has opposite signs at scales one half and three halves. The "
                        + "barycentric formula gives continuity in this scale because the "
                        + "actual knots are distinct along the whole interval. The intermediate "
                        + "value theorem produces an exact singular grid. The quadratic estimate "
                        + "forces the chosen scale to tend to one. This realizes ties and zero "
                        + "coordinates in the limit with strictly ordered positive deficits at "
                        + "each finite stage. Differentiation stays below depth one, allowing "
                        + "one in the upper block."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/Interpolation/UniformCoefficientBudget")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanPrescribedUpperBlock")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/PositiveMultiplicitySamples"))
        ]));
}
