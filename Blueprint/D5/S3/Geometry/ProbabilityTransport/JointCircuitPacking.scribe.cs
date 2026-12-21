using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.ProbabilityTransport;

internal sealed class JointCircuitPackingDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Geometry/ProbabilityTransport/JointCircuitPacking";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An exact finite linear program for capped perturbations preserves both conserved moments.",
        H("Capped two-moment loss on finitely many sites"),
        Blocks(Describe.Lean(
            DescribeId.Create("attainable-iff-oriented-triples"),
            DeclarationHandle.Create(Gid + ".attainable_iff_oriented_triples"),
            H("Finite linear program on oriented triples"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Take a finite strictly increasing list of real times, nonnegative baseline "
                    + "mass at each time, and an arbitrary real readout. Allow signed changes "
                    + "that preserve total mass and the first time moment, keep each updated "
                    + "mass nonnegative, and have absolute cost at most the budget. Their "
                    + "attainable readout pairings equal the objective values of the following "
                    + "finite linear program.")),
                Paragraph(Text(
                    "Include both orientations of every ordered triple. In the orientation "
                    + "adding one unit at the middle time, the endpoint removals are its "
                    + "barycentric weights. The reversed orientation removes one unit at the "
                    + "middle and adds those weights at the endpoints. Use nonnegative "
                    + "coefficients. Twice their sum is bounded by the budget, and at every "
                    + "site the weighted sum of removals is bounded by the baseline there. "
                    + "The objective sums the readout pairings of the weighted transfers.")),
                Paragraph(Text(
                    "A support-minimal kernel direction occupies three sites, since two "
                    + "distinct times admit no nonzero direction and every three distinct "
                    + "times do. Conformal decomposition preserves the removal totals and "
                    + "the absolute cost. In the reverse direction, summing the transfers "
                    + "satisfies the budget by the triangle inequality and leaves "
                    + "nonnegative mass at each site. The formulation includes the empty "
                    + "family of triples and the zero transfer."))),
            DescribeRole.Theorem))));
}
