using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement.Dephasing;

internal sealed class PinchingEnsembleRoofDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Pure-state ensembles with a fixed mean have sharp quadratic expectation bounds.",
        H("Population variation at a fixed state"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("classification"),
                DeclarationHandle.Create("D5/S3/Quantum/Measurement/Dephasing/PinchingEnsembleRoof.classification"),
                H("Finite ensemble bounds and two-state attainment"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Let A be a linear map between real inner-product spaces, b a target offset and r a source mean. Assume the squared norm of A y is bounded by lo and hi times the squared norm of y for every vector y. For any finite nonnegative unit-mass ensemble of unit vectors with mean r, the weighted squared norm of A u + b is bounded below and above by the squared norm of A r + b plus the corresponding Rayleigh coefficient times 1 minus the squared norm of r.")),
                    Paragraph(Text("For an interior mean and any unit direction n, the line through r intersects the unit sphere in two points. The theorem constructs nonnegative convex weights giving mean r and a quadratic expectation equal to the squared norm of A r + b plus the squared norm of A n times 1 minus the squared norm of r.")),
                    Paragraph(Text("Applied to the affine coordinate populations of a rank-two density operator, the two extreme eigenvalues of the population quadratic form give the endpoints. The branch pinching budget subtracts that quadratic expectation from one and scales by eta times 2 minus eta. The endpoint ensembles have the same unconditioned state.")),
                    Paragraph(Text("Exact eight-slot matrix replay https://github.com/the-omega-institute/trureturing-experiments/blob/e76d459262f3d1f093e94fe8bb704c9c63629907/experiments/quantum-geometry/world-operator-curvature-ensemble/README.md"))),
                DescribeRole.Theorem)), []));
}
