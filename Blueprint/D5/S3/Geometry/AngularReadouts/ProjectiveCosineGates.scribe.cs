using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.AngularReadouts;

internal sealed class ProjectiveCosineGatesDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Geometry/AngularReadouts/ProjectiveCosineGates.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Thresholded squared-cosine gates determine the coefficients at each projective direction.",
        H("Linear independence of thresholded squared-cosine gates"),
        Blocks(
            Describe.Lean(DescribeId.Create("projective-cosine-gate-independence"),
                DeclarationHandle.Create(Owner + "linearIndependent_gate"),
                H("Independence indexed by projective directions"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("In a real inner product space of dimension at least three, fix a threshold strictly between zero and one. A gate on nonzero queries subtracts the threshold from the squared cosine with its projective direction, then takes the maximum with zero. The resulting family of functions indexed by projective directions is linearly independent over the reals.")),
                    Paragraph(Text("For each term of a finite relation, first normalize all directions to unit vectors. Choose a unit circle in the selected direction’s orthogonal complement so that every other direction has nonzero projection onto one of its axes. Adding the normal component places the circle at the selected threshold. Along a rational parametrization, every competing threshold equation has finitely many roots. This supplies a query on the selected threshold and off all the other thresholds.")),
                    Paragraph(Text("Multiply all gates by the squared query norm and move through that query along the selected direction. The selected term has different one-sided derivatives. All other terms are differentiable near the crossing, so the selected coefficient must vanish. Applying this to each coefficient proves independence.")),
                    Paragraph(Text("Finite gate totals therefore agree exactly when their projective multiplicities agree. A change of representative by a nonzero scalar preserves the squared cosine."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Geometry/AngularReadouts/SignedCosineRigidity"))]));
}
