using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Analysis.NullConeGravity;

internal sealed class HomogeneousArealFlowDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The homogeneous areal Hamilton equations have an explicit maximal positive-radius solution.",
        H("Homogeneous areal Hamilton flow"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("homogeneous-areal-flow"),
                DeclarationHandle.Create("D5/S3/Quantum/Analysis/NullConeGravity/HomogeneousArealFlow.homogeneous_areal_flow"),
                H("Conserved logarithmic coordinate and affine radius"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("With the positive scale factor a as time, use canonical coordinates q and P with radius R equal to the positive reference times exp(q), and shape u=P/R. The exact homogeneous equations give R derivative C a exp(u)/R and u derivative R derivative divided by R minus 1/a. Here C is a positive constant from the matter law.")),
                    Paragraph(Text("The logarithmic coordinate Y=u minus log R plus log a has zero derivative. The resulting radius slope is K=C exp(Y0)>0. From positive initial radius R0 at a0, the radius is R0+K(a−a0), and the shape is Y0+log R−log a. On the intersection of positive a and a>a0−R0/K the explicit canonical variables solve the original derivative equations. Every solution on an open connected positive-scale interval through the initial data agrees with these radius and shape functions.")),
                    Paragraph(Text("The radius vanishes at a0−R0/K. Every continuous extension of the radius agreeing with this branch on the right has zero value at that point. If the endpoint is positive, the regular positive-radius canonical chart cannot continue through it. The spacetime metric extension, curvature and spectral comparison have additional geometric and operator-theoretic arguments. [Homogeneous material area trajectories](https://github.com/the-omega-institute/trureturing-experiments/issues/2909)"))),
                DescribeRole.Theorem)
        ), []));
}
