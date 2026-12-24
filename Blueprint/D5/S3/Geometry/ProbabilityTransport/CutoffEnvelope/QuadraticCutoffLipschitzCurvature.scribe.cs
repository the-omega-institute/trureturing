using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope;

internal sealed class QuadraticCutoffLipschitzCurvatureDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Geometry/ProbabilityTransport/CutoffEnvelope/QuadraticCutoffLipschitzCurvature";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Lipschitz incoming densities with quadratic primitive limits determine the ordinary cutoff curvature.",
        H("The curvature limit for Lipschitz incoming densities"),
        Blocks(Describe.Lean(
            DescribeId.Create("quadratic-cutoff-curvature-of-lipschitz"),
            DeclarationHandle.Create(Gid + ".quadratic_cutoff_curvature_of_lipschitz"),
            H("Quadratic primitives determine ordinary curvature at the cutoff"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Let f be continuous and nonnegative on [−1,1]. Give C density f on that carrier "
                    + "and take B = C((0,1]). Let H be the fixed-budget envelope of −x² on [−1,1]. "
                    + "Assume the two incoming profiles f(−1+t) and f(t) are Lipschitz on [0,min(δ,1)] for "
                    + "some δ>0, with possibly different Lipschitz constants. Suppose the integrals of "
                    + "the two profiles from zero to t, divided by t², tend to positive cL and cR.")),
                Paragraph(Text(
                    "The envelope is C² at 1 and H″(1)=B/2. For all sufficiently small positive s, "
                    + "both H and H′ are differentiable at 1−s, and (H″(1−s)−B/2)/s tends to 2/(cL^(−1/2)+cR^(−1/2))². "
                    + "When cL=cR=1/2 this limit is 1/4.")),
                Paragraph(Text(
                    "For a fixed η>0 the slope of the primitive from t to (1+η)t, divided by t, "
                    + "tends to (2+η) times its quadratic coefficient. The mean value theorem and the "
                    + "Lipschitz inequality bound the distance from this scaled slope to the density "
                    + "divided by t by the Lipschitz constant times η. Letting η decrease to zero gives "
                    + "each linear density coefficient. In particular the upper density vanishes at the baseline, "
                    + "so the boundary smoothness criterion applies. The two-tail formula gives the curvature limit."))),
            DescribeRole.Theorem))));
}
