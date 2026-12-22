using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope;

internal sealed class QuadraticCutoffBoundaryDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Geometry/ProbabilityTransport/CutoffEnvelope/QuadraticCutoffBoundary";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The first slope derivative stays continuous as the lower removal tail disappears.",
        H("Curvature at the transition to one removal tail"),
        Blocks(Describe.Lean(
            DescribeId.Create("quadratic-cutoff-boundary"),
            DeclarationHandle.Create(Gid + ".quadratic_cutoff_boundary"),
            H("The disappearance of a tail causes a strict curvature drop"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "On [−1,1], take the readout −t² and a cap with continuous positive "
                    + "Lebesgue density f. Choose −1 < r < 1 and set the budget B to the cap "
                    + "mass of (r,1]. At slope b = 1−r, the lower cutoff reaches −1. "
                    + "The envelope is differentiable with continuous derivative near b. "
                    + "At b its derivative is the first moment of the cap on (r,1] plus Bb/2.")),
                Paragraph(Text(
                    "The left derivative of the first derivative at b is "
                    + "B/2 + (r+1)f(−1)f(r)/(f(−1)+f(r)). "
                    + "The right derivative of the first derivative is B/2. "
                    + "The difference is strictly positive.")),
                Paragraph(Text(
                    "On the left, fixing the mass between the endpoints and changing their sum "
                    + "moves both cutoffs inside the carrier. On the right, the reflected cutoff "
                    + "is outside the carrier and the removal uses the fixed upper tail. "
                    + "The first-moment formulas agree at the boundary. For density 1 and r = 0, "
                    + "the budget and slope are both 1, and the one-sided curvatures are 1 and 1/2."))),
            DescribeRole.Theorem))));
}
