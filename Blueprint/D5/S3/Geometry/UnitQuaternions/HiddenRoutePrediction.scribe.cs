using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions;

internal sealed class HiddenRoutePredictionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "How much error remains when the readout reveals the two addresses and conceals both route signs?",
        H("Optimal prediction from the visible bilateral addresses"),
        Blocks(
            Paragraph(Text("Let the two possible quaternion endpoints have midpoint m and half-difference d. Draw the two bilateral gates independently and uniformly. Conditional on both gate labels, draw the two route signs independently, with each sign equally likely to be positive or negative. Observe the two gates and a prescribed visible contribution to the comparison. The hidden part adds one half of the endpoint weight times the dot product of the transported endpoints.")),
            Describe.Lean(DescribeId.Create("hidden-route-prediction"),
                DeclarationHandle.Create("D5/S3/Geometry/UnitQuaternions/HiddenRoutePrediction.hidden_route_prediction"),
                H("The minimum squared error and its unique minimizing predictor"),
                StatementSource.FromAuthor(Disp(Seq(F.Id("riskLaw"), Open, F.Id("e"), Comma, Sp, F.Id("measuredLoss"), Open, F.Id("e"), Close, Close))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("Averaging the hidden endpoints at the given gate pair replaces both quaternion endpoints by their transported midpoints. Every visible predictor has mean squared error equal to the error of that midpoint predictor plus its mean squared distance from it over the gate pairs. Each gate pair has positive weight, so equality forces agreement at every pair.")),
                    Paragraph(Text("The three residual factors are the first sign, the second sign, and their product. Their mutual products have zero average. The two independent addressed frames turn each squared dot product into the product of the two squared quaternion norms divided by four. The resulting error floor is the square of the endpoint weight times twice the squared norm of m times the squared norm of d plus the fourth power of the norm of d, with the entire bracket divided by sixteen. For the normalized integer endpoints (745,144) and (756,65) this gives 723 times the squared endpoint weight divided by 1448 squared."))),
                DescribeRole.Theorem))));
}
