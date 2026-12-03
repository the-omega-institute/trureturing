using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Conditioning;

internal sealed class TriangleShutterRigidityDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Which full-travel shutters carry circle phase to an interval with the smallest possible change in output per unit of travel?",
        H("The optimal shutter is twice the distance from its zero"),
        Blocks(
            Paragraph(Text("Take a circle of circumference one, with distance given by the shorter arc. A shutter gives each phase a real reading in the closed interval from zero to one and reaches both endpoints. Its gain bounds the change in reading divided by the distance between phases.")),
            Describe.Lean(DescribeId.Create("triangle-shutter-rigidity"),
                DeclarationHandle.Create("D5/S3/Observer/Conditioning/TriangleShutterRigidity.triangle_shutter_rigidity"),
                H("Least gain, equality cases and output distribution"),
                StatementSource.FromAuthor(Disp(Seq(F.Id("shutterLaw"), Open, F.Id("triangle"), Open, F.Id("a"), Close, Close))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("For every choice of origin a, the reading Tₐ(x) = 2d(x,a) is full-travel and 2-Lipschitz. Every Lipschitz full-travel shutter has gain at least two, and every one with gain at most two equals Tₐ for some origin a. The pushforward of unit circle volume by each Tₐ is real Lebesgue measure restricted to [0,1].")),
                    Paragraph(Text("Between a zero reading and a unit reading the output changes by one while the shorter arc spans at most half a turn. Equality forces the extreme phases to be antipodal. For any sampled phase, its two distances to these antipodes sum to half a turn. The Lipschitz constraints from zero and one then give the same reading. In particular a quarter-turn from the zero gives one half, and the same reading returns three quarters of a turn from the zero.")),
                    Paragraph(Text("At a threshold t between zero and one the sublevel set is a closed circle ball of radius t/2. Its arc length is t, giving the uniform output law. In an interval coordinate the shutter is continuous and piecewise linear, with a corner at each extreme phase. Composing it with a continuous circle clock removes the jump caused by cutting the circle at a coordinate boundary. Applying the uniform output conclusion to discrete samples requires a separate distribution result for their phases."))),
                DescribeRole.Theorem))));
}
