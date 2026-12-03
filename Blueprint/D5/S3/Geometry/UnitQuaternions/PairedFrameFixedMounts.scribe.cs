using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions;

internal sealed class PairedFrameFixedMountsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Can two fixed mounts align the prepared frames at every native gate?",
        H("Averaging the squared frame overlap distinguishes both mounts"),
        Blocks(
            Paragraph(Text("A single input mount and a single output mount are fixed before the common bilateral address is selected. Each of the eight left and eight right addresses acts on both normalized endpoints. The squared quaternion dot product compares the first frame with the mounted second frame and is invariant under a change of sign of either lift.")),
            Describe.Lean(DescribeId.Create("paired-frame-fixed-mounts"),
                DeclarationHandle.Create("D5/S3/Geometry/UnitQuaternions/PairedFrameFixedMounts.paired_frame_fixed_mounts"),
                H("Averaging the squared frame overlap distinguishes both mounts"),
                StatementSource.FromAuthor(Disp(Seq(F.Id("mountLaw"), Open, F.Id("p"), Comma, Sp, F.Id("mean"), Open, F.Id("p"), Close, Close))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("The 64-address uniform mean is a weighted sum of the sixteen products of squared mount coordinates. The coefficients are given by coefficientNumerator divided by four times 575761 squared. Their largest value is 32400/32761 at the scalar-scalar basis pair. The next largest value is one half at the i-i basis pair.")),
                    Paragraph(Text("For unit mounts with real components x and y, the difference between 32400/32761 and the mean is at least 32039/65522 times one minus x squared times y squared. The identity mounts attain 32400/32761 at every address. The two projective identity mounts are the only maximizers of the mean, and at least one address of any mounted pair has score at most 32400/32761. The two i-axis mounts have mean one half and attain equality in the stability estimate.")),
                    Paragraph(Text("This gives the sharp worst-address projective rotation angle of twice the arccosine of 180/181. The expectations here use the finite uniform gate distribution."))),
                DescribeRole.Theorem))));
}
