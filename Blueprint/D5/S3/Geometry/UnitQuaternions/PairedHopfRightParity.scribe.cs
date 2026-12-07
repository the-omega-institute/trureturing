using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions;

internal sealed class PairedHopfRightParityDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Which Hopf poles give the same overlap at every common bilateral gate?",
        H("The shared right address selects one transverse square"),
        Blocks(
            Paragraph(Text("The two unit quaternion endpoints have real-imaginary integer pairs (745,144) and (756,65) with the same normalization. Each address acts on both endpoints by the same left unit and conjugated right unit. Rotate the same imaginary pole by those two resulting quaternions and compare the images by their signed Euclidean inner product.")),
            Describe.Lean(DescribeId.Create("paired-hopf-right-parity"),
                DeclarationHandle.Create("D5/S3/Geometry/UnitQuaternions/PairedHopfRightParity.paired_hopf_right_parity"),
                H("Exactly two great circles give address-independent overlap on the unit sphere"),
                StatementSource.FromAuthor(Disp(Seq(F.Id("overlapLaw"), Open, F.Id("n"), Comma, Sp, F.Id("overlap"), Open, F.Id("n"), Close, Close))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("Write C for the difference of 180 squared and 19 squared divided by 181 squared. The common left rotation preserves the inner product. If the product of the right address signs is positive, the overlap is C times the pole energy plus one minus C times the squared j-coordinate. For negative parity the squared k-coordinate appears instead. Uniform gate sampling replaces these two squared coordinates by their average.")),
                    Paragraph(Text("All addresses agree exactly when the j-coordinate equals either the k-coordinate or its negative. Each equation cuts the unit pole sphere in a great circle. At the i-axis the overlap is C in every case. At the j-axis the two right parities give one and C. The formula also applies to arbitrary real poles with their squared lengths included."))),
                DescribeRole.Theorem))));
}
