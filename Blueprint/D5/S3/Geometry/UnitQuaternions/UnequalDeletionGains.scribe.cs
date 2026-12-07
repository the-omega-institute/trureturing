using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions;

internal sealed class UnequalDeletionGainsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "How much parity error can unequal deletion channels detect?",
        H("Signed page error with unequal gains"),
        Blocks(
            Describe.Lean(DescribeId.Create("unequal-deletion-gains"),
                DeclarationHandle.Create("D5/S3/Geometry/UnitQuaternions/UnequalDeletionGains.unequal_deletion_gains"),
                H("The weakest one or two gains determine the sharp deletion bound"),
                StatementSource.FromAuthor(Disp(Seq(F.Id("weightedLaw"), Open, F.Id("e"), Comma, Sp, F.Id("measured"), Open, F.Id("e"), Close, Close))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("Assign each deletion a nonnegative gain and sum its measured total variation multiplied by that gain. At positive even length this sum bounds the full variation multiplied by the least gain. At odd length at least three it bounds the minimum error modulo parity multiplied by the sum of the two least gains. A single missing channel thus permits the odd-length estimate to retain a positive coefficient. Any odd-length center chosen by the theorem works simultaneously for every channel omission and every admissible set of gains.")),
                    Paragraph(Text("A fixed coordinate partitions the cube into two slices with the same law for the antipodally invariant twist. Averaging coordinate paths within each slice bounds the error by the total variation on the other coordinates. Combine that estimate with the unweighted parity bound. Choose an odd-cardinality set A of coordinates and write B for its complement. The normalized weight (1 + χ_A) divided by the number of cube vertices has deletion variation one on B and zero on A. When B is nonempty, its minimum error modulo parity is one. At positive even length take B to be a singleton consisting of a minimum-gain coordinate. At odd length at least three take B to be a two-element set consisting of two coordinates with the smallest gains, with arbitrary choices among ties. The weighted deletion variation is exactly the sum of the gains in B."))),
                DescribeRole.Theorem))));
}
