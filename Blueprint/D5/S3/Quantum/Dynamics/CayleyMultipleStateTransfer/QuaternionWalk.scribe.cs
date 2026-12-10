using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Dynamics.CayleyMultipleStateTransfer;

internal sealed class QuaternionWalkDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Dynamics/CayleyMultipleStateTransfer/QuaternionWalk.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/Quantum/jiangliuwang2026orientedcayley");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "At time π/(6√3), the skew walk on the quaternion quotient is the permutation for the central involution.",
        H("Transfer on the quaternion quotient"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("quaternion-exponential"),
                DeclarationHandle.Create(Prefix + "quaternion_exp_at_tau"),
                H("The quaternion exponential"),
                StatementSource.FromAuthor(Disp(Seq(F.Id("U"), Open, F.Id("t"), Close, Eq, F.Id("M"), Underscore, Grp(F.Id("z"))))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Here t = π/(6√3), and U(t) is the exponential of t times the signed row-regular matrix for " +
                        "the 27 axis triples. The regular representation sends the group-ring identity to A² = " +
                        "54(M_z−I) and sends the annihilation identity to A(I+M_z) = 0.")),
                    Paragraph(Text("The commuting involution splits the real algebra into its +1 and −1 sectors. The generator " +
                        "vanishes on the first sector. Its square is −108 times the identity on the second sector, so " +
                        "at time t the cosine is −1 and the sine is zero. The resulting exponential is M_z."))),
                DescribeRole.Theorem)),
        []));
}
