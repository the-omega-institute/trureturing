using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Dynamics.CayleyMultipleStateTransfer;

internal sealed class QuaternionWalkDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Dynamics/CayleyMultipleStateTransfer/QuaternionWalk.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/QuantumRouting/jiangliuwang2026orientedcayley");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "At time π/(6√3), the skew walk on the quaternion quotient is the permutation for the central involution.",
        H("Transfer on the quaternion quotient"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("quaternion-exponential"),
                DeclarationHandle.Create(Prefix + "quaternion_exp_at_tau"),
                H("The quaternion exponential"),
                StatementSource.FromAuthor(Disp(Seq(
                    F.Id("U"), Open, Tau, Close, Eq, F.Id("M"), Underscore, Grp(F.Id("z")), Comma, Sp,
                    Tau, Eq, Frac, Grp(Pi), Grp(D(6), Sqrt, Grp(D(3)))))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Here U(t) = exp(tA), with A the signed row-regular adjacency for the 27 axis triples. " +
                        "M_z has its unit at row x and column xz. The regular representation sends the group-ring identity to A² = " +
                        "54(M_z−I) and sends the annihilation identity to A(I+M_z) = 0.")),
                    Paragraph(Text("The complementary projectors (I+M_z)/2 and (I−M_z)/2 split the vertex state space " +
                        "into the +1 and −1 eigenspaces of M_z. The generator vanishes on the first eigenspace. " +
                        "Its square is −108 times the identity on the second, so at time τ the cosine is −1 and " +
                        "the sine is zero. The resulting exponential is M_z."))),
                DescribeRole.Theorem)),
        []));
}
