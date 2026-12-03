using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions;

internal sealed class BlindAxisFidelityDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/UnitQuaternions/BlindAxisFidelity.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "What survives a separate unknown phase origin on each quaternion pilot axis?",
        H("Raw fidelity from independently phased reference axes"),
        Blocks(
            Paragraph(Text("Write a real quaternion as q=(w,v). For any vector n, the scalar part of its Hamilton product with the pilot (x,yn) is z=wx−(n·v)y, where x²+y²=1. The calibrated curve reads 8z⁴−6z². When n has norm one the pilot is a unit quaternion. Two signals agree on this axis if one phase rotation of (x,y) aligns their entire curves. Different axes may use independent rotations. In the fidelity application raw fidelity is w² for a unit signal. https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7330686245")),
            Paragraph(Text("Set A(q,n)=w²+(n·v)². For any real quaternion signals q,p and any axis vector n, let E denote agreement of their two curves up to phase and let K denote equality of their A values on n.")),
            Describe.Lean(DescribeId.Create("phase"), DeclarationHandle.Create(Prefix+"phase_criterion"),
                H("A complete invariant of phase on one axis"),
                StatementSource.FromAuthor(Disp(Seq(F.Id("E"), Sp, Iff, Sp, F.Id("K")))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("Five rational unit-circle samples recover the two fourth-harmonic coordinates for a=w and b=n·v. Their squared length is (a²+b²)⁴. Conversely two pairs with equal squared length are related by a planar rotation when the common length is positive. When it vanishes, both calibrated curves vanish."))), DescribeRole.Theorem),
            Paragraph(Text("Let the rows of R be an orthonormal frame of either orientation, so RᵀR=I. For any q write T for the sum of its three A values in that frame, N for its squared quaternion norm, and s=w².")),
            Describe.Lean(DescribeId.Create("frame"),DeclarationHandle.Create(Prefix+"frame_recovery"),
                H("The radial sum in any orthonormal frame"),
                StatementSource.FromAuthor(Disp(Seq(F.Id("T"),Sp,Eq,Sp,F.Id("N"),Sp,Plus,Sp,Num(2),F.Id("s")))),
                AssessedProvenance.FromRepo(),Blocks(
                    Paragraph(Text("Orthogonality preserves the squared length of v, so summing the three radial invariants gives 3w²+‖v‖². Signals of equal squared norm whose three curves agree up to phase therefore have equal squared scalar components. For a unit signal T=1+2s."))),DescribeRole.Theorem),
            Paragraph(Text("Independent line directions can behave differently. Normalize the rows (1,1,−1), (1,−1,1) and (3,1,−5). Let N denote the assertion that one decoder of the three invariants recovers raw fidelity for every word in the native Hurwitz half-units.")),
            Describe.Lean(DescribeId.Create("oblique"),DeclarationHandle.Create(Prefix+"native_obstruction"),
                H("An independent oblique installation with a native collision"),
                StatementSource.FromAuthor(Disp(Seq(Neg,Sp,F.Id("N")))),
                AssessedProvenance.FromRepo(),Blocks(
                    Paragraph(Text("The row determinant before normalization is 8. The normalized axes remain independent. The all-positive native letter gives q=(1+i+j+k)/2. The word with imaginary sign triples (+,−,−) and (+,+,−) has Hamilton product q′=i. The two raw fidelities are 1/4 and 0. Both signals give A=(1/3,1/3,9/35), so the phase criterion matches the complete scans about each corresponding axis. A decoder of the three invariants would have to assign two different fidelities to one input. This collision proves the obstruction for the three specified axes."))),DescribeRole.Theorem))));
}
