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
            Paragraph(Text("Write a unit quaternion as q=(w,v), and take its raw fidelity to be s=w². A unit pilot about the reference axis n has coordinates (x,yn), with x²+y²=1. The scalar part of its Hamilton product with q is z=wx−(n·v)y. The calibrated instrument reads 8z⁴−6z². Two signals agree on this axis when one full curve becomes the other after rotating (x,y) by a single phase, fixed throughout that curve. Different axes may have independent phases. https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7330686245")),
            Paragraph(Text("Define A(n)=w²+(n·v)². For three row axes of any oriented orthonormal frame, write T for the sum of their A values.")),
            Describe.Lean(DescribeId.Create("frame"),DeclarationHandle.Create(Prefix+"frame_recovery"),
                H("The phase invariant and the orthonormal reconstruction"),
                StatementSource.FromAuthor(Disp(Seq(F.Id("T"),Sp,Eq,Sp,Num(1),Sp,Plus,Sp,Num(2),F.Id("s")))),
                AssessedProvenance.FromRepo(),Blocks(
                    Paragraph(Text("Write a=w and b=n·v. Five unit pilot samples at (1,0), (0,1), (3/5,4/5), (3/5,−4/5) and (4/5,3/5) recover the two highest-harmonic coordinates a⁴−6a²b²+b⁴ and −4ab(a²−b²). Their squared length is (a²+b²)⁴. A phase shift rotates the pair (a,b) while preserving its squared length. Conversely, pairs with the same positive squared length are related by an explicit planar rotation, and when the common length is zero the two traces both vanish. Thus equal A is exactly equivalent to equal traces up to phase. Parseval's identity gives T=3w²+‖v‖²=1+2s, so full trace equality on the three frame axes implies equal raw fidelity."))),DescribeRole.Theorem),
            Paragraph(Text("Independent line directions can behave differently. Normalize the rows (1,1,−1), (1,−1,1) and (3,1,−5). Let N denote the assertion that one decoder of the three invariants recovers raw fidelity for every word in the native Hurwitz half-units.")),
            Describe.Lean(DescribeId.Create("oblique"),DeclarationHandle.Create(Prefix+"native_obstruction"),
                H("An independent oblique installation with a native collision"),
                StatementSource.FromAuthor(Disp(Seq(Neg,Sp,F.Id("N")))),
                AssessedProvenance.FromRepo(),Blocks(
                    Paragraph(Text("The row determinant before normalization is 8. The normalized axes remain independent. The all-positive native letter gives q=(1+i+j+k)/2. The word with imaginary sign triples (+,−,−) and (+,+,−) has Hamilton product q′=i. The two raw fidelities are 1/4 and 0. Both signals give A=(1/3,1/3,9/35), so the phase criterion matches the complete scans about each corresponding axis. A decoder of the three invariants would have to assign two different fidelities to one input. These oblique directions specify a single installation. The source also discusses the classification of other real installations."))),DescribeRole.Theorem))));
}
