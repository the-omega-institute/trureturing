using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions;

internal sealed class PairedHopfSupportDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "How far apart can two readings on the same input move when the gate and the Hopf map exchange places?",
        H("Sharp intervals for the paired Hopf order comparison"),
        Blocks(
            Paragraph(Text("Choose a single native gate g=(h,k), where h and k each have real part 1/2 and three independently signed imaginary coordinates of magnitude 1/2. Write G(x)=hxk̄ and H(x)=xi x̄. For a unit quaternion x, define C(x)=‖H(G(x))−G(H(x))‖². The two routes supply the spinors x and sx with the fixed relative spin s=(180−19i)/181. Both use the same gate address. Their observed signed difference is D(x)=C(sx)−C(x). The common frame and this specified phase fix the numerical scale. https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7326479938")),
            Paragraph(Text("Set a=k̄h, t=ī k̄ik and v=s̄as−a. The pointer u=xtx̄ ranges over the pure unit sphere. Define n=16(aⱼ²+aₖ²). The attainable readings form a closed interval with half-width (76/181)√(n/16). Let P denote the identity D(x)=−2⟨v,u⟩ for every address and input. Let R denote the stated equality of the attainable set and that closed interval for every address. Let N denote the assertion that n assumes exactly 0, 8 and 16 with multiplicities 16, 32 and 16, respectively.")),
            Describe.Lean(DescribeId.Create("paired-range"),DeclarationHandle.Create("D5/S3/Geometry/UnitQuaternions/PairedHopfSupport.paired_range"),
                H("Every value between the two sharp extremes occurs"),
                StatementSource.FromAuthor(Disp(Seq(F.Id("P"),Sp,Land,Sp,F.Id("R"),Sp,Land,Sp,F.Id("N")))),
                AssessedProvenance.FromRepo(),Blocks(
                    Paragraph(Text("Unitary multiplication transports each squared chord C(x) to ‖a−u‖². Expanding the two chords gives the projection P. Direct conjugation by s makes v transverse and gives ‖v‖²=(38/181)²(aⱼ²+aₖ²). Thus each visible interval has endpoints ±76/(181√2) or ±76/181. The other addresses are silent on every input.")),
                    Paragraph(Text("To realize a unit pure target y, normalize y+t whenever y+t is nonzero. The identity (y+t)t=y(y+t) gives the desired conjugation. For y=−t, the axis i reverses the transverse vector t. For any requested d inside the interval, choose the transverse part of y parallel to v with dot product −d/2 and use its i component to complete the unit norm. The endpoints and zero-width case are included. Every address is uniquely determined by its signed image of i and a free bit. A pair of addresses is therefore determined by the first address, the free bit of the second, and two flags specifying agreement of the transverse axes and signs. Each flag pair has 8·2=16 lifts. Coincident axes and signs give zero width, opposite signs on the same axis give maximal width, and different axes give the intermediate width for either sign relation."))),DescribeRole.Theorem))));
}
