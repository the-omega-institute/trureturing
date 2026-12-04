using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Conditioning;

internal sealed class ParityHopfDescentDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Can every Hopf ray probe together recover the six-bit quarter-turn count?",
        H("Two marks on one right-phase circle"),
        Blocks(
            Paragraph(Text("Choose a unit quaternion x. Mark it by right multiplication with cos(2πt)+i sin(2πt), and let R(x,t) record its two-term ray kernel against every unit quaternion probe. Write N(t,r) for the number of the four quarter-shifted contrasts at which some six-bit affine circle trial matches at least 36 parity targets within r turns. The fit may be chosen separately at each contrast.")),
            Describe.Lean(DescribeId.Create("parity-hopf-descent"),
                DeclarationHandle.Create("D5/S3/Observer/Conditioning/ParityHopfDescent.hopf_parity_obstruction"),
                H("Indistinguishable ray profiles with different counts"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, F.Id("x"), Comma, F.Id("r"), Comma, Sp, F.Id("L"), Open, F.Id("R"), Comma, F.Id("x"), Comma, F.Id("r"), Close))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("For every unit quaternion x and real radius r, the law L says that the complete ray profile is constant along the right-phase fibre. A decoder from that profile to the quarter-orbit count, correct for every real mark on the fibre, exists exactly when r<0 or r≥1/20. The specific zero and eighth-turn marks have counts four and zero, respectively, exactly when 0≤r<1/24.")),
                    Paragraph(Text("Right multiplication by a complex phase preserves the ray kernel against every probe. At a negative radius all four-view counts are zero. From radius 1/20 every contrast succeeds, so all counts are four. In each range a constant decoder works for every real mark.")),
                    Paragraph(Text("Throughout 0≤r<1/20 the zero mark has four successful views. The one-tenth-turn mark has fewer than four because 2r<1/10 and 3r<3/20. Identical full ray profiles at these fixed marks therefore exclude a decoder. At r=1/24 the eighth-turn mark already has four successful views, and the one-tenth-turn mark still distinguishes the counts."))),
                DescribeRole.Theorem))));
}
