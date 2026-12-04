using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Conditioning;

internal sealed class ParityQuarterOrbitDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Which quarter-turn views of the same phase admit a six-bit parity fit?",
        H("Counting four views from a squared complex phase"),
        Blocks(
            Paragraph(Text("A fit chooses one circle-valued offset and six increments. A word of even weight has target zero and a word of odd weight has target x turns. Count a view as successful when some fit matches at least 36 of the 64 targets with circular error at most r. Starting at t between zero and one quarter turn, test the four contrasts t+k/4 for k=0,1,2,3. Let N(t,r) count the successful views. Each view can choose its own fit.")),
            Describe.Lean(DescribeId.Create("parity-quarter-orbit"),
                DeclarationHandle.Create("D5/S3/Observer/Conditioning/ParityQuarterOrbit.quarter_orbit_count"),
                H("The common core and the two-view shell"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, F.Id("p"), Comma, Sp, F.Id("H"), Open, F.Id("p"), Close,
                    Sp, Implies, Sp, F.Id("Q"), Open, F.Id("R"), F.Id("p"), Close, Sp, Eq, Sp,
                    F.Id("Q"), Open, F.Id("p"), Close, Sp, Land, Sp, F.Id("N"), Open, F.Id("p"), Close,
                    Sp, Eq, Sp, F.Id("C"), Open, F.Id("p"), Comma, F.Id("Q"), Open, F.Id("p"), Close, Close, Sp, Land, Sp, F.Id("D"), Open, F.Id("Q"), Open, F.Id("p"), Close, Close, Sp, Eq, Sp, F.Id("d"), Open, F.Id("p"), Close))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("For 0≤t≤1/4 and any real radius r, set W=exp(2πit), put Q=|Im(W²)| and d=arcsin(Q)/(4π). The count is four when d≤2r or 1/4−d≤3r. Otherwise it is two when d≤3r and zero in the remaining cases. The second four-view condition includes the point d=1/8 at r=1/24. Every comparison includes equality.")),
                    Paragraph(Text("In the formula D(a)=arcsin(a)/(4π). The distance d is the smaller of t and 1/4−t. Since 0≤4πd≤π/2 and Q=sin(4πd), the inverse sine recovers d. Two opposite views exchange the roles of these two distances when the phase shifts by one quarter turn. Counting both pairs accounts for overlap at larger radii.")),
                    Paragraph(Text("Squaring W doubles its angle, so Q=|sin(4πt)|. Adding a quarter turn negates the sine and preserves its absolute value."))),
                DescribeRole.Theorem))));
}
