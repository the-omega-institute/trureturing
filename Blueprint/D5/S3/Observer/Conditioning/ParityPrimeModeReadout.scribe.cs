using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Conditioning;

internal sealed class ParityPrimeModeReadoutDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Can the real part of a critical-line mode detect a successful six-bit parity fit?",
        H("A real-coordinate test for the parity phase"),
        Blocks(
            Paragraph(Text("At a positive real base b and a complex argument s, let W=b^s/√b. Its phase in turns is x, the fractional part of Im(s) log(b)/(2π). A trial chooses a circle-valued offset and six increments. Each binary word selects a sum of increments. The target is zero for even weight and x for odd weight. Write S(x,r) when some trial places at least 36 of the 64 words within r turns of their targets.")),
            Describe.Lean(DescribeId.Create("parity-prime-mode-readout"),
                DeclarationHandle.Create("D5/S3/Observer/Conditioning/ParityPrimeModeReadout.prime_mode_parity_criterion"),
                H("Two closed bands in a single real coordinate"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, F.Id("b"), Comma, F.Id("s"), Comma, F.Id("r"), Comma, Sp, F.Id("H"), Open, F.Id("b"), Comma, F.Id("s"), Comma, F.Id("r"), Close,
                    Sp, Implies, Sp, Open, F.Id("S"), Open, F.Id("x"), Comma, F.Id("r"), Close, Sp, Iff, Sp,
                    F.Id("A"), Open, F.Id("r"), Comma, F.Id("a"), Close, Close))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("The hypotheses H require b>0 and Re(s)=1/2. A negative radius admits no fit. Every phase fits when r≥1/20. For 0≤r<1/20, the test on a=Re(W) is cos(6πr)≤|a| or |a|≤sin(4πr), including equality at both thresholds. For a prime base and a nontrivial zeta zero, the frozen theorem riemannHypothesis in D5.S3.Zeros.GRH supplies Re(s)=1/2.")),
                    Paragraph(Text("Taking the complex power at a positive base gives b^s=exp(s log b). On the critical line its magnitude is √b, so the normalizing division gives a=cos(Im(s) log b). Removing integer turns preserves the cosine. The absolute value also identifies phases a half turn apart and phases related by reflection.")),
                    Paragraph(Text("Fold x to t between zero and one quarter by these two symmetries. The phase diagram permits a fit exactly when t≤3r or 1/4−t≤2r. On this arc cos(2πt) decreases from one to zero. In the intermediate range 0≤r<1/20, the two boundary values are cos(6πr) and cos(π/2−4πr)=sin(4πr). At radius zero the accepted absolute real coordinates are zero and one."))),
                DescribeRole.Theorem))));
}
