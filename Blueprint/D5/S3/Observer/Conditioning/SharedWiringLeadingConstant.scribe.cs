using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Conditioning;

internal sealed class SharedWiringLeadingConstantDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "How large can the ratio of the input error to the square root of the joint error stay as the noise vanishes?",
        H("A sharp small-noise coefficient from two reflection pairs"),
        Blocks(
            Paragraph(Text("Draw two independent samples and apply one common fair reflection bit to their labels. Compare two such ordered pair laws in total variation, calling their distance δ. The input error d compares the original single-sample laws after choosing the better of the two global orientations.")),
            Describe.Lean(DescribeId.Create("shared-wiring-leading-constant"),
                DeclarationHandle.Create("D5/S3/Observer/Conditioning/SharedWiringLeadingConstant.shared_wiring_leading_constant"),
                H("The leading inverse coefficient equals one"),
                StatementSource.FromAuthor(Disp(Seq(F.Id("sharpLaw"), Open, F.Id("W"), Comma, Sp, F.Id("observed"), Open, F.Id("W"), Close, Close))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("For every positive ε, every finite calibrated alphabet satisfies d ≤ (1+ε)√δ when δ ≤ ε². On a single four-label design, for every prescribed δ in the closed unit interval there are probability inputs with joint error exactly δ and input error exactly √δ. These two estimates identify the sharp uniform leading coefficient.")),
                    Paragraph(Text("Partition the four labels into two pairs and let the wiring swap both pairs at once. For s equal to the square root of the prescribed joint error, set a = (1+s)²/4, b = (1−s)²/4 and c = (1−s²)/4. The two laws (a,b,c,c) and (c,c,a,b) each have total mass one. Since b ≤ c ≤ a, both orientations give input distance a−b = s. In the joint difference the off-diagonal entries vanish by ab = c² and the two-pair symmetry. Its diagonal is (s²/2,s²/2,−s²/2,−s²/2), giving joint variation s². At s = 0 both laws are uniform. At s = 1 they are point masses on different flip pairs."))),
                DescribeRole.Theorem))));
}
