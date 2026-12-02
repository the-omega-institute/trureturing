using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Conditioning;

internal sealed class SixPhaseAutocorrelationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "How much of a six-phase relative delay can an observer distinguish from its half turn?",
        H("Six-phase autocorrelation under a half turn"),
        Blocks(
            Paragraph(Text("A common unobserved installation angle leaves a relative phase between a reference and a signal. If two delays are drawn independently from the same law on the six roots of unity, the mass at cyclic lag j is the sum over k of a(k) times a(k+j), with indices taken modulo six. A perpendicular input line adds three to the lag. Let V be half the sum of absolute differences between the two lag histograms.")),
            Describe.Lean(DescribeId.Create("six-phase-half-turn-variation"),
                DeclarationHandle.Create("D5/S3/Observer/Conditioning/SixPhaseAutocorrelation.half_turn_variation"),
                H("The exact readout from three opposite-cell differences"),
                StatementSource.FromAuthor(Disp(Seq(
                    F.Id("V"), Sp, Eq, Sp, F.Id("max"), Open, F.Id("B"), Caret, D(2),
                    Comma, Sp, D(2), F.Id("E"), Sp, Minus, Sp, F.Id("B"), Caret, D(2), Close))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("Set x = a(0) − a(3), y = a(4) − a(1), z = a(2) − a(5). Their sum B is the even mass minus the odd mass. Write E = x² + y² + z² and K = xy + yz + zx. The formula holds for every real input vector. For probability masses V is total variation. If integer input counts have positive total W, divide the displayed value by W².")),
                    Paragraph(Text("Expanding all six cyclic differences gives E, −K, K, −E, K, −K in order. Thus V = E + 2|K|. Since B² = E + 2K, the two signs of K give the displayed maximum. Reading only parity attains the full variation precisely when K is nonnegative. The full variation vanishes exactly when all three opposite input masses agree.")),
                    Paragraph(Text("With input counts (5,0,2,3,2,0), independently drawing and subtracting the two phases gives the six output counts (42,12,24,30,24,12) out of 144. The first three absolute differences from their opposite bins are 12, 12 and 12. Hence V = 36/144 = 1/4. For counts (1,1,0,0,0,0) the parity imbalance vanishes while E = 2, and the normalized total variation is one. These cases show both branches of the maximum. In the equal-clock waist experiment the latent phase bound applies within a single shared preparation. Independent preparations give repeated opportunities to distinguish the routes. https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7353814533"))),
                DescribeRole.Theorem))));
}
