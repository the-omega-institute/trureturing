using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Conditioning;

internal sealed class QuarterTurnParityNoiseDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Near a quarter turn, how much angular noise allows 36 of the 64 parity addresses to agree?",
        H("The first extra parity match"),
        Blocks(
            Paragraph(Text("A preparation p predicts the sum of a common circle offset and one increment for each active bit. Its target is zero at even weights and x turns at odd weights. A(p) counts residuals of circle norm at most r. A quarter-step preparation Q(x,r) uses six increments of one quarter and the common origin x/2−5/8. Set T(x)=|4x−1|/8.")),
            Describe.Lean(DescribeId.Create("quarter-turn-parity-noise"),
                DeclarationHandle.Create("D5/S3/Observer/Conditioning/QuarterTurnParityNoise.parity_noise_threshold"),
                H("The sharp noise radius on a closed phase arc"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, F.Id("p"), Comma, Sp, F.Id("H"), Open, F.Id("x"), Comma, F.Id("r"), Close, Sp, Implies, Sp,
                    Open, Num(36), Sp, Le, Sp, F.Id("A"), Open, F.Id("p"), Close, Sp, Implies, Sp,
                    F.Id("T"), Open, F.Id("x"), Close, Sp, Le, Sp, F.Id("r"), Close, Sp, Land, Sp,
                    Open, F.Id("T"), Open, F.Id("x"), Close, Sp, Le, Sp, F.Id("r"), Sp, Implies, Sp,
                    Num(36), Sp, Le, Sp, F.Id("A"), Open, F.Id("Q"), Open, F.Id("x"), Comma, F.Id("r"), Close, Close, Close))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("The condition H(x,r) means that r is nonnegative and 1/5 ≤ x ≤ 2/7. On this arc, among the distances from x, 2x, 3x and 4x to the integers the smallest is |4x−1|. Indeed x is at least |4x−1|, as are both 2x and 1−2x and the third distance 1−3x. If r<T(x) the four separated multiples give an ordinary integer fit attaining at least the noisy score.")),
                    Paragraph(Text("Every exact integer match remains exact when the affine coefficients are installed on a reference circle with contrast one fifth. At that contrast the established parity spectrum caps every six-bit circle trial at 35. Therefore a noisy score of 36 requires r ≥ T(x).")),
                    Paragraph(Text("For the quarter-step fit put u=(x−1/4)/2. The signed residuals at weights two, three and six have representatives u, −u and u+1 respectively. Each has circle norm |u|=T(x). The three layers contain 15, 20 and 1 addresses, giving 36 hits even at equality. At x=1/4 the radius is zero. At the two endpoints the fourth distance ties another distance, and the closed noise window still admits the same 36-word construction."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("quarter-fit-response"),
                DeclarationHandle.Create("D5/S3/Observer/Conditioning/QuarterTurnParityNoise.quarter_fit_response"),
                H("Two residual distances for a quarter-step preparation"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, F.Id("p"), Comma, Sp, F.Id("quarterResponseLaw"), Open, F.Id("A"), Comma, F.Id("p"), Close))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("For any real contrast and radius put u=(x−1/4)/2 and let ‖·‖ denote distance to the nearest integer. The 36 addresses of weights two, three and six have residual norm ‖u‖. The remaining 28 have residual norm ‖u+1/2‖. The score adds 36 when the first distance is at most r and 28 when the second is at most r. If the two distances coincide the closed window collects both groups at once. Applying this count on the quarter-turn arc recovers the attaining trial in the preceding theorem."))),
                DescribeRole.Theorem))));
}
