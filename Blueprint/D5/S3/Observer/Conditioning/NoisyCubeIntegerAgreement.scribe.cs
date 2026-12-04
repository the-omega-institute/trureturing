using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Conditioning;

internal sealed class NoisyCubeIntegerAgreementDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "How much angular error leaves the optimal agreement on a two-level Boolean cube unchanged?",
        H("A gap around the relevant contrast multiples"),
        Blocks(
            Paragraph(Text("Fix a binary role table on the full n-bit cube with circle contrast z. A trial predicts a common offset plus one chosen increment for every active bit. Write A(t) for the number of residuals with circle norm at most the fixed nonnegative tolerance ε. The separation hypothesis H(z) means that for n≥2 each multiple kz with 0<|k|≤n has norm strictly greater than 2nε. For zero or one bit every binary role table has an exact ternary affine fit, so every contrast and nonnegative tolerance is allowed. Write I(c,e) for exact integer agreement, T(c,e) for the trial installing cz and increments eᵢz, and E(e) for ternary integer slopes.")),
            Describe.Lean(DescribeId.Create("noisy-cube-integer-agreement"),
                DeclarationHandle.Create("D5/S3/Observer/Conditioning/NoisyCubeIntegerAgreement.stable_agreement_comparison"),
                H("Ternary integer slopes dominate a noisy circle trial"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, F.Id("t"), Comma, Sp, F.Id("H"), Open, F.Id("z"), Close, Sp, Implies, Sp,
                    Open, Exists, Sp, F.Id("c"), Comma, F.Id("e"), Comma, Sp, F.Id("E"), Open, F.Id("e"), Close, Sp, Land, Sp,
                    F.Id("A"), Open, F.Id("t"), Close, Sp, Le, Sp, F.Id("I"), Open, F.Id("c"), Comma, F.Id("e"), Close, Close, Sp, Land, Sp,
                    Open, Forall, Sp, F.Id("c"), Comma, F.Id("e"), Comma, Sp, F.Id("I"), Open, F.Id("c"), Comma, F.Id("e"), Close, Sp, Le, Sp,
                    F.Id("A"), Open, F.Id("T"), Open, F.Id("c"), Comma, F.Id("e"), Close, Close, Close))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("At or below half the cube a constant majority role suffices. Above half, every direction has an edge whose two endpoints both fit within ε. Subtract their two residuals. The direction increment is within 2ε of the contrast times the difference of the two target digits, an integer in {−1,0,1}.")),
                    Paragraph(Text("Choose one fitted reference address y and let c be its target digit minus the sum of its integer slopes. First compare any two retained addresses at Hamming distance d<n. The two endpoint residuals contribute at most 2ε. The bitwise errors cancel on common coordinates, and each differing coordinate costs at most 2ε. The residual integer k satisfies |k|≤d+1 and the norm of kz is at most 2(d+1)ε. Strict separation forces k=0. Two antipodal addresses share the label as well: a strict majority contains a third address, which differs from each endpoint in fewer than n coordinates. Thus every retained address satisfies the same integer affine equality.")),
                    Paragraph(Text("Installing an integer fit on the circle keeps every exact match inside the closed error window. The two inequalities therefore give equal best scores. The tolerable range uses a sufficient uniform reserve. In six bits a gap larger than 12ε through the sixth multiple suffices for the 729 slope vectors. In two bits equality can fail. With the XOR role, z=3/8, ε=1/16, origin −1/16 and increments 1/2, all four residuals have norm 1/16. An integer affine prediction satisfies the parallelogram identity and cannot match all four XOR values."))),
                DescribeRole.Theorem))));
}
