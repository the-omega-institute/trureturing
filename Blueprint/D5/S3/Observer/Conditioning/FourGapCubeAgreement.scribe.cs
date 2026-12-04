using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Conditioning;

internal sealed class FourGapCubeAgreementDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "How many contrast multiples must a six-bit observer separate to recover the optimal integer agreement?",
        H("Four contrast gaps on a six-bit cube"),
        Blocks(
            Paragraph(Text("Fix a binary role table on the full six-bit cube with circle contrast z. A trial predicts a common offset plus one chosen increment for every active bit. Write A(t) for the number of residuals with circle norm at most the fixed nonnegative tolerance ε. The separation hypothesis H(z) means that each multiple kz with 0<|k|≤4 has norm strictly greater than 8ε. Write I(c,e) for exact integer agreement, T(c,e) for the trial installing cz and increments eᵢz, and E(e) for ternary integer slopes.")),
            Describe.Lean(DescribeId.Create("four-gap-cube-agreement"),
                DeclarationHandle.Create("D5/S3/Observer/Conditioning/FourGapCubeAgreement.four_gap_agreement"),
                H("Four contrast gaps suffice for ternary recovery"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, F.Id("t"), Comma, Sp, F.Id("H"), Open, F.Id("z"), Close, Sp, Implies, Sp,
                    Open, Exists, Sp, F.Id("c"), Comma, F.Id("e"), Comma, Sp, F.Id("E"), Open, F.Id("e"), Close, Sp, Land, Sp,
                    F.Id("A"), Open, F.Id("t"), Close, Sp, Le, Sp, F.Id("I"), Open, F.Id("c"), Comma, F.Id("e"), Close, Close, Sp, Land, Sp,
                    Open, Forall, Sp, F.Id("c"), Comma, F.Id("e"), Comma, Sp, F.Id("I"), Open, F.Id("c"), Comma, F.Id("e"), Close, Sp, Le, Sp,
                    F.Id("A"), Open, F.Id("T"), Open, F.Id("c"), Comma, F.Id("e"), Close, Close, Close))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("At or below half the cube a constant majority role suffices. Above half, every direction has an edge whose two endpoints both fit within ε. Subtract their two residuals. The direction increment is within 2ε of the contrast times the difference of the two target digits, an integer in {−1,0,1}.")),
                    Paragraph(Text("For a retained word x subtract its selected integer slope sum from its target digit and call the result L(x). Take two retained words differing in at most three coordinates. The difference of their two integer slope sums has magnitude at most three, and the digits differ by at most one. Consequently the integer label difference has magnitude at most four. On the circle its multiple of the contrast is the difference of two endpoint residuals plus a signed sum of at most three increment errors. The triangle inequality bounds the circle norm by 8ε. The strict separation hypothesis forces the integer label difference to vanish.")),
                    Paragraph(Text("Every strict majority of the six-bit cube is connected by steps changing at most three bits while staying on retained words. Thus one common label c works on the entire retained set. In the reverse direction any integer match installs on the circle as an exact match and survives the closed window. Optimizing the two point counts therefore yields the same value.")),
                    Paragraph(Text("At a nonzero multiple of one fifth of a turn with order five, the least norm of the first four multiples is one fifth. The argument applies to every ε strictly below one fortieth of a turn. The fifth multiple vanishes, so a gap condition extending through the fifth multiple would exclude this example."))),
                DescribeRole.Theorem))));
}
