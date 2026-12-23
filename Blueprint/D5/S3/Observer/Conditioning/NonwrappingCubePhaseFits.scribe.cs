using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Conditioning;

internal sealed class NonwrappingCubePhaseFitsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "When do arbitrary phase increments improve agreement with a two-level target on a Boolean cube?",
        H("Lifting a majority of circle matches to integer matches"),
        Blocks(
            Paragraph(Text("Fix a binary role table on the full n-bit cube and a contrast z on the additive real circle. The target at address x is its role digit times z. A trial t predicts a common circle offset plus the increments of the bits selected by x. Write A(t) for its number of exact matches. Write H(z) when kz=0 and |k|≤n+1 imply k=0. For integer offset c and integer slopes e, I(c,e) counts exact integer matches to the role digits. The trial T(c,e) installs cz and the increments eᵢz on the same target. Let E(e) say that each integer slope has absolute value at most one.")),
            Describe.Lean(DescribeId.Create("nonwrapping-cube-phase-fits"),
                DeclarationHandle.Create("D5/S3/Observer/Conditioning/NonwrappingCubePhaseFits.integer_phase_fit_comparison"),
                H("Ternary integer slopes attain the best phase agreement"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, F.Id("t"), Comma, Sp, F.Id("H"), Open, F.Id("z"), Close, Sp, Implies, Sp,
                    Open, Exists, Sp, F.Id("c"), Comma, F.Id("e"), Comma, Sp, F.Id("E"), Open, F.Id("e"), Close, Sp, Land, Sp,
                    F.Id("A"), Open, F.Id("t"), Close, Sp, Le, Sp, F.Id("I"), Open, F.Id("c"), Comma, F.Id("e"), Close, Close, Sp, Land, Sp,
                    Open, Forall, Sp, F.Id("c"), Comma, F.Id("e"), Comma, Sp, F.Id("I"), Open, F.Id("c"), Comma, F.Id("e"), Close, Sp, Le, Sp,
                    F.Id("A"), Open, F.Id("T"), Open, F.Id("c"), Comma, F.Id("e"), Close, Close, Close))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("If at most half the addresses match, a constant majority role achieves at least that score. Above half, flip one bit to pair off all addresses. Each direction has an edge with both endpoints matched. Its phase increment is the difference between two role digits times z, so it has an integer slope in {−1,0,1}.")),
                    Paragraph(Text("Pick any matched reference address y. Its digit minus the sum of its integer slopes gives an offset c. At another matched address x, subtract the reference equation. Every differing bit contributes at most one to the absolute difference of the slope sums. Subtracting the role difference adds at most one more. The resulting integer has absolute value at most n+1 and annihilates z. By H(z) it vanishes as an integer, so x remains a match. Conversely, multiplying any exact integer fit equation by z gives the corresponding circle equality.")),
                    Paragraph(Text("In six bits the ternary slopes give 729 possibilities. For a fixed slope vector, the best offset is a most frequent value among the 64 differences between a target digit and the corresponding sum of slopes. The hypothesis holds for infinite-order contrast and for finite order greater than seven. https://github.com/the-omega-institute/trureturing-books/issues/6171#issuecomment-7359386214"))),
                DescribeRole.Theorem))));
}
