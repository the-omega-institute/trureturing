using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Conditioning;

internal sealed class BilateralOddRectanglesDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "How many bilateral Boolean ports must survive to expose one unit of phase contrast?",
        H("The sharp retained-port threshold for the bilateral inner product"),
        Blocks(
            Paragraph(Text("Each of the left and right words has n bits. Put N=2ⁿ, so there are N rows indexed by right words r and N columns indexed by left words x. The role is the parity of the number of positions occupied in both words, lifted to the integer zero or one. A mask M specifies which left words remain in each row. Write K(M) for its total retained count. A primitive rectangle P(M) consists of edges in two distinct rows that toggle the same left bit i from zero to one and whose forward integer role differences differ by ±1. NoPrimitive(Z) means that Z contains no primitive rectangle. The starting left words in the two rows may differ.")),
            Describe.Lean(DescribeId.Create("bilateral-odd-rectangles"),
                DeclarationHandle.Create("D5/S3/Observer/Conditioning/BilateralOddRectangles.sharp_odd_rectangle_threshold"),
                H("The zero-role mask is largest among masks without primitive contrast"),
                StatementSource.FromAuthor(Disp(Seq(
                    Open, F.Id("N"), Caret, D(2), Plus, F.Id("N"), Sp, Lt, Sp, D(2), F.Id("K"), Open, F.Id("M"), Close, Sp, Implies, Sp,
                    F.Id("P"), Open, F.Id("M"), Close, Close, Sp, Land, Sp, Exists, Sp, F.Id("Z"), Comma, Sp,
                    F.Id("NoPrimitive"), Open, F.Id("Z"), Close, Sp, Land, Sp, D(2), F.Id("K"), Open, F.Id("Z"), Close, Sp,
                    Eq, Sp, F.Id("N"), Caret, D(2), Plus, F.Id("N")))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("A row holding strictly more than N/2 left words contains both endpoints of an edge in each bit direction. Otherwise the retained set and its image under that bit flip would be disjoint sets of equal size. Two such rows differ at some bit i in their right words. Flipping left bit i changes the role by zero in the row with rᵢ=0, and by +1 or −1 in the row with rᵢ=1. The two retained edges thus give primitive contrast. A mask without it has at most one strict-majority row. That row retains at most N and each other row at most N/2, giving 2K≤N²+N.")),
                    Paragraph(Text("Take the mask Z of all zero-role ports. The empty right word gives N zero roles. In every other row, toggling a set bit of the right word in the left register bijects the zero-role and one-role columns. The row contributes exactly N/2. Every retained corner has role zero, so this mask has no primitive rectangle and attains the bound. With three bits on each side, 36 ports may all miss primitive contrast and every 37 ports contain it.")),
                    Paragraph(Text("For a multiplicative phase instrument, the two forward edge quotients carry the same left-bit nuisance factor. Their ratio cancels it and all shared factors, while the role phase is raised to the integer contrast ±1. This application uses the same left-bit phase on both retained edges. The combinatorial theorem measures the role contrast directly. https://github.com/the-omega-institute/trureturing-books/issues/6171#issuecomment-7359386214"))),
                DescribeRole.Theorem))));
}
