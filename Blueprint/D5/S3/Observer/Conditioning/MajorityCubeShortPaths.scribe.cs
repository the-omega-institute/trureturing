using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Conditioning;

internal sealed class MajorityCubeShortPathsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "How far must a local comparison reach to determine whether a majority of retained six-bit ports all have the same label?",
        H("Local equality on the six-bit address cube"),
        Blocks(
            Paragraph(Text("For a preparation p let N(p) be its number of retained ports, and A(p) the number of distinct integer labels on them. Let C(r,p) mean that every pair of retained ports differing in at most r bits has equal labels.")),
            Describe.Lean(DescribeId.Create("majority-cube-short-paths"),
                DeclarationHandle.Create("D5/S3/Observer/Conditioning/MajorityCubeShortPaths.majority_label_count"),
                H("Three-bit comparisons determine a majority label"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, F.Id("p"), Comma, Sp, Num(32), Sp, Lt, Sp, F.Id("N"), Open, F.Id("p"), Close,
                    Sp, Land, Sp, F.Id("C"), Open, Num(3), Comma, F.Id("p"), Close, Sp, Implies, Sp,
                    Open, F.Id("A"), Open, F.Id("p"), Close, Sp, Eq, Sp, Num(1), Sp, Land, Sp,
                    Exists, Sp, F.Id("q"), Comma, Sp, F.Id("N"), Open, F.Id("q"), Close, Sp, Eq, Sp, Num(43),
                    Sp, Land, Sp, F.Id("C"), Open, Num(2), Comma, F.Id("q"), Close, Sp, Land, Sp,
                    F.Id("A"), Open, F.Id("q"), Close, Sp, Eq, Sp, Num(2), Close))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("The 64 words form 32 pairs of bitwise complements. More than 32 retained words contain a complete pair. Translate it to the all-zero and all-one words by XOR. Every word lies within distance three of one endpoint.")),
                    Paragraph(Text("Each of the 20 weight-three words bridges the endpoints. For a second family choose a two-element set S of coordinate positions containing no diametrically opposite pair on the six-cycle. There are 12 choices. Rotate S by three positions and take its complement T. The set T contains S, so the route from the empty word through S and T to the full word has step lengths two, two and two. Its interior words have weights two and four. They are distinct across the 12 choices and disjoint from all 20 middle words. Erasing at most 31 ports leaves one complete route. Equality propagates first between the antipodes and then to every retained word.")),
                    Paragraph(Text("Retain zero and the 42 words of weight at least three. Label zero by one and every other retained word by zero. The zero word is isolated for radius two, so both labels persist while every retained pair at distance at most two agrees."))),
                DescribeRole.Theorem))));
}
