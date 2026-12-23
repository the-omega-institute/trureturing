using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Conditioning;

internal sealed class BooleanCubePhaseMajorityDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Can complex phase factors improve the closest affine sign fit on an entire Boolean cube?",
        H("Majority agreement forces a real affine sign fit"),
        Blocks(
            Paragraph(Text("Take the complete n-dimensional Boolean cube with addresses indexed by subsets of the n bits. Fix an arbitrary target sign at each address. A fit f predicts c times the product of its selected complex bit factors. Let A(f) count exact matches and N=2ⁿ. Write S(f) when c and every bit factor belong to {1,−1}. Write R(f,s) for another fit s to the same unchanged target sign table.")),
            Describe.Lean(DescribeId.Create("boolean-cube-phase-majority"),
                DeclarationHandle.Create("D5/S3/Observer/Conditioning/BooleanCubePhaseMajority.signed_fit_dominates"),
                H("Every complex fit is dominated by a sign fit"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, F.Id("f"), Comma, Sp, Open, F.Id("N"), Sp, Lt, Sp, D(2), F.Id("A"), Open, F.Id("f"), Close, Sp,
                    Implies, Sp, F.Id("S"), Open, F.Id("f"), Close, Close, Sp, Land, Sp, Exists, Sp, F.Id("s"), Comma, Sp,
                    F.Id("R"), Open, F.Id("f"), Comma, F.Id("s"), Close, Sp, Land, Sp, F.Id("S"), Open, F.Id("s"), Close, Sp,
                    Land, Sp, F.Id("A"), Open, F.Id("f"), Close, Sp, Le, Sp, F.Id("A"), Open, F.Id("s"), Close))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("Flipping a fixed coordinate partitions the cube into disjoint pairs. A strict majority contains both endpoints of at least one such pair in each coordinate direction. The prediction on the endpoint containing that bit is the other prediction times its coordinate factor. When both predictions equal target signs, the coordinate factor is itself a sign. This argument uses no assumption on the moduli of the complex factors. One matched vertex then forces the common offset to be a sign as well.")),
                    Paragraph(Text("If a fit matches at most half the table, either the constant positive fit or the constant negative fit matches at least as many addresses. Above half the existing fit already consists entirely of signs. At exactly half a nonsign coordinate can persist. With constant positive targets and one bit factor i, all addresses where that coordinate is absent match and all where it is present miss. The other factors and the offset equal one.")),
                    Paragraph(Text("Encoding −1 by one and +1 by zero turns the product of selected sign factors and the offset into an affine Boolean parity. On all 64 six-bit addresses the least Hamming distance to arbitrary unit phase fits therefore agrees with the distance to the first-order Reed–Muller code. Other restrictions on the phase factors and partial address menus change the admissible family. https://github.com/the-omega-institute/trureturing-books/issues/6171#issuecomment-7359386214"))),
                DescribeRole.Theorem))));
}
