using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Conditioning;

internal sealed class SeparatedPhaseBinomialLayersDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "How many cube addresses can a common phase sweep place on two target levels?",
        H("Separated eligible layers in a phase sweep"),
        Blocks(
            Paragraph(Text("At Hamming weight k the predicted phase is a+(s+k)z, where s is a starting index. An eligible weight predicts zero or z. Define M as the number of eligible addresses on the m-bit cube, with a new bit repeating the lower-dimensional sweep at adjacent starting indices. Write H for the condition that z, 2z, 3z and 4z are nonzero. Write W when all eligible weights between zero and m differ by at most one.")),
            Describe.Lean(DescribeId.Create("separated-phase-binomial-layers"),
                DeclarationHandle.Create("D5/S3/Observer/Conditioning/SeparatedPhaseBinomialLayers.phase_layer_concentration"),
                H("Eight active bits rule out a strict majority"),
                StatementSource.FromAuthor(Disp(Seq(
                    F.Id("H"), Sp, Implies, Sp, Open, D(8), Sp, Le, Sp, F.Id("m"), Sp, Implies, Sp, F.Id("M"), Sp, Le, Sp,
                    D(1,2,7), Sp, Cdot, Sp, D(2), Caret, Grp(Seq(F.Id("m"), Minus, D(8))), Close, Sp, Land, Sp,
                    Open, D(2), Caret, Grp(F.Id("m")), Sp, Lt, Sp, D(2), F.Id("M"), Sp, Implies, Sp, F.Id("m"), Sp, Le, Sp, D(7), Sp, Land, Sp, F.Id("W"), Close))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("If weights k and k+d are eligible, subtraction gives dz equal to −z, zero or z. For d=2 or 3 this would annihilate one of the first four positive multiples. The eligible layers in any nine-weight window therefore avoid differences two and three.")),
                    Paragraph(Text("The eight-bit multiplicities from weight zero through eight are 1, 8, 28, 56, 70, 56, 28, 8, 1. The kernel checks each Boolean pattern of these nine weights against the two forbidden gaps. The largest admissible sum is 127. It is attained, for example, at weights 3, 4 and 8 with contrast of order five and origin −3z. The same finite check on each of the first eight window lengths shows that any eligible set with more than half the mass lies in two adjacent weights. Fixing every bit outside a chosen eight-bit slice propagates the upper bound to all higher dimensions.")),
                    Paragraph(Text("For a two-level affine fit with more than half its assigned roles matched, a double-hit edge in each coordinate forces slopes zero or ±z. Complementing the bits with negative slopes and removing inactive bits leaves this phase sweep. The theorem bounds the eligible addresses in that reduced sweep. A further comparison with the assigned roles determines the actual matches."))),
                DescribeRole.Theorem))));
}
