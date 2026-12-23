using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions;

internal sealed class WrongTurnParitySeparationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Which additional event separates two wrong charts that fit their own dwell laws?",
        H("The parity of the proposed fixed axes calibrates both fits"),
        Blocks(
            Paragraph(Text("The two candidate native right half-turns fix axes i and j, respectively. Keep all three one-bit marginals in one global order and record a fourth event, the exclusive-or of the reported i and j bits. Its native preimage is the original k bit for either turn. Given dwell time x, the three clock bits have independent Bernoulli weights with parameters ax, bx and cx. A probability interpretation uses probability dwell laws and parameters between zero and one almost surely.")),
            Describe.Lean(DescribeId.Create("wrong-turn-parity-separation"),
                DeclarationHandle.Create("D5/S3/Geometry/UnitQuaternions/WrongTurnParitySeparation.wrong_turn_parity_separation"),
                H("One linear contrast separates the two wrong half-turns at prime rates"),
                StatementSource.FromAuthor(Disp(Seq(F.Id("comparisonLaw"),Open,F.Id("e"),Comma,Sp,F.Id("observation"),Open,F.Id("e"),Close,Close))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("Write I, J and K for the three global marginals and Z for the extra parity probability. With either chart, Z equals c times its own mean dwell duration. Set A = aI + bJ − cK. The contrast is cA − b(a+b−c)Z. For the i turn it equals c(a−b)(a+b−c) times the first law's mean. For the j turn it vanishes for every fitted duration law. Both laws have integrable first and second moments.")),
                    Paragraph(Text("Take a, b and c to be the logarithms of primes p, q and t divided by pi. If p and q differ, the logarithmic difference is nonzero, and the prime t cannot equal the composite pq. A nonzero first-chart mean then separates the two fits. For any equal-mass distributions on the observed eight masks that realize these readings, the signal's absolute value is bounded by their total variation times the range of the linear score on those masks."))),
                DescribeRole.Theorem))));
}
