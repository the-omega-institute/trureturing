using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions;

internal sealed class NoisyPuncturedParityDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "How much full-page information can remain when single-exposure deletions differ slightly?",
        H("Sharp error bounds for the two spin pages"),
        Blocks(
            Paragraph(Text("Each route uses two fixed native bilateral gates. Write D for its weight minus the complementary route's weight. The variation after deleting coordinate i is one half of the sum of the absolute edge discrepancies D(x)+D(flipᵢ x), counting each edge fiber once. Reversing every selected gate preserves the complete relative rotations, so these are the variation measurements on the actual binary route charts.")),
            Describe.Lean(DescribeId.Create("noisy-punctured-parity"),
                DeclarationHandle.Create("D5/S3/Geometry/UnitQuaternions/NoisyPuncturedParity.noisy_punctured_parity"),
                H("Even lengths control the full error and odd lengths control error modulo parity"),
                StatementSource.FromAuthor(Disp(Seq(F.Id("noiseLaw"), Open, F.Id("e"), Comma, Sp, F.Id("measured"), Open, F.Id("e"), Close, Close))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("At even length, the complete signed total variation is at most the sum of the measured deletion variations. At odd length, multiply D by the full parity character and take a median c of the resulting route values. Such a median exists, and every such c bounds one half of the L1 distance from D to c times the parity character by one half of the same sum. Normalized examples with two and three exposures show that the universal constants one and one half are sharp.")),
                    Paragraph(Text("Multiplying D by the parity character turns the deletion measurements into edge gradients. At even length the transformed discrepancy is opposite at antipodal vertices, and an opposite-corner path gives the bound. At odd length it is antipodally invariant. The nonconstant even Walsh modes have cube Laplacian eigenvalue at least four. Applying the spectral bound to characteristic functions and integrating the boundaries of the level sets around a median yields the L1 inequality. Each strict side of any median contains at most half the routes, including when the middle two values differ and the median ranges over an interval."))),
                DescribeRole.Theorem))));
}
