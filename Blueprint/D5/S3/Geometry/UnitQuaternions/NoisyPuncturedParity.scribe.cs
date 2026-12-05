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
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cut-walsh-spectrum"),
                DeclarationHandle.Create("D5/S3/Geometry/UnitQuaternions/NoisyPuncturedParity.cut_walsh_spectrum"),
                H("The signed cut on the exposure cube"),
                StatementSource.FromAuthor(Disp(Seq(F.Id("cutSpectrumLaw"), Open, F.Id("A"), Comma, Sp, F.Id("cutCoefficient"), Open, F.Id("A"), Close, Close))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("Give the selected routes sign +1 and every unselected route sign −1. With N equal to the number of routes, divide the counting-measure Walsh coefficients by N to reconstruct these signs. The squares of the normalized coefficients sum to one, while the unnormalized constant coefficient is twice the number of selected routes minus N.")),
                    Paragraph(Text("The weighted sum of squared coefficients measures the directed boundary. Complementing all coordinates preserves membership exactly when every odd-degree coefficient vanishes. In that case the boundary is at least eight times the number selected times the unselected fraction. The coordinate-flip and complement identities for Walsh characters reveal which coefficients contribute."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("twist-translation-readout"),
                DeclarationHandle.Create("D5/S3/Geometry/UnitQuaternions/NoisyPuncturedParity.twist_translation_readout"),
                H("Changes under a translation of the parity-twisted page difference"),
                StatementSource.FromAuthor(Disp(Seq(F.Id("translationLaw"), Open, F.Id("e"), Comma, Sp, F.Id("measured"), Open, F.Id("e"), Close, Close))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("The distance of the twisted reading from a center gives twice the parity error. Its antipodal value changes by the sign determined by the length. Flipping one coordinate contributes exactly four times its measured deletion variation when all vertices are summed. A path flipping a mask of coordinates adds at most the corresponding edge totals. This last comparison allows odd-length analyses to select paths avoiding a missing channel."))),
                DescribeRole.Theorem))));
}
