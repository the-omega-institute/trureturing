using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analysis;

internal sealed class RayTransportSquareDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An averaged real transport pairing is a negative square and detects zero line integrals.",
        H("The square in the forward transport coefficient"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("ray-transport-negative-square"),
                DeclarationHandle.Create("D5/S3/Analysis/RayTransportSquare.ray_transport_readout_eq_neg_square_and_zero_iff"),
                H("The averaged transport coefficient detects all zero line integrals"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For each label, integrate its continuous real profile from the initial time to a variable endpoint. Pair that primitive with the profile and multiply by minus one half. Averaging this transport coefficient yields minus one quarter of the integral of the squared full line integral. If the full line integral is continuous and its square is integrable, a label measure positive on every nonempty open set makes the averaged coefficient zero exactly when every line integral is zero.")),
                    Paragraph(Text("The fundamental theorem of calculus makes the profile the derivative of its primitive. Integrating the derivative of half the primitive's square gives the claimed coefficient at either orientation of the time interval. If a line integral is nonzero at any label, its square has strictly positive integral by continuity and positivity on open sets.")),
                    Paragraph(Text("In the radiation scattering calculation, the first correction to a forward plane wave is minus one half of the potential integrated along its ray. Pairing that correction with the potential gives this coefficient. [Finite-amplitude radiation return](https://github.com/the-omega-institute/trureturing-experiments/pull/3388)"))),
                DescribeRole.Theorem)
        ), []));
}
