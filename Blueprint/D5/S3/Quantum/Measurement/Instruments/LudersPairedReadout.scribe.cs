using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement.Instruments;

internal sealed class LudersPairedReadoutDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Measurement/Instruments/LudersPairedReadout.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two calibrated rank-one readouts share a single unknown post-unitary in a binary Lüders instrument.",
        H("Recovering the strength from two readout axes"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("luders-paired-readout"),
                DeclarationHandle.Create(Module + "maximum_readout_quotient"),
                H("The largest transverse quotient determines the strength"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The branch averages on positive X and Y form the rows of A. The calibrated Bloch Gram "
                    + "matrix G is positive definite for nonparallel axes. A common conjugation preserves G. "
                    + "For any nonzero coefficient vector, the transverse quotient is at most one minus "
                    + "the squared strength. A nonzero vector that cancels the longitudinal readout "
                    + "coordinate attains this bound, including at strengths zero and one."))),
                DescribeRole.Theorem))));
}
