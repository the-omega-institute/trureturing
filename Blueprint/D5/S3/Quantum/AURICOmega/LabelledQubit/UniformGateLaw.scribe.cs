using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.LabelledQubit;

internal sealed class UniformGateLawDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Sample the addresses independently and uniformly from the 64 native choices. Observing the inverse product at the axis produces an infinite sequence of co-moving rows.",
        H("The law of the full native path"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("gatelaw-prefix"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/LabelledQubit/UniformGateLaw.gateLaw_prefix"),
                H("The law of each finite observation"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every prior inverse permutation and row word, the probability that the first n observed rows match the word equals the prefix mass obtained by conditioning on the first address."))), DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("comovingrows-map-eq-rowlaw"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/LabelledQubit/UniformGateLaw.coMovingRows_map_eq_rowLaw"),
                H("Equality of path measures"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Pushing the infinite product of uniform addresses through the co-moving row observation gives the conditional row law for the prescribed initial row. Agreement on finite cylinders determines this measure on the whole product space."))), DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("critical-bloch-radius-and-purity-ae"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/LabelledQubit/UniformGateLaw.critical_bloch_radius_and_purity_ae"),
                H("Critical trajectories sampled by native gates"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For each nonzero signed vector in the Bloch ball and any prior permutation, almost surely the radius has lower and upper limits zero and one, and its squared Cesàro mean tends to zero. The corresponding single-sheet purity has lower limit one quarter, upper limit one half and mean tending to one quarter."))), DescribeRole.Theorem))));
}
