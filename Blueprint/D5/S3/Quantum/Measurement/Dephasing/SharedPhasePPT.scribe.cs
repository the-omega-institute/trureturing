using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement.Dephasing;

internal sealed class SharedPhasePPTDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A positive contraction bounds the readout difference between shared and independent phase preparations.",
        H("The shared-phase bound after partial transpose"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("shared-phase-positive-contraction"),
                DeclarationHandle.Create("D5/S3/Quantum/Measurement/Dephasing/SharedPhasePPT.feasible_score_iff"),
                H("Sharp off-diagonal score of a positive contraction"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The proof tests the matrix on every difference of two coordinate vectors. Summing the resulting inequalities bounds the real entry sum by dimension times the real trace. The identity minus the matrix is positive, so testing it on the constant vector bounds the same entry sum by the dimension.")),
                    Paragraph(Text("Subtracting the trace gives a sharp upper bound of dimension minus one. The rank-one projection onto the normalized constant vector attains it.")),
                    Paragraph(Text("For the shared-phase experiment, the matrix is the same-coordinate compression of a partially transposed binary effect. Both effects of the binary measurement must have positive partial transpose. Its click gap is the matrix score divided by the square of the local dimension. The experiment checks the connection and a local Walsh measurement that attains the bound in eight slots. Experiment https://github.com/the-omega-institute/trureturing-experiments/pull/1860"))),
                DescribeRole.Theorem)), []));
}
