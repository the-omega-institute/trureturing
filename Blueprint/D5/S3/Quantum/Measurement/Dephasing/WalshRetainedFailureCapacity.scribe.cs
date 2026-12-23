using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement.Dephasing;

internal sealed class WalshRetainedFailureCapacityDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Finite conclusive effects with retained herald flags.",
        H("The joint threshold from retained failures"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("walsh-retained-failure-capacity"),
                DeclarationHandle.Create("D5/S3/Quantum/Measurement/Dephasing/WalshRetainedFailureCapacity.retained_failure_threshold"),
                H("Failure overlap sets the exact conclusive threshold"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Estimation/rudolph2003unambiguous")),
                Blocks(
                    Paragraph(Text("For each number of failures, the true state has a normalized successful-clock block and the comparison state has a positive definite successful-clock block. The failure registers consist of repeated copies of normalized pure amplitudes. A conclusive effect can depend on the flag count and must have zero expectation under the comparison input. The theorem gives an equivalence between realizing an exact nonnegative conclusive weight and that weight being at most the closed binomial capacity.")),
                    Paragraph(Text("The zero-pairing constraint restricts the conclusive effect to the kernel of the comparison state, as in the support argument of Rudolph, Spekkens and Turner. The kernel projector attains the largest effect. A common positive rescaling realizes each smaller weight, and the zero effect realizes zero. In every sector the positive definite successful block leaves the support identified by the pure failure ray. The squared overlap of its repeated amplitudes is a power of the one-clock squared overlap. The binomial sum gives the capacity for the supplied herald probabilities."))),
                DescribeRole.Theorem)
        ), []));
}
