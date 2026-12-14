using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuantumBounds.Designs;

internal sealed class FixedStateObservableGramDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/QuantumBounds/Designs/FixedStateObservableGram.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The centered GNS pairing supplies both Gram forms at a finite density state.",
        H("Fixed-State Observable Gram Forms"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("fixed-state-gram-identities"),
                DeclarationHandle.Create(Owner + "fixed_state_gram_identities"),
                H("Covariance, commutator and the null space"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Center a Hermitian observable by subtracting its state "
                    + "expectation times the identity. Multiplication by the positive square root "
                    + "of the density matrix then gives its GNS vector. Cyclicity of trace "
                    + "identifies the weighted cross pairing with its Hilbert–Schmidt pairing. "
                    + "The expected commutator is twice the imaginary unit times the imaginary "
                    + "part of that pairing. Zero variance is equivalent to a zero GNS vector."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("fixed-state-joint-gram"),
                DeclarationHandle.Create(Owner + "fixed_state_joint_gram"),
                H("The joint Gram matrix"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For any family of Hermitian observables at the same state, "
                    + "the covariance and alternating matrices are the entrywise real and "
                    + "imaginary parts of its centered GNS Gram matrix."))),
                DescribeRole.Theorem))));
}
