using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement.UniformCertification;

internal sealed class ExactIdentificationDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Measurement/UniformCertification/ExactIdentification";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/ProcessReconstruction/maowangguli2026uniformcertification");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The normalized target and the positive trace-one mixed matrix have equal complete uniform laws. Equality of computational and Hadamard distributions for any complex amplitude forces its projector to equal the target.",
        H("Exact six-qubit identification"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("mao-uniform-exactidentification-target"),
                DeclarationHandle.Create(Module + ".target"),
                H("Target"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The target amplitude at each bitstring is the corresponding rational numerator entry, embedded in the complex numbers and divided by sqrt(596)."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("mao-uniform-exactidentification-competitor"),
                DeclarationHandle.Create(Module + ".competitor"),
                H("Competitor"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The mixed density is the complex embedding of the normalized rational mixed matrix V Q V transpose divided by 596."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("mao-uniform-exactidentification-fidelity"),
                DeclarationHandle.Create(Module + ".fidelity"),
                H("Fidelity"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every finite index type, complex amplitude v and density matrix rho, the real part of the trace of the product vv* rho is the squared fidelity."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("mao-uniform-exactidentification-hadamard-unitary"),
                DeclarationHandle.Create(Module + ".hadamard_unitary"),
                H("Hadamard unitary"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The two-by-two Hadamard matrix with entries plus or minus 1/sqrt(2) is unitary."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mao-uniform-exactidentification-two-basis-unique"),
                DeclarationHandle.Create(Module + ".two_basis_unique"),
                H("Two basis unique"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every complex six-qubit amplitude v, equality of all labelled computational outcomes and equality of all labelled Hadamard outcomes with the target imply equality of the Hermitian outer products."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mao-uniform-exactidentification-six-qubit-exact"),
                DeclarationHandle.Create(Module + ".six_qubit_exact"),
                H("Six qubit exact"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The target has unit squared norm, and the mixed competitor is positive semidefinite with trace one. Any complex amplitude whose two labelled laws equal the target has the same outer product. All two-by-two complex unitaries give equal laws on the target and competitor. The squared fidelity is exactly 19798/22201."))),
                DescribeRole.Theorem)),
        []));
}
