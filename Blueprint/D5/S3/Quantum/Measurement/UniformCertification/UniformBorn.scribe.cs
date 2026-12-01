using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement.UniformCertification;

internal sealed class UniformBornDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Measurement/UniformCertification/UniformBorn";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/ProcessReconstruction/maowangguli2026uniformcertification");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Uniform measurements act by the same two-by-two operator on every labelled qubit. The tensor product respects multiplication and the adjoint.",
        H("Uniform measurement laws"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("mao-uniform-uniformborn-parallel"),
                DeclarationHandle.Create(Module + ".parallel"),
                H("Parallel"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every n and single-qubit matrix U, the entry at labelled words b and c is the product of U(b_j,c_j) over all n sites."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("mao-uniform-uniformborn-born"),
                DeclarationHandle.Create(Module + ".born"),
                H("Born"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every register size, operator U, complex matrix rho and label b, take the real part of the b diagonal entry of the conjugated matrix under the common tensor power."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("mao-uniform-compactgap-mass-eq-normsq"),
                DeclarationHandle.Create(Module + ".mass_eq_normSq"),
                H("Mass eq normsq"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every finite complex amplitude v, the complex embedding of its sum of squared moduli equals the scalar product of v with itself."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mao-uniform-exactidentification-fidelity"),
                DeclarationHandle.Create(Module + ".fidelity"),
                H("Fidelity"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every finite index type, complex amplitude v and density matrix rho, the real part of the trace of the product vv* rho is the squared fidelity."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("mao-uniform-uniformborn-parallel-one"),
                DeclarationHandle.Create(Module + ".parallel_one"),
                H("Parallel one"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every n, the parallel tensor of the identity matrix is the identity on the labelled bitstrings."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mao-uniform-uniformborn-parallel-unitary"),
                DeclarationHandle.Create(Module + ".parallel_unitary"),
                H("Parallel unitary"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every n and unitary U, the tensor power parallel(n,U) is unitary."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mao-uniform-uniformborn-born-pure"),
                DeclarationHandle.Create(Module + ".born_pure"),
                H("Born pure"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every n, single-qubit matrix U, complex amplitude v and label b, the pure-matrix Born coordinate equals the squared modulus of the b-coordinate of parallel(n,U) applied to v."))),
                DescribeRole.Theorem)),
        []));
}
