using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement.ProjectiveSimulation;

internal sealed class QubitDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Measurement/ProjectiveSimulation/Qubit.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Resource/routhorodeckibhattacharya2026projectivesimulation");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Qubit projective simulation.",
        H("Qubit projective simulation"),
        Blocks(
            Describe.Lean(DescribeId.Create("qubit-simulable"),
                DeclarationHandle.Create(Prefix + "Simulable"), H("Local projective mixtures"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A mixture uses nonnegative branch weights summing to one. Each branch measures a unit Bloch axis and follows either outcome with an arbitrary stochastic law over the recorded labels."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("qubit-realizable"),
                DeclarationHandle.Create(Prefix + "Realizable"), H("Independent local realization"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A single two-qubit density state and two local mixtures produce the joint probability entrywise by the Born rule on the tensor product of the effective effects."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("qubit-projector-pair"),
                DeclarationHandle.Create(Prefix + "projector_pair"), H("Antipodal projectors"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every unit Bloch axis, the two matrices are Hermitian idempotents with sum equal to identity."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("qubit-general-simulability"),
                DeclarationHandle.Create(Prefix + "simulable_iff_general"),
                H("Equivalence with arbitrary finite qubit PVM mixtures"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("Finite qubit PVMs with stochastic postprocessing give exactly the same effects as mixtures of two antipodal projectors with stochastic postprocessing. A projection of rank two is the identity and can use the same readout for both antipodal outcomes. Two projections of rank one are complementary. Zero projections contribute zero."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("qubit-centered-pauli-bound"),
                DeclarationHandle.Create(Prefix + "centered_pauli_bound"), H("Centered Pauli covariance"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("For any two-qubit density state and any real three-dimensional Pauli directions, the absolute centered correlation is bounded by the product of the Euclidean lengths."))),
                DescribeRole.Theorem))));
}
