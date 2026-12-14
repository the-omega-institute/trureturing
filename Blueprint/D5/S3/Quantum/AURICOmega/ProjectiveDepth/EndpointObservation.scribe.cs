using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.ProjectiveDepth;

internal sealed class EndpointObservationDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/AURICOmega/ProjectiveDepth/EndpointObservation";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Projective readings of a shared bilateral word.", H("Projective readings of a shared bilateral word"), Blocks(
            Describe.Lean(DescribeId.Create("hurwitz-shared-word-projective-action"),
                DeclarationHandle.Create(Owner + ".wordEndpoint_eq_classified"),
                H("The paired classes determine every real quaternion sign class"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Multiplying either rotor representative by minus one changes the output by at most a sign. One pair of sampled side words therefore supplies the same classified action for every preparation."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("real-quaternion-fixed-norm-projective-line"),
                DeclarationHandle.Create(Owner + ".sign_readout_iff_sameLine"),
                H("Fixed-norm sign classes are real projective lines"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/QuantumGeometry/gallier2011geometric")),
                Blocks(Paragraph(Text("Two nonzero quaternions of equal squared norm lie on one real line exactly when the two quaternions differ by a sign."))),
                DescribeRole.Theorem))));
}
