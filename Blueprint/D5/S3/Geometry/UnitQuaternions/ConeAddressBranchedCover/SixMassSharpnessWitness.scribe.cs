using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover;

internal sealed class SixMassSharpnessWitnessDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Sharpness of the six-reading spectral bound",
        H("Sharpness of the six-reading spectral bound"),
        Blocks(
            Describe.Lean(
            DescribeId.Create("six-reading-physical-sharpness-family"),
            DeclarationHandle.Create("D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassSharpnessWitness.six_readings_sharpness_witness"),
            H("Six readings can vary quadratically while the state varies linearly"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("Appendix J supplies the two-column Gram construction. For a parameter ε between zero and one, the family has a positive semidefinite, trace-one density on the original eight addresses. Every normalized address reading is within ε² of its displayed reference value. The distance to a nearest pure state is exactly 9ε/(16 + 9ε). A trace-one orthogonal projector attains it, and every pure state is at least that far away. This separates the quadratic change of the six readings from the linear distance to pure states. [Formalization request](https://github.com/the-omega-institute/trureturing-requests/issues/1536)"))),
            DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("six-reading-optimal-holder-exponent"),
                DeclarationHandle.Create("D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassSharpnessWitness.six_readings_no_higher_holder_exponent"),
                H("Every larger Hölder exponent fails in every neighbourhood"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(
                    LibraryNoteRef.Create("D5/L/HilbertOperators/omegainstitute2026sixreadingsharpness")),
                Blocks(Paragraph(Text("For every exponent β greater than one half, every proposed constant K ≥ 0, and every positive radius, the witness family gives six readings with errors at most some δ inside that radius. The trace distance to each pure state exceeds K δ^β."))),
                DescribeRole.Theorem))));
}
