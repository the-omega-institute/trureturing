using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover;

internal sealed class SixMassCopyTestingDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassCopyTesting";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/omegainstitute2026sixreadingcopytesting");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Copy testing for the six readouts",
        H("Copy testing for the six readouts"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("reject-pos"),
                DeclarationHandle.Create(Owner + ".reject_pos"),
                H("Positivity of the antisymmetric outcome"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The two-copy antisymmetric projector is a positive rejection effect."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("accept-pos"),
                DeclarationHandle.Create(Owner + ".accept_pos"),
                H("Positivity of the complementary outcome"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The complement of the antisymmetric projector is a positive acceptance effect."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("reject-probability"),
                DeclarationHandle.Create(Owner + ".reject_probability"),
                H("Exact swap rejection probability"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a trace-one matrix, the real Born weight of the antisymmetric effect is one half of one minus its purity."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("signed-class-effect-positive"),
                DeclarationHandle.Create(Owner + ".signed_class_effect_positive"),
                H("The class-resolved outcomes are positive"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("Each sign projector compressed to a six-reading class is a positive effect."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("signed-class-effects-sum-one"),
                DeclarationHandle.Create(Owner + ".signed_class_effects_sum_one"),
                H("The resolved effects form a measurement"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("Summing both signs over the six classes gives the identity on two copies."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("signed-class-recovers-readout"),
                DeclarationHandle.Create(Owner + ".signed_class_recovers_readout"),
                H("Reconstructing the six normalized readings"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("At a density, the sum of all signed contrasts is positive. Dividing each class contrast by this sum gives its normalized readout."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("six-readings-copy-upper"),
                DeclarationHandle.Create(Owner + ".six_readings_copy_upper"),
                H("A swap-test upper bound on the number of copies"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("Testing independent pairs never rejects the exact null. On the spectral alternative it accepts with probability at most xi as soon as the number of pairs is at least twice the logarithm of one over xi divided by eta."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("six-readings-collective-copy-lower"),
                DeclarationHandle.Create(Owner + ".six_readings_collective_copy_lower"),
                H("A copy lower bound for every collective measurement"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("For every admissible eta and xi there is a physical mixed alternative, obtained from the pure null and an orthogonal projector, such that every admissible collective effect needs at least the logarithm of one over xi divided by four eta copies."))),
                DescribeRole.Theorem))));
}
