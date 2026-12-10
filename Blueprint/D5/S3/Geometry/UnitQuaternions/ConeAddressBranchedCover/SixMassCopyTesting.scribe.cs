using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover;

internal sealed class SixMassCopyTestingDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassCopyTesting";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/omegainstitute2026sixreadingcopytesting");

    private static readonly LibraryNoteRef SwapSource =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/ekert2002directestimation");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Copy testing for the six readouts",
        H("Copy testing for the six readouts"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("reject-pos"),
                DeclarationHandle.Create(Owner + ".reject_pos"),
                H("Positivity of the antisymmetric outcome"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(SwapSource),
                Blocks(Paragraph(Text("The two-copy antisymmetric projector is a positive rejection effect."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("accept-pos"),
                DeclarationHandle.Create(Owner + ".accept_pos"),
                H("Positivity of the complementary outcome"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(SwapSource),
                Blocks(Paragraph(Text("The complement of the antisymmetric projector is a positive acceptance effect."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("reject-probability"),
                DeclarationHandle.Create(Owner + ".reject_probability"),
                H("Exact swap rejection probability"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(SwapSource),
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
                Blocks(Paragraph(Text("For a nonzero Hermitian input, the raw contrast in each class equals its squared-entry weight. Their sum is the positive purity. Normalizing the contrasts recovers all six readings."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("six-readings-copy-upper"),
                DeclarationHandle.Create(Owner + ".six_readings_copy_upper"),
                H("A swap-test upper bound on the number of copies"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The tensor product of the symmetric swap effects gives a binary measurement on two copies per pair. Its acceptance probability factors exactly and equals one on the null, including with zero pairs. On the spectral alternative the acceptance is at most (1 − eta/2) to the power of the number of pairs. The exponential relaxation gives the stated confidence threshold."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("six-readings-collective-copy-lower"),
                DeclarationHandle.Create(Owner + ".six_readings_collective_copy_lower"),
                H("A copy lower bound for every collective measurement"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("For every positive eta at most one half, one mixture of the pure null and an orthogonal projector works against every collective effect. Its acceptance is bounded below by the all-null contribution. When both errors are at most xi, for xi strictly between zero and one half, the finite-copy inequality yields the logarithmic bound. The simpler bound applies up to xi equal to one quarter."))),
                DescribeRole.Theorem))));
}
