using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover;

internal sealed class SixMassCategoricalTestingDocument : IScribeDocumentDefinition
{
    private const string Owner =
        "D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassCategoricalTesting";

    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/omegainstitute2026sixreadingstesting");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Categorical testing of the six-mass purity witness",
        H("Categorical testing of the six-mass purity witness"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("six-readings-categorical-observation-lower-bound"),
                DeclarationHandle.Create(Owner + ".six_readings_categorical_lower"),
                H("The categorical observation lower bound"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("For each sufficiently small impurity and each positive error tolerance up to one quarter, a physical rank-two perturbation forces an observation count of at least log(1/error) divided by 73728 times the fourth power of the impurity."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("six-readings-categorical-observation-upper-bound"),
                DeclarationHandle.Create(Owner + ".six_readings_categorical_upper"),
                H("An empirical-frequency test attaining the order"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("For independent categorical observations of the six normalized masses, thresholding the maximum deviation from the null frequencies achieves the same fourth-power order and controls both errors."))),
                DescribeRole.Theorem))));
}
