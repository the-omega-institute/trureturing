using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover;

internal sealed class SixMassPureCornersDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassPureCorners";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/omegainstitute2026pureaddresscorners");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Pure-state criterion for six address readings",
        H("Pure-state criterion for six address readings"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("pure-concentrated-corner-criterion"),
                DeclarationHandle.Create(Owner + ".pure_concentrated_readings_iff"),
                H("Exact pure-state interval at a concentrated corner"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("A normalized pure address projector with positive grouped masses and a concentrated first-side corner exists exactly on the coarse boundary when the other side's equal-corner share is in the interval determined by the matching overlap. The proof uses the actual six address readings and constructs normalized amplitudes for every point in the interval."))),
                DescribeRole.Theorem))));
}
