using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover;

internal sealed class MinimumDevelopingSheetCountDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/MinimumDevelopingSheetCount";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/omegainstitute2026eightoctantsphericaldevelopment");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A lower bound on the sheet count of a spherical development",
        H("A lower bound on the sheet count of a spherical development"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("necessary-sheet-count"),
                DeclarationHandle.Create(Owner + ".necessary_single_valued_cover_degree"),
                H("A single-valued lift requires at least twenty-four sheets"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("Each permutation of the four tetrahedral directions occurs along a closed walk in the reference cover. If two lifted walks end on the same sheet, they must act identically on the four directions. The twenty-four different permutations therefore require twenty-four distinct endpoints."))),
                DescribeRole.Theorem))));
}
